/* Copyright (c) 2026, licensed under Apache-2.0. */
/** Root certificate for simple cycle covers through private ellipsoids.
 * Admission and every allowance concern the final checked model, not an earlier
 * source representation. No model row, bound or incumbent is changed.
 * Admitted publication disables later presolve restarts until stage exit. Partial searches retain only the independent
 * cheap star floor.
 */
#include "scip/sepa_neighborhoodtours.h"
#include "scip/neighborhoodtours_core.hpp"
#include "scip/cons_nonlinear.h"
#include "scip/cons_linear.h"
#include "scip/cons_knapsack.h"
#include "scip/cons_setppc.h"
#include "scip/cons_logicor.h"
#include "scip/premise_lp.h"
#include "scip/expr_var.h"
#include "scip/expr_value.h"
#include "scip/expr_sum.h"
#include "scip/expr_product.h"
#include "scip/expr_pow.h"
#include "scip/neighborhoodtours_rational.hpp"
#include "scip/solution_adoption.h"
#include <cstring>
#include <map>
#include <set>
#include <string>
#ifdef __GLIBC__
#include <gnu/libc-version.h>
#endif

using neighborhoodtours::absolute;
using neighborhoodtours::down;
using neighborhoodtours::enclosure;
using neighborhoodtours::exact;
using neighborhoodtours::Int;
using neighborhoodtours::Interval;
using neighborhoodtours::Rat;
using neighborhoodtours::rationalcheck;
using neighborhoodtours::Refusal;
using neighborhoodtours::up;
using Monomial = std::vector<int>;
using Polynomial = std::map<Monomial, Rat>;

// The data type has a name of its own: a second C++ definition of
// SCIP_SepaData in the program would break the one-definition rule.
namespace
{
struct ToursData
{
   SCIP_Bool enabled = FALSE;
   SCIP_Bool outsidetree = FALSE; // publish with SCIPpublishLowerbound(): no node bound changes, no restart guard
   int lastrun = -1;
   double seconds = 0;
   bool applicable = false, acted = false, marked = false;
   SCIP_Longint publicationlpiterations = -1;
   std::string refusal = "not visited";
   SCIP_SEPA *owner = nullptr;
   int filter = -1, savedrestarts = -1;
   bool restartguard = false;
   double installed = 0; // published bound, transformed units
   bool audited = false;
   int failures = 0;
};
ToursData *toursData( SCIP_SEPA *sepa )
{
   return reinterpret_cast<ToursData *>( SCIPsepaGetData( sepa ) );
}
bool platform()
{
#if defined( __GLIBC__ ) && defined( __x86_64__ ) && !defined( __FAST_MATH__ )
   unsigned major = 0, minor = 0;
   if( std::sscanf( gnu_get_libc_version(), "%u.%u", &major, &minor ) != 2 || major != 2 || minor < 34 || minor > 39 )
      return false;
   // glibc dbl-64/e_pow.c (2.34--2.39) bounds worst-case error by
   // 0.54 ulp; use 64u plus an absolute underflow floor per primitive.
   // https://github.com/bminor/glibc/blob/glibc-2.34/sysdeps/ieee754/dbl-64/e_pow.c
   volatile double neg = -1.0, half = 0.5;
   return neighborhoodtours::arithmetic_contract() && std::isnan( std::pow( neg, half ) );
#else
   return false;
#endif
}
struct Eval
{
   Interval range;
   Rat error;
};
class Capture
{
   SCIP *scip;
   std::map<SCIP_VAR *, int> ids;
   std::vector<SCIP_VAR *> vars;
   std::vector<Interval> boxes;
   std::vector<std::vector<int>> blocks;
   std::vector<SCIP_EXPR *> regionexpr;
   std::vector<double> regionside;
   std::map<int, std::pair<int, int>> owner;
   std::vector<int> binaries;
   std::vector<SCIP_EXPR *> norms;
   std::vector<SCIP_CONS *> linearrows;
   SCIP_EXPR *epiexpr = nullptr;
   Rat epiconstant = 0, episide = 0;
   int epi = -1;
   std::size_t visits = 0, operations = 0;
   const Rat u = Rat( 64 ) / Rat( Int( 1 ) << 53 ), tiny = Rat( 1 ) / Rat( Int( 1 ) << 1000 );
   void visit( int depth = 0 )
   {
      if( ++visits > 16384 || depth > 128 )
         throw Refusal( "expression budget" );
   }
   void op()
   {
      if( ++operations > 65536 )
         throw Refusal( "polynomial budget" );
   }
   int id( SCIP_VAR *v ) const
   {
      auto it = ids.find( v );
      if( it == ids.end() )
         throw Refusal( "inactive/aggregated variable" );
      return it->second;
   }
   bool binary( int i ) const
   {
      return !SCIPvarIsImpliedIntegral( vars[i] ) && SCIPvarGetType( vars[i] ) <= SCIP_VARTYPE_INTEGER &&
             SCIPvarGetLbGlobal( vars[i] ) == 0 && SCIPvarGetUbGlobal( vars[i] ) == 1;
   }
   Rat magnitude( Interval a ) const
   {
      return exact( std::max( std::fabs( a.lo ), std::fabs( a.hi ) ) );
   }
   Eval multiply( Eval a, Eval b )
   {
      Rat ma = magnitude( a.range ), mb = magnitude( b.range );
      Rat e = ma * b.error + mb * a.error + a.error * b.error + u * ( ma + a.error ) * ( mb + b.error ) + tiny;
      rationalcheck( e );
      return { a.range * b.range, exact( enclosure( e ).hi ) };
   }
   Eval add( Eval a, Eval b )
   {
      Rat e = a.error + b.error + u * ( magnitude( a.range ) + magnitude( b.range ) + a.error + b.error ) + tiny;
      rationalcheck( e );
      return { a.range + b.range, exact( enclosure( e ).hi ) };
   }
   Eval eval( SCIP_EXPR *e, int depth = 0 )
   {
      visit( depth );
      if( SCIPisExprVar( scip, e ) )
         return { boxes[id( SCIPgetVarExprVar( e ) )], 0 };
      if( SCIPisExprValue( scip, e ) )
         return { Interval( SCIPgetValueExprValue( e ) ), 0 };
      if( SCIPisExprSum( scip, e ) )
      {
         Eval result{ Interval( SCIPgetConstantExprSum( e ) ), 0 };
         auto coefs = SCIPgetCoefsExprSum( e );
         for( int k = 0; k < SCIPexprGetNChildren( e ); ++k )
            result =
                add( result, multiply( { Interval( coefs[k] ), 0 }, eval( SCIPexprGetChildren( e )[k], depth + 1 ) ) );
         return result;
      }
      if( SCIPisExprProduct( scip, e ) )
      {
         Eval result{ Interval( SCIPgetCoefExprProduct( e ) ), 0 };
         for( int k = 0; k < SCIPexprGetNChildren( e ); ++k )
            result = multiply( result, eval( SCIPexprGetChildren( e )[k], depth + 1 ) );
         return result;
      }
      if( SCIPisExprPower( scip, e ) && SCIPgetExponentExprPow( e ) == 2.0 )
      {
         auto a = eval( SCIPexprGetChildren( e )[0], depth + 1 );
         return multiply( a, a );
      }
      if( SCIPisExprPower( scip, e ) && SCIPgetExponentExprPow( e ) == 0.5 )
      {
         auto a = eval( SCIPexprGetChildren( e )[0], depth + 1 );
         if( a.range.hi < 0 )
            throw Refusal( "norm argument range" );
         double r = neighborhoodtours::rootup( std::max( 0.0, a.range.hi ) );
         double error = neighborhoodtours::rootup( std::max( 0.0, enclosure( a.error ).hi ) );
         Rat total = exact( error ) + u * ( exact( r ) + exact( error ) ) + tiny;
         return { Interval( 0, r ), total };
      }
      throw Refusal( "native evaluation expression" );
   }
   Polynomial product( const Polynomial &a, const Polynomial &b )
   {
      Polynomial out;
      for( const auto &x : a )
         for( const auto &y : b )
         {
            op();
            Monomial key = x.first;
            key.insert( key.end(), y.first.begin(), y.first.end() );
            std::sort( key.begin(), key.end() );
            if( key.size() > 2 )
               throw Refusal( "polynomial degree" );
            out[key] += x.second * y.second;
            rationalcheck( out[key] );
         }
      for( auto it = out.begin(); it != out.end(); )
         if( it->second == 0 )
            it = out.erase( it );
         else
            ++it;
      return out;
   }
   Polynomial poly( SCIP_EXPR *e, int depth = 0 )
   {
      visit( depth );
      if( SCIPisExprVar( scip, e ) )
         return { { { id( SCIPgetVarExprVar( e ) ) }, 1 } };
      if( SCIPisExprValue( scip, e ) )
         return { { {}, exact( SCIPgetValueExprValue( e ) ) } };
      if( SCIPisExprSum( scip, e ) )
      {
         Polynomial out{ { {}, exact( SCIPgetConstantExprSum( e ) ) } };
         auto coefs = SCIPgetCoefsExprSum( e );
         for( int k = 0; k < SCIPexprGetNChildren( e ); ++k )
            for( const auto &x : poly( SCIPexprGetChildren( e )[k], depth + 1 ) )
            {
               op();
               out[x.first] += exact( coefs[k] ) * x.second;
               rationalcheck( out[x.first] );
            }
         for( auto it = out.begin(); it != out.end(); )
            if( it->second == 0 )
               it = out.erase( it );
            else
               ++it;
         return out;
      }
      if( SCIPisExprProduct( scip, e ) )
      {
         Polynomial out{ { {}, exact( SCIPgetCoefExprProduct( e ) ) } };
         for( int k = 0; k < SCIPexprGetNChildren( e ); ++k )
            out = product( out, poly( SCIPexprGetChildren( e )[k], depth + 1 ) );
         return out;
      }
      if( SCIPisExprPower( scip, e ) && SCIPgetExponentExprPow( e ) == 2 )
      {
         auto a = poly( SCIPexprGetChildren( e )[0], depth + 1 );
         return product( a, a );
      }
      throw Refusal( "not a quadratic" );
   }
   void objective( SCIP_EXPR *e, Rat scale = 1, int depth = 0 )
   {
      visit( depth );
      if( SCIPisExprSum( scip, e ) )
      {
         epiconstant += scale * exact( SCIPgetConstantExprSum( e ) );
         for( int k = 0; k < SCIPexprGetNChildren( e ); ++k )
            objective( SCIPexprGetChildren( e )[k], scale * exact( SCIPgetCoefsExprSum( e )[k] ), depth + 1 );
         return;
      }
      if( SCIPisExprVar( scip, e ) && id( SCIPgetVarExprVar( e ) ) == epi && scale == -1 )
      {
         if( episeen )
            throw Refusal( "repeated objective carrier" );
         episeen = true;
         return;
      }
      if( SCIPisExprValue( scip, e ) )
      {
         epiconstant += scale * exact( SCIPgetValueExprValue( e ) );
         return;
      }
      if( !SCIPisExprProduct( scip, e ) || SCIPexprGetNChildren( e ) != 2 ||
          scale * exact( SCIPgetCoefExprProduct( e ) ) != 1 )
         throw Refusal( "objective term" );
      auto a = SCIPexprGetChildren( e )[0], b = SCIPexprGetChildren( e )[1];
      if( SCIPisExprVar( scip, b ) )
         std::swap( a, b );
      if( !SCIPisExprVar( scip, a ) || !binary( id( SCIPgetVarExprVar( a ) ) ) || !SCIPisExprPower( scip, b ) ||
          SCIPgetExponentExprPow( b ) != 0.5 )
         throw Refusal( "binary norm objective" );
      int y = id( SCIPgetVarExprVar( a ) );
      if( std::find( binaries.begin(), binaries.end(), y ) != binaries.end() )
         throw Refusal( "repeated edge binary" );
      binaries.push_back( y );
      norms.push_back( SCIPexprGetChildren( b )[0] );
   }
   bool episeen = false;
   struct Linear
   {
      std::map<int, Rat> a;
      Rat lhs, rhs;
      bool haslhs, hasrhs;
   };
   Linear linear( SCIP_CONS *cons )
   {
      std::string name = SCIPconshdlrGetName( SCIPconsGetHdlr( cons ) );
      SCIP_VAR **vv = nullptr;
      int count = 0;
      std::vector<Rat> cc;
      double lhs = -SCIPinfinity( scip ), rhs = SCIPinfinity( scip );
      if( name == "linear" )
      {
         count = SCIPgetNVarsLinear( scip, cons );
         if( count < 0 || count > 4096 )
            throw Refusal( "row budget" );
         vv = SCIPgetVarsLinear( scip, cons );
         auto a = SCIPgetValsLinear( scip, cons );
         if( !SCIPpremiseRowLPStable( scip, count, a ) )
            throw Refusal( "linear LP coefficients" );
         for( int i = 0; i < count; ++i )
            cc.push_back( exact( a[i] ) );
         lhs = SCIPgetLhsLinear( scip, cons );
         rhs = SCIPgetRhsLinear( scip, cons );
      }
      else if( name == "knapsack" )
      {
         // Enforcement can skip a useful knapsack outside the LP at a zero cut limit.
         int maxcuts, maxcutsroot;
         if( SCIPgetIntParam( scip, "constraints/knapsack/maxsepacuts", &maxcuts ) != SCIP_OKAY ||
             SCIPgetIntParam( scip, "constraints/knapsack/maxsepacutsroot", &maxcutsroot ) != SCIP_OKAY ||
             maxcuts <= 0 || maxcutsroot <= 0 )
            throw Refusal( "knapsack enforcement limits" );
         count = SCIPgetNVarsKnapsack( scip, cons );
         if( count < 0 || count > 4096 )
            throw Refusal( "row budget" );
         vv = SCIPgetVarsKnapsack( scip, cons );
         auto w = SCIPgetWeightsKnapsack( scip, cons );
         for( int i = 0; i < count; ++i )
         {
            if( exact( double( w[i] ) ) != Rat( w[i] ) )
               throw Refusal( "knapsack weight conversion" );
            cc.push_back( Rat( w[i] ) );
         }
         rhs = double( SCIPgetCapacityKnapsack( scip, cons ) );
         if( exact( rhs ) != Rat( SCIPgetCapacityKnapsack( scip, cons ) ) )
            throw Refusal( "capacity conversion" );
      }
      else if( name == "setppc" )
      {
         count = SCIPgetNVarsSetppc( scip, cons );
         if( count < 0 || count > 4096 )
            throw Refusal( "row budget" );
         vv = SCIPgetVarsSetppc( scip, cons );
         cc.assign( count, 1 );
         auto type = SCIPgetTypeSetppc( scip, cons );
         if( type != SCIP_SETPPCTYPE_COVERING && SCIPisFeasLE( scip, 1 + 2 * SCIPfeastol( scip ), 1 ) )
            throw Refusal( "set-row early exit" );
         if( type == SCIP_SETPPCTYPE_PARTITIONING || type == SCIP_SETPPCTYPE_COVERING )
            lhs = 1;
         if( type == SCIP_SETPPCTYPE_PARTITIONING || type == SCIP_SETPPCTYPE_PACKING )
            rhs = 1;
      }
      else if( name == "logicor" )
      {
         count = SCIPgetNVarsLogicor( scip, cons );
         if( count < 0 || count > 4096 )
            throw Refusal( "row budget" );
         vv = SCIPgetVarsLogicor( scip, cons );
         cc.assign( count, 1 );
         lhs = 1;
      }
      else
         throw Refusal( "unsupported checked constraint handler" );
      if( count < 0 || count > 4096 )
         throw Refusal( "row budget" );
      Linear row{ {}, 0, 0, !SCIPisInfinity( scip, -lhs ), !SCIPisInfinity( scip, rhs ) };
      if( row.haslhs )
         row.lhs = exact( lhs );
      if( row.hasrhs )
         row.rhs = exact( rhs );
      std::set<SCIP_VAR *> seen;
      Rat offset = 0;
      for( int k = 0; k < count; ++k )
      {
         SCIP_VAR *v = vv[k];
         Rat coef = cc[k];
         if( SCIPvarGetStatus( v ) == SCIP_VARSTATUS_NEGATED )
         {
            offset += coef;
            coef = -coef;
            v = SCIPvarGetNegatedVar( v );
         }
         if( !seen.insert( v ).second )
            throw Refusal( "repeated stored row column" );
         int ix = id( v );
         if( !binary( ix ) )
            throw Refusal( "nonbinary extra row" );
         row.a[ix] = coef;
      }
      if( row.haslhs )
         row.lhs -= offset;
      if( row.hasrhs )
         row.rhs -= offset;
      Rat weight = 0;
      for( const auto &a : row.a )
         weight += absolute( a.second );
      Rat tol = exact( SCIPfeastol( scip ) ) + 8 * u, allow = 0;
      Rat magnitude = weight * ( 1 + tol );
      for( auto side : { std::make_pair( row.haslhs, row.lhs ), std::make_pair( row.hasrhs, row.rhs ) } )
         if( side.first )
         {
            if( boost::multiprecision::denominator( side.second ) != 1 )
               throw Refusal( "noninteger side" );
            Rat nativeside = absolute( side.second + offset );
            if( 2 * ( magnitude + nativeside ) >= exact( SCIPinfinity( scip ) ) )
               throw Refusal( "clipped row activity" );
            if( weight + nativeside >= Rat( Int( 1 ) << 52 ) )
               throw Refusal( "LP row conversion range" );
            // This also pays activity-bound drift at redundancy deletion.
            // A rounded binary point belongs to the node's binary box.
            Rat scale = std::max( { Rat( 1 ), nativeside, magnitude } );
            Rat t = exact( SCIPepsilon( scip ) ) + tol * scale / ( 1 - tol );
            allow = std::max( allow, t );
         }
      // Includes native summation, comparison and affine-negation rounding.
      Rat error = u * Rat( 4 * count + 8 ) * ( 1 + weight * ( 1 + tol ) );
      if( allow + error + weight * tol >= 1 )
         throw Refusal( "integer-row acceptance margin" );
      return row;
   }

 public:
   neighborhoodtours::Model model;
   double objective_allowance = 0;
   Rat offset = 0;
   explicit Capture( SCIP *s ) : scip( s )
   {
      if( !platform() || SCIPgetObjsense( scip ) != SCIP_OBJSENSE_MINIMIZE || SCIPgetNConss( scip ) > 4096 ||
          SCIPgetNVars( scip ) > 4096 || SCIPgetNActivePricers( scip ) > 0 || SCIPgetNActiveBenders( scip ) > 0 )
         throw Refusal( "model/platform preconditions" );
      auto vv = SCIPgetVars( scip );
      for( int k = 0; k < SCIPgetNVars( scip ); ++k )
      {
         if( SCIPvarIsRelaxationOnly( vv[k] ) )
            continue;
         if( !SCIPvarIsActive( vv[k] ) )
            throw Refusal( "inactive variable" );
         ids[vv[k]] = int( vars.size() );
         vars.push_back( vv[k] );
      }
      if( vars.size() > 4096 )
         throw Refusal( "variable budget" );
      for( std::size_t i = 0; i < vars.size(); ++i )
         if( SCIPvarGetObj( vars[i] ) != 0 )
         {
            if( epi != -1 || SCIPvarGetObj( vars[i] ) != 1 || SCIPvarGetType( vars[i] ) != SCIP_VARTYPE_CONTINUOUS )
               throw Refusal( "objective carrier" );
            epi = int( i );
         }
      if( epi < 0 )
         throw Refusal( "no objective carrier" );
      // Cheap necessary objective screen precedes exact polynomial work.
      auto conss = SCIPgetConss( scip );
      std::vector<SCIP_CONS *> nonlinear;
      for( int k = 0; k < SCIPgetNConss( scip ); ++k )
      {
         auto cons = conss[k];
         // Root heuristics may add unchecked conflict/relaxation constraints.
         // They are not feasibility premises and may safely be omitted.
         if( !SCIPconsIsChecked( cons ) )
            continue;
         if( !SCIPconsIsEnforced( cons ) )
            throw Refusal( "unenforced checked row" );
         if( SCIPconsIsLocal( cons ) || SCIPconsIsModifiable( cons ) || SCIPconsIsDynamic( cons ) ||
             SCIPconsIsRemovable( cons ) )
            throw Refusal( "unverified checked row" );
         if( std::strcmp( SCIPconshdlrGetName( SCIPconsGetHdlr( cons ) ), "nonlinear" ) )
         {
            linearrows.push_back( cons );
            continue;
         }
         nonlinear.push_back( cons );
         auto expr = SCIPgetExprNonlinear( cons );
         // Only one row may contain the active objective carrier.
         std::vector<SCIP_EXPR *> pending{ expr };
         bool has = false;
         while( !pending.empty() )
         {
            auto e = pending.back();
            pending.pop_back();
            visit();
            if( SCIPisExprVar( scip, e ) && SCIPgetVarExprVar( e ) == vars[epi] )
               has = true;
            for( int j = 0; j < SCIPexprGetNChildren( e ); ++j )
               pending.push_back( SCIPexprGetChildren( e )[j] );
         }
         if( has )
         {
            if( epiexpr || !SCIPisInfinity( scip, -SCIPgetLhsNonlinear( cons ) ) ||
                SCIPisInfinity( scip, SCIPgetRhsNonlinear( cons ) ) )
               throw Refusal( "objective epigraph sides" );
            epiexpr = expr;
            episide = exact( SCIPgetRhsNonlinear( cons ) );
            objective( expr );
         }
      }
      if( !epiexpr || !episeen || binaries.empty() )
         throw Refusal( "no complete norm objective" );
      Rat tol = exact( SCIPfeastol( scip ) );
      if( tol <= 0 || tol >= Rat( 1 ) / 100 )
         throw Refusal( "feasibility tolerance" );
      for( std::size_t i = 0; i < vars.size(); ++i )
      {
         double lo = SCIPvarGetLbGlobal( vars[i] ), hi = SCIPvarGetUbGlobal( vars[i] );
         if( i == std::size_t( epi ) )
         {
            boxes.emplace_back( 0.0 );
            continue;
         }
         if( SCIPisInfinity( scip, -lo ) || SCIPisInfinity( scip, hi ) )
            throw Refusal( "unbounded point box" );
         auto beta = [&]( double b ) -> Rat {
            return tol * std::max( Rat( 1 ), absolute( exact( b ) ) ) / ( 1 - tol ) +
                   u * ( 1 + absolute( exact( b ) ) );
         };
         boxes.emplace_back( enclosure( exact( lo ) - beta( lo ) ).lo, enclosure( exact( hi ) + beta( hi ) ).hi );
      }
      for( auto cons : nonlinear )
         if( SCIPgetExprNonlinear( cons ) != epiexpr )
         {
            if( !SCIPisInfinity( scip, -SCIPgetLhsNonlinear( cons ) ) ||
                SCIPisInfinity( scip, SCIPgetRhsNonlinear( cons ) ) )
               throw Refusal( "region sides" );
            auto e = SCIPgetExprNonlinear( cons );
            auto p = poly( e );
            std::map<int, Rat> alpha, beta;
            Rat constant = 0;
            for( auto x : p )
            {
               if( x.first.empty() )
                  constant += x.second;
               else if( x.first.size() == 1 )
                  beta[x.first[0]] += x.second;
               else if( x.first[0] == x.first[1] && x.second > 0 )
                  alpha[x.first[0]] += x.second;
               else
                  throw Refusal( "non-diagonal region" );
            }
            if( alpha.empty() || alpha.size() > 16 )
               throw Refusal( "region dimension" );
            for( auto x : beta )
               if( !alpha.count( x.first ) )
                  throw Refusal( "unconfined region coordinate" );
            Rat rho = exact( SCIPgetRhsNonlinear( cons ) ) - constant;
            std::vector<int> block;
            std::vector<Rat> centers;
            for( auto x : alpha )
            {
               int ix = x.first;
               if( ix == epi || SCIPvarGetType( vars[ix] ) != SCIP_VARTYPE_CONTINUOUS || owner.count( ix ) )
                  throw Refusal( "region ownership" );
               Rat c = -beta[ix] / ( 2 * x.second );
               rho += beta[ix] * beta[ix] / ( 4 * x.second );
               if( c < exact( SCIPvarGetLbGlobal( vars[ix] ) ) || c > exact( SCIPvarGetUbGlobal( vars[ix] ) ) )
                  throw Refusal( "center witness" );
               block.push_back( ix );
               centers.push_back( c );
            }
            if( rho <= 0 )
               throw Refusal( "empty or degenerate region" );
            auto er = eval( e ).error;
            Rat band = tol + er + u * ( 1 + absolute( exact( SCIPgetRhsNonlinear( cons ) ) ) );
            neighborhoodtours::Region region;
            int pos = 0;
            for( auto x : alpha )
            {
               owner[x.first] = { int( blocks.size() ), pos };
               region.center.push_back( enclosure( centers[pos++] ) );
               region.radius2.push_back( enclosure( ( rho + band ) / x.second ) );
            }
            model.regions.push_back( region );
            blocks.push_back( block );
            regionexpr.push_back( e );
            regionside.push_back( SCIPgetRhsNonlinear( cons ) );
         }
      if( model.regions.size() < 3 || model.regions.size() > 32 )
         throw Refusal( "region count/storage" );
      for( const auto &b : blocks )
         if( b.size() != blocks[0].size() )
            throw Refusal( "inconsistent region dimension" );
      std::set<std::array<int, 2>> pairs;
      std::vector<int> parent( vars.size() );
      for( std::size_t v = 0; v < parent.size(); ++v )
         parent[v] = int( v );
      auto find = [&]( int v )
      {
         while( parent[v] != v )
            v = parent[v];
         return v;
      };
      for( auto norm : norms )
      {
         auto q = poly( norm );
         std::set<int> vertices;
         std::map<int, int> squares, crosses;
         for( const auto &x : q )
         {
            if( x.first.size() != 2 )
               throw Refusal( "distance polynomial" );
            for( int v : x.first )
            {
               if( !owner.count( v ) )
                  throw Refusal( "distance ownership" );
               vertices.insert( owner[v].first );
            }
            if( x.first[0] == x.first[1] )
            {
               if( x.second != 1 )
                  throw Refusal( "distance diagonal" );
               ++squares[x.first[0]];
            }
            else
            {
               if( x.second != -2 || owner[x.first[0]].first == owner[x.first[1]].first )
                  throw Refusal( "distance cross term" );
               ++crosses[x.first[0]];
               ++crosses[x.first[1]];
               int a = find( x.first[0] ), b = find( x.first[1] );
               parent[b] = a;
            }
         }
         if( vertices.size() != 2 )
            throw Refusal( "self-loop or non-pair norm" );
         int i = *vertices.begin(), j = *vertices.rbegin();
         if( q.size() != 3 * blocks[i].size() || squares.size() != 2 * blocks[i].size() )
            throw Refusal( "incomplete distance" );
         for( auto x : squares )
            if( crosses[x.first] != 1 )
               throw Refusal( "distance is not a coordinate matching" );
         std::array<int, 2> edge{ i, j };
         if( !pairs.insert( edge ).second )
            throw Refusal( "parallel edge binaries" );
         model.edges.push_back( edge );
      }
      // Presolve may permute variable order independently in each block. Infer
      // coordinate alignment from the exact squared-difference matchings.
      std::map<int, int> slots;
      for( std::size_t j = 0; j < blocks.size(); ++j )
      {
         auto old = model.regions[j];
         std::set<int> roots;
         int known = 0;
         for( int v : blocks[j] )
         {
            int root = find( v );
            if( !roots.insert( root ).second )
               throw Refusal( "inconsistent distance coordinates" );
            known += int( slots.count( root ) );
         }
         if( known != 0 && known != int( blocks[j].size() ) )
            throw Refusal( "incomplete distance alignment" );
         if( !known )
            for( std::size_t k = 0; k < blocks[j].size(); ++k )
               slots[find( blocks[j][k] )] = int( k );
         std::set<int> positions;
         for( std::size_t k = 0; k < blocks[j].size(); ++k )
         {
            int pos = slots[find( blocks[j][k] )];
            if( !positions.insert( pos ).second )
               throw Refusal( "inconsistent coordinate permutation" );
            model.regions[j].center[pos] = old.center[k];
            model.regions[j].radius2[pos] = old.radius2[k];
         }
      }
      std::set<int> used;
      for( auto b : blocks )
         used.insert( b.begin(), b.end() );
      used.insert( binaries.begin(), binaries.end() );
      used.insert( epi );
      if( used.size() != vars.size() )
         throw Refusal( "unaccounted variables" );
      std::vector<bool> degrees( blocks.size(), false );
      for( auto cons : linearrows )
      {
         auto row = linear( cons );
         bool isdegree = false;
         for( std::size_t i = 0; i < blocks.size(); ++i )
         {
            std::set<int> incident;
            for( std::size_t e = 0; e < model.edges.size(); ++e )
               if( model.edges[e][0] == int( i ) || model.edges[e][1] == int( i ) )
                  incident.insert( binaries[e] );
            bool match = row.haslhs && row.hasrhs && row.lhs == 2 && row.rhs == 2 && row.a.size() == incident.size();
            for( auto a : row.a )
               match = match && a.second == 1 && incident.count( a.first );
            if( match )
            {
               if( degrees[i] )
                  throw Refusal( "duplicate degree row" );
               degrees[i] = true;
               isdegree = true;
               break;
            }
         }
         if( !isdegree )
         {
            neighborhoodtours::Row extra;
            extra.weights.assign( binaries.size(), 0 );
            auto asint = []( const Rat &x )
            {
               if( boost::multiprecision::denominator( x ) != 1 || absolute( x ) >= neighborhoodtours::INF )
                  throw Refusal( "integer magnitude" );
               return x.convert_to<std::int64_t>();
            };
            if( row.haslhs )
               extra.lhs = asint( row.lhs );
            if( row.hasrhs )
               extra.rhs = asint( row.rhs );
            for( auto a : row.a )
            {
               auto it = std::find( binaries.begin(), binaries.end(), a.first );
               if( it == binaries.end() )
                  throw Refusal( "extra binary ownership" );
               extra.weights[it - binaries.begin()] = asint( a.second );
            }
            model.rows.push_back( extra );
         }
      }
      if( std::find( degrees.begin(), degrees.end(), false ) != degrees.end() )
         throw Refusal( "incomplete degree system" );
      Rat sumG = 0;
      for( auto e : model.edges )
      {
         Interval square;
         for( std::size_t k = 0; k < blocks[0].size(); ++k )
         {
            const auto &a = model.regions[e[0]];
            const auto &b = model.regions[e[1]];
            double ra = neighborhoodtours::rootup( a.radius2[k].hi ), rb = neighborhoodtours::rootup( b.radius2[k].hi );
            Interval diff = a.center[k] - b.center[k] + Interval( -up( ra + rb ), up( ra + rb ) );
            double mag = std::max( std::fabs( diff.lo ), std::fabs( diff.hi ) );
            square = square + Interval( mag ) * Interval( mag );
         }
         sumG += exact( neighborhoodtours::rootup( std::max( 0.0, square.hi ) ) );
      }
      offset = epiconstant - episide;
      // It suffices to cover epi < cap: points above this cap trivially satisfy
      // every lower certificate. The finite live lower bound covers the other end.
      double lb = SCIPvarGetLbGlobal( vars[epi] );
      if( SCIPisInfinity( scip, -lb ) )
         throw Refusal( "unbounded objective lower end" );
      Rat cap = ( 1 + tol ) * sumG + absolute( offset ) + 1;
      Rat beta =
          tol * std::max( Rat( 1 ), absolute( exact( lb ) ) ) / ( 1 - tol ) + u * ( 1 + absolute( exact( lb ) ) );
      boxes[epi] = Interval( enclosure( exact( lb ) - beta ).lo, enclosure( cap ).hi );
      visits = 0;
      auto error = eval( epiexpr ).error;
      objective_allowance = enclosure( tol * sumG + error + tol + u * ( 1 + absolute( episide ) ) ).hi;
   }
};
/** Keep the separator inert: only the root-exit event may publish. */
static SCIP_DECL_SEPAEXECLP( execute )
{
   (void)scip;
   (void)sepa;
   (void)allowlocal;
   (void)depth;
   *result = SCIP_DIDNOTRUN;
   return SCIP_OKAY;
}
/** Refuse a certificate inconsistent with the native objective range or incumbent. */
static void checkPublication( SCIP *scip, double internal )
{
   if( !std::isfinite( internal ) || SCIPisInfinity( scip, std::fabs( internal ) ) )
      throw Refusal( "objective bound range" );
   if( SCIPgetUpperbound( scip ) < internal )
      throw Refusal( "incumbent below certificate" );
}
/** Publish after root separation and heuristics, then update the created children. */
static SCIP_RETCODE publish( SCIP *scip, SCIP_SEPA *sepa )
{
   auto data = toursData( sepa );
   if( !data->enabled )
      return SCIP_OKAY;
   if( SCIPgetDepth( scip ) != 0 || SCIPgetSubscipDepth( scip ) > 0 || data->lastrun == SCIPgetNRuns( scip ) )
      return SCIP_OKAY;
   data->lastrun = SCIPgetNRuns( scip );
   auto started = std::chrono::steady_clock::now();
   try
   {
      if( !SCIPpremiseLPChecks( scip ) )
         throw Refusal( "unsupported affine acceptance settings" );
      Capture capture( scip );
      data->applicable = true;
      SCIP_Real limit;
      SCIP_CALL( SCIPgetRealParam( scip, "limits/time", &limit ) );
      double seconds = std::min( 30.0, std::max( 0.0, ( limit - SCIPgetSolvingTime( scip ) ) * 0.5 ) );
      auto proof = neighborhoodtours::Search( capture.model, seconds ).run();
      double internal =
          ( Interval( proof.lower ) - Interval( capture.objective_allowance ) + enclosure( capture.offset ) ).lo;
      if( !platform() || SCIPisStopped( scip ) )
         throw Refusal( "interrupted arithmetic contract" );
      checkPublication( scip, internal );
      if( internal > SCIPgetLocalLowerbound( scip ) )
      {
         double external = SCIPretransformObj( scip, internal );
         for( int k = 0; k < 16 && SCIPtransformObj( scip, external ) > internal; ++k )
            external = down( external );
         if( !std::isfinite( external ) || SCIPisInfinity( scip, std::fabs( external ) ) ||
             SCIPtransformObj( scip, external ) > internal )
            throw Refusal( "objective conversion" );
         data->installed = SCIPtransformObj( scip, external );
         data->audited = true;
         data->acted = true;
         if( data->outsidetree )
         {
            // Outside the tree the bound changes no node, and a restart
            // discards it, so the search and its restarts stay native.
            SCIP_CALL( SCIPpublishLowerbound( scip, data->installed ) );
         }
         else
         {
            // The accepted-set certificate belongs to this final presolve model.
            // Prevent a later presolve restart from silently loosening its premises.
            // Restore the user's setting at solving-stage exit; off/refused solves
            // never change it. Bound tightening inside this run remains native.
            if( !data->restartguard )
            {
               SCIP_CALL( SCIPgetIntParam( scip, "presolving/maxrestarts", &data->savedrestarts ) );
               SCIP_CALL( SCIPsetIntParam( scip, "presolving/maxrestarts", 0 ) );
               data->restartguard = true;
            }
            SCIP_CALL( SCIPupdateLocalDualbound( scip, external ) );
            // Children already exist at NODEBRANCHED. Update them now so the
            // open-node minimum reflects the certificate immediately.
            SCIP_NODE **children = nullptr;
            int nchildren = 0;
            SCIP_CALL( SCIPgetChildren( scip, &children, &nchildren ) );
            for( int k = 0; k < nchildren; ++k )
            {
               SCIP_CALL( SCIPupdateNodeLowerbound( scip, children[k], data->installed ) );
            }
         }
      }
      data->refusal = "none";
      SCIPinfoMessage( scip, nullptr,
                       "[neighborhoodtours] phase=root-exit root_lp_iterations=%lld nodes=%llu leaves=%llu "
                       "evaluations=%llu complete=%d bound=%.17g allowance=%.17g\n",
                       (long long)data->publicationlpiterations, (unsigned long long)proof.nodes,
                       (unsigned long long)proof.leaves, (unsigned long long)proof.evaluations, int( proof.complete ),
                       SCIPretransformObj( scip, internal ), capture.objective_allowance );
   }
   catch( const Refusal &e )
   {
      data->refusal = e.what();
   }
   catch( const std::bad_alloc & )
   {
      data->refusal = "allocation budget";
   }
   data->seconds += std::chrono::duration<double>( std::chrono::steady_clock::now() - started ).count();
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXEC( rootexit )
{
   auto data = reinterpret_cast<ToursData *>( SCIPeventhdlrGetData( eventhdlr ) );
   // A later incumbent below the published paid bound contradicts its
   // allowances: report a contract failure and stop.
   if( SCIPeventGetType( event ) & SCIP_EVENTTYPE_SOLFOUND )
   {
      SCIP_SOL *sol = SCIPeventGetSol( event );
      if( data->audited && data->outsidetree && data->lastrun != SCIPgetNRuns( scip ) )
         data->audited = false; // a restart discarded the published bound
      if( data->audited && sol != nullptr && !( SCIPgetSolTransObj( scip, sol ) >= data->installed ) )
      {
         ++data->failures;
         SCIPwarningMessage( scip,
                             "neighborhood-tours: later incumbent %.17g below published bound %.17g; contract "
                             "failure\n",
                             SCIPgetSolOrigObj( scip, sol ), SCIPretransformObj( scip, data->installed ) );
         SCIPinfoMessage( scip, nullptr, "[neighborhoodtours] contract_failures=%d later_incumbent=1\n",
                          data->failures );
         data->audited = false;
         SCIPmarkBoundAuditFailed( scip );
         return SCIP_OKAY;
      }
      return SCIP_OKAY;
   }
   if( data->enabled && SCIPgetDepth( scip ) == 0 && SCIPeventGetType( event ) == SCIP_EVENTTYPE_NODEBRANCHED &&
       SCIPgetLPSolstat( scip ) == SCIP_LPSOLSTAT_OPTIMAL )
   {
      data->publicationlpiterations = SCIPgetNLPIterations( scip );
      SCIP_CALL( publish( scip, data->owner ) );
   }
   (void)event;
   (void)eventdata;
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTINIT( eventinit )
{
   auto data = reinterpret_cast<ToursData *>( SCIPeventhdlrGetData( eventhdlr ) );
   if( data->enabled )
   {
      SCIP_CALL( SCIPcatchEvent( scip, SCIP_EVENTTYPE_NODEBRANCHED | SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr,
                                 &data->filter ) );
   }
   return SCIP_OKAY;
}
static SCIP_DECL_EVENTEXIT( eventexit )
{
   auto data = reinterpret_cast<ToursData *>( SCIPeventhdlrGetData( eventhdlr ) );
   if( data->filter >= 0 )
   {
      SCIP_CALL( SCIPdropEvent( scip, SCIP_EVENTTYPE_NODEBRANCHED | SCIP_EVENTTYPE_SOLFOUND, eventhdlr, nullptr,
                                data->filter ) );
      data->filter = -1;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAINITSOL( initsol )
{
   auto data = toursData( sepa );
   if( data->enabled )
   {
      data->lastrun = -1;
      data->seconds = 0;
      data->applicable = false;
      data->acted = false;
      data->audited = false;
      data->marked = false;
      data->refusal = "not visited";
   }
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAEXITSOL( exitsol )
{
   auto data = toursData( sepa );
   data->audited = false;
   if( data->restartguard )
   {
      SCIP_CALL( SCIPsetIntParam( scip, "presolving/maxrestarts", data->savedrestarts ) );
      data->restartguard = false;
   }
   if( data->enabled )
   {
      SCIPinfoMessage( scip, nullptr, "[feature] name=neighborhoodtours applicable=%d acted=%d seconds=%.9f\n",
                       int( data->applicable ), int( data->acted ), data->seconds );
      SCIPinfoMessage( scip, nullptr, "[neighborhoodtours] refusal=%s\n", data->refusal.c_str() );
      data->marked = true;
   }
   return SCIP_OKAY;
}
static SCIP_DECL_SEPAFREE( freeplugin )
{
   if( toursData( sepa )->enabled && !toursData( sepa )->marked )
   {
      SCIP_CALL( exitsol( scip, sepa ) );
   }
   delete toursData( sepa );
   SCIPsepaSetData( sepa, nullptr );
   return SCIP_OKAY;
}
} // namespace
extern "C" SCIP_RETCODE SCIPincludeSepaNeighborhoodtours( SCIP *scip )
{
   SCIP_SEPA *sepa = nullptr;
   auto data = new ToursData;
   SCIP_CALL( SCIPincludeSepaBasic( scip, &sepa, "neighborhoodtours", "certified neighborhood cycle-cover bound",
                                    100000, 0, 1.0, FALSE, FALSE, execute, nullptr,
                                    reinterpret_cast<SCIP_SEPADATA *>( data ) ) );
   data->owner = sepa;
   SCIP_EVENTHDLR *eventhdlr = nullptr;
   SCIP_CALL( SCIPincludeEventhdlrBasic( scip, &eventhdlr, "neighborhoodtours",
                                         "certificate after root separation and heuristics", rootexit,
                                         reinterpret_cast<SCIP_EVENTHDLRDATA *>( data ) ) );
   SCIP_CALL( SCIPsetEventhdlrInit( scip, eventhdlr, eventinit ) );
   SCIP_CALL( SCIPsetEventhdlrExit( scip, eventhdlr, eventexit ) );
   SCIP_CALL( SCIPsetSepaInitsol( scip, sepa, initsol ) );
   SCIP_CALL( SCIPsetSepaFree( scip, sepa, freeplugin ) );
   SCIP_CALL( SCIPsetSepaExitsol( scip, sepa, exitsol ) );
   SCIP_CALL( SCIPaddBoolParam( scip, "presolving/neighborhoodtours/enabled",
                                "enable root neighborhood cycle-cover certificates", &data->enabled, FALSE, TRUE,
                                nullptr, nullptr ) );
   SCIP_CALL( SCIPaddBoolParam( scip, "presolving/neighborhoodtours/outsidetree",
                                "publish the certificate outside the tree, for the reported dual bound and the closing "
                                "test only",
                                &data->outsidetree, FALSE, FALSE, nullptr, nullptr ) );
   return SCIP_OKAY;
}
