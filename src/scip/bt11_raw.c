/* One private, default-OFF, raw SCIPlpi image. PRELIMINARY_UNACCEPTED.
 * This does not reconstruct a model, a valid current point, or consumed-state equivalence.
 * Only one first selection and its first ordinary native call are eligible, process-wide.
 */
#ifdef SCIP_BT11_RAW_NATIVE
#include "scip/bt11_raw.h"
#include <stdint.h>
#include <float.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

#define B11_DIM 2048
#define B11_NZ 65536
#define B11_BYTES UINT64_C(67108864)
#define B11_VISITS UINT64_C(1048576)
#define B11_META 512
/* Outcomes: pending, captured, no native call, unsupported, error, aborted. */
enum { B11_PENDING=1, B11_CAPTURED, B11_NO_NATIVE, B11_UNSUPPORTED, B11_ERROR, B11_ABORTED };
/* Group validity: 0 not called; 1 successful; 2 empty (not called); 3 failed/partial unknown. */
static struct
{
   int selected, active, ended, outcome, reason, dispatches, calls, returned, algorithm;
   int index, side, varindex, status, probindex, lppos;
   int nr, nc, nz, gotnz, ipar[2], rc[16], valid[16], getters, nativecode;
   SCIP_OBJSEN sense;
   SCIP_Real endpoint, infinity, invalid, rpar[4];
   SCIP_Real obj[B11_DIM], lb[B11_DIM], ub[B11_DIM], lhs[B11_DIM], rhs[B11_DIM], val[B11_NZ];
   int beg[B11_DIM], ind[B11_NZ];
   const void* owner; /* Comparison-only token during the synchronous solve bracket; never serialized/dereferenced. */
   SCIP_LPI* lpi;     /* Comparison-only; never used after the bracket. */
   uint64_t bytes, visits;
   char path[4000];
} b11;

typedef char B11StorageBound[(sizeof(b11) + 8192 < 8388608) ? 1 : -1];
static void b11Finish(void);

static void b11Fail(int outcome, int reason)
{
   if( b11.outcome == B11_PENDING || b11.outcome == B11_CAPTURED )
   {
      b11.outcome = outcome;
      b11.reason = reason;
   }
}

static int b11Charge(uint64_t items, uint64_t bytes)
{
   if( items > B11_VISITS - b11.visits || bytes > B11_BYTES - b11.bytes )
   {
      b11Fail(B11_ERROR, 1);
      return 0;
   }
   b11.visits += items;
   b11.bytes += bytes;
   return 1;
}

static int b11Query(int group, SCIP_RETCODE rc)
{
   b11.rc[group] = (int)rc;
   b11.valid[group] = rc == SCIP_OKAY ? 1 : 3;
   if( rc != SCIP_OKAY )
   {
      b11Fail(B11_ERROR, 100 + group);
      return 0;
   }
   return 1;
}

/* Each call is reserved before entry. Getter internal allocation/work is not bounded here. */
#define B11_QUERY(g, nbytes, expression) do { \
   if( b11.getters >= 32 || !b11Charge(1, (uint64_t)(nbytes)) ) { b11Fail(B11_ERROR, 2); return; } \
   ++b11.getters; if( !b11Query((g), (expression)) ) return; \
} while(0)

void bt11RawSelect(const void* owner, int index, int side, int varindex, int status,
   int probindex, int lppos, SCIP_Real endpoint)
{
   const char* path;
   size_t n;
   const uint32_t endian = 1;
   if( b11.selected ) return;
   b11.selected = 1;
   b11.outcome = B11_PENDING;
   b11.owner = owner;
   b11.index = index; b11.side = side; b11.varindex = varindex; b11.status = status;
   b11.probindex = probindex; b11.lppos = lppos; b11.endpoint = endpoint;
   b11.nr = b11.nc = b11.nz = b11.gotnz = -1;
   b11.invalid = SCIP_INVALID;
   /* No inference from initialized bytes: only successful groups and declared prefixes are data.
    * On partial error the entire allocated scratch group remains explicitly unknown. */
   if( !b11Charge(1, sizeof(b11.obj)+sizeof(b11.lb)+sizeof(b11.ub)+sizeof(b11.lhs)
         +sizeof(b11.rhs)+sizeof(b11.val)+sizeof(b11.beg)+sizeof(b11.ind)) ) return;
   memset(b11.obj, 0xa5, sizeof(b11.obj)); memset(b11.lb, 0xa5, sizeof(b11.lb));
   memset(b11.ub, 0xa5, sizeof(b11.ub)); memset(b11.lhs, 0xa5, sizeof(b11.lhs));
   memset(b11.rhs, 0xa5, sizeof(b11.rhs)); memset(b11.val, 0xa5, sizeof(b11.val));
   memset(b11.beg, 0xa5, sizeof(b11.beg)); memset(b11.ind, 0xa5, sizeof(b11.ind));
   /* Qualification is intentionally restricted to the pinned binary64/little-endian ABI. */
   if( sizeof(SCIP_Real)!=8 || sizeof(int)!=4 || CHAR_BIT!=8 || DBL_MANT_DIG!=53
      || DBL_MAX_EXP!=1024 || *(const unsigned char*)&endian!=1 )
      b11Fail(B11_UNSUPPORTED, 3);
   path = getenv("SCIP_BT11_RAW_OUTPUT");
   if( path == NULL ) { b11Fail(B11_ERROR, 4); return; }
   for( n=0; n<sizeof(b11.path)-1 && path[n]!='\0'; ++n ) { }
   if( n==sizeof(b11.path)-1 ) { b11Fail(B11_ERROR, 5); return; }
   if( !b11Charge(n+1, n+1) ) return;
   memcpy(b11.path, path, n+1);
   if( atexit(b11Finish)!=0 ) b11Fail(B11_ERROR, 6);
}

void bt11RawBegin(const void* owner)
{
   if( b11.selected && b11.owner==owner && !b11.ended && b11.outcome==B11_PENDING )
      b11.active = 1;
}

void bt11RawDispatch(const void* owner, SCIP_LPI* lpi, int supported)
{
   if( !b11.active ) return;
   if( b11.owner!=owner || !supported ) { b11Fail(B11_UNSUPPORTED, 7); return; }
   if( b11.dispatches < 2 ) ++b11.dispatches;
   if( b11.dispatches!=1 ) { b11Fail(B11_UNSUPPORTED, 8); return; }
   b11.lpi = lpi;
}

void bt11RawEnter(const void* owner, SCIP_LPI* lpi, int algorithm, int supported)
{
   int j;
   if( !b11.active ) return;
   if( b11.calls < 2 ) ++b11.calls;
   if( b11.owner!=owner || b11.lpi!=lpi || b11.dispatches!=1 || !supported
      || b11.calls!=1 || (algorithm!=1 && algorithm!=2) )
   { b11Fail(B11_UNSUPPORTED, 9); return; }
   if( b11.outcome!=B11_PENDING ) return;
   b11.algorithm = algorithm;
   B11_QUERY(0, sizeof(int), SCIPlpiGetNRows(lpi, &b11.nr));
   B11_QUERY(1, sizeof(int), SCIPlpiGetNCols(lpi, &b11.nc));
   if( b11.nr<0 || b11.nr>B11_DIM || b11.nc<0 || b11.nc>B11_DIM )
   { b11Fail(B11_UNSUPPORTED, 10); return; }
   B11_QUERY(2, sizeof(int), SCIPlpiGetNNonz(lpi, &b11.nz));
   if( b11.nz<0 || b11.nz>B11_NZ || ((b11.nr==0 || b11.nc==0) && b11.nz!=0) )
   { b11Fail(B11_UNSUPPORTED, 11); return; }
   B11_QUERY(3, sizeof(b11.sense), SCIPlpiGetObjsen(lpi, &b11.sense));
   if( b11.sense!=SCIP_OBJSEN_MINIMIZE && b11.sense!=SCIP_OBJSEN_MAXIMIZE )
   { b11Fail(B11_UNSUPPORTED, 12); return; }
   if( b11.nc>0 )
   {
      /* The pinned GetCols writes exactly nc offsets, no sentinel. The snapshot assumes
       * a coherent, single-threaded native object between count and copy. Native internal
       * consistency/hidden mutation is not proved by this observer. No mutation is requested. */
      B11_QUERY(4, sizeof(b11.lb)+sizeof(b11.ub)+sizeof(b11.beg)+sizeof(b11.ind)+sizeof(b11.val),
         SCIPlpiGetCols(lpi, 0, b11.nc-1, b11.lb, b11.ub, &b11.gotnz, b11.beg, b11.ind, b11.val));
      if( b11.gotnz!=b11.nz ) { b11Fail(B11_ERROR, 13); return; }
      for( j=0; j<b11.nc; ++j )
      {
         if( !b11Charge(1, 2*sizeof(int)) ) return;
         if( b11.beg[j]<0 || b11.beg[j]>b11.nz || (j==0 && b11.beg[j]!=0)
            || (j>0 && b11.beg[j]<b11.beg[j-1]) ) { b11Fail(B11_ERROR, 14); return; }
      }
      for( j=0; j<b11.nz; ++j )
      {
         if( !b11Charge(1, sizeof(int)) ) return;
         if( b11.ind[j]<0 || b11.ind[j]>=b11.nr ) { b11Fail(B11_ERROR, 15); return; }
      }
      B11_QUERY(5, sizeof(b11.obj), SCIPlpiGetObj(lpi, 0, b11.nc-1, b11.obj));
   }
   else { b11.valid[4]=b11.valid[5]=2; b11.gotnz=0; }
   if( b11.nr>0 )
   {
      B11_QUERY(6, sizeof(b11.lhs)+sizeof(b11.rhs), SCIPlpiGetSides(lpi, 0, b11.nr-1, b11.lhs, b11.rhs));
   }
   else b11.valid[6]=2;
   B11_QUERY(7, sizeof(int), SCIPlpiGetIntpar(lpi, SCIP_LPPAR_LPITLIM, &b11.ipar[0]));
   B11_QUERY(8, sizeof(int), SCIPlpiGetIntpar(lpi, SCIP_LPPAR_PRESOLVING, &b11.ipar[1]));
   B11_QUERY(9, sizeof(SCIP_Real), SCIPlpiGetRealpar(lpi, SCIP_LPPAR_FEASTOL, &b11.rpar[0]));
   B11_QUERY(10, sizeof(SCIP_Real), SCIPlpiGetRealpar(lpi, SCIP_LPPAR_DUALFEASTOL, &b11.rpar[1]));
   B11_QUERY(11, sizeof(SCIP_Real), SCIPlpiGetRealpar(lpi, SCIP_LPPAR_OBJLIM, &b11.rpar[2]));
   B11_QUERY(12, sizeof(SCIP_Real), SCIPlpiGetRealpar(lpi, SCIP_LPPAR_LPTILIM, &b11.rpar[3]));
   if( b11.getters>=32 || !b11Charge(1, sizeof(SCIP_Real)) ) return;
   ++b11.getters; b11.infinity=SCIPlpiInfinity(lpi); b11.valid[13]=1;
   b11.outcome = B11_CAPTURED;
}

void bt11RawReturn(const void* owner, SCIP_LPI* lpi, SCIP_RETCODE retcode)
{
   if( !b11.active || b11.calls!=1 || b11.returned ) return;
   if( b11.owner!=owner || b11.lpi!=lpi ) { b11Fail(B11_UNSUPPORTED, 16); return; }
   b11.nativecode=(int)retcode; b11.returned=1;
   if( retcode!=SCIP_OKAY ) b11Fail(B11_ERROR, 17);
}

void bt11RawEnd(const void* owner)
{
   if( !b11.active ) return;
   if( b11.owner!=owner ) b11Fail(B11_UNSUPPORTED, 18);
   if( b11.outcome==B11_PENDING ) b11Fail(B11_NO_NATIVE, 19);
   b11.active=0; b11.ended=1; b11.owner=NULL; b11.lpi=NULL;
}

static void b11U32(unsigned char* p, uint32_t v)
{
   p[0]=(unsigned char)v; p[1]=(unsigned char)(v>>8); p[2]=(unsigned char)(v>>16); p[3]=(unsigned char)(v>>24);
}
static void b11U64(unsigned char* p, uint64_t v)
{
   b11U32(p,(uint32_t)v); b11U32(p+4,(uint32_t)(v>>32));
}

/* No retry or overwrite on a partial write. The footer authenticates only complete packets. */
static int b11Write(int fd, const void* data, size_t n, uint64_t* hash)
{
   const unsigned char* p=(const unsigned char*)data;
   size_t j;
   for( j=0; j<n; ++j ) { *hash ^= p[j]; *hash *= UINT64_C(1099511628211); }
   if( write(fd,data,n)!=(ssize_t)n ) return 0;
   return 1;
}

static void b11Finish(void)
{
   unsigned char header[16+B11_META], tail[16];
   char receipt[2048], receiptpath[sizeof(b11.path)+6];
   uint64_t hash=UINT64_C(14695981039346656037);
   size_t payload=sizeof(b11.obj)+sizeof(b11.lb)+sizeof(b11.ub)+sizeof(b11.lhs)+sizeof(b11.rhs)
      +sizeof(b11.beg)+sizeof(b11.ind)+sizeof(b11.val);
   int fd, ok=0, savederrno=0, n, j;
   if( b11.outcome==B11_PENDING || b11.active || (b11.outcome==B11_CAPTURED && !b11.returned) )
      b11Fail(B11_ABORTED, 20);
   if( !b11Charge((uint64_t)(sizeof(header)+payload), 2*(uint64_t)(sizeof(header)+payload+sizeof(tail))+sizeof(header)+sizeof(tail)) ) return;
   memset(header,0,sizeof(header)); memcpy(header,"B11RAW01",8); b11U32(header+8,1); b11U32(header+12,B11_META);
#define B11_PUT(off,v) b11U32(header+16+(off),(uint32_t)(v))
   B11_PUT(0,b11.outcome); B11_PUT(4,b11.reason); B11_PUT(8,b11.index); B11_PUT(12,b11.side);
   B11_PUT(16,b11.varindex); B11_PUT(20,b11.status); B11_PUT(24,b11.probindex); B11_PUT(28,b11.lppos);
   B11_PUT(32,b11.algorithm); B11_PUT(36,b11.calls); B11_PUT(40,b11.dispatches); B11_PUT(44,b11.returned);
   B11_PUT(48,b11.nativecode); B11_PUT(52,b11.nr); B11_PUT(56,b11.nc); B11_PUT(60,b11.nz);
   B11_PUT(64,b11.gotnz); B11_PUT(68,b11.sense); B11_PUT(72,b11.getters); B11_PUT(76,1);
   /* Four qualification flags at 80..95 are always false; no model or point claim. */
   B11_PUT(96,8); B11_PUT(100,4); B11_PUT(104,1); B11_PUT(108,b11.active); B11_PUT(112,b11.ended);
   for( j=0; j<16; ++j ) { B11_PUT(128+4*j,b11.rc[j]); B11_PUT(192+4*j,b11.valid[j]); }
   memcpy(header+16+256,&b11.endpoint,8); memcpy(header+16+264,&b11.infinity,8);
   memcpy(header+16+272,&b11.invalid,8); memcpy(header+16+280,b11.rpar,32);
   B11_PUT(312,b11.ipar[0]); B11_PUT(316,b11.ipar[1]);
   b11U64(header+16+320,b11.bytes); b11U64(header+16+328,b11.visits);
   memcpy(header+16+352,"PRELIMINARY_UNACCEPTED",22);
   fd=open(b11.path,O_CREAT|O_EXCL|O_WRONLY,0600);
   if( fd>=0 )
   {
      ok=b11Write(fd,header,sizeof(header),&hash);
#define B11_WRITE(field) if(ok) ok=b11Write(fd,b11.field,sizeof(b11.field),&hash)
      B11_WRITE(obj); B11_WRITE(lb); B11_WRITE(ub); B11_WRITE(lhs); B11_WRITE(rhs);
      B11_WRITE(beg); B11_WRITE(ind); B11_WRITE(val);
      memcpy(tail,"B11END01",8); b11U64(tail+8,hash);
      if( ok ) ok=write(fd,tail,sizeof(tail))==(ssize_t)sizeof(tail);
      if( !ok ) savederrno=errno;
      if( close(fd)!=0 ) { ok=0; savederrno=errno; }
   }
   else savederrno=errno;
   n=snprintf(receipt,sizeof(receipt),"{\"status\":\"PRELIMINARY_UNACCEPTED\",\"outcome\":%d,\"reason\":%d,\"packet_written\":%s,\"write_errno\":%d,\"native_return_valid\":%d,\"native_retcode\":%d,\"active_bytes\":%llu,\"active_visits\":%llu,\"collector_storage\":%llu,\"full_capture_qualified\":false,\"original_map_qualified\":false,\"current_point_qualified\":false,\"performance_qualified\":false,\"native_internal_and_disarmed_cost\":\"UNKNOWN\"}\n",b11.outcome,b11.reason,ok?"true":"false",savederrno,b11.returned,b11.nativecode,(unsigned long long)b11.bytes,(unsigned long long)b11.visits,(unsigned long long)sizeof(b11));
   if( n>0 && (size_t)n<sizeof(receipt) )
   {
      memcpy(receiptpath,b11.path,strlen(b11.path)); memcpy(receiptpath+strlen(b11.path),".json",6);
      fd=open(receiptpath,O_CREAT|O_EXCL|O_WRONLY,0600);
      if( fd>=0 ) { (void)write(fd,receipt,(size_t)n); (void)close(fd); }
   }
}
#endif
