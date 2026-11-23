/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PARTITION_SCIP_ADAPTER_HPP
#define SCIP_PARTITION_SCIP_ADAPTER_HPP

#include "scip/floor_audit.hpp"
#include "scip/partition_certificate.hpp"
#include "scip/scip.h"
#include <string>

// Private source/certificate contract shared by the adapter and its linked tests.
namespace partitionpatterns {
namespace scipadapter {
struct Raw {
   Poly p;
   Q m{0}, h{0}, mb{0}, mt{0};
   int degree = 0;
   uint64_t visits = 1;
};
struct SourceRow {
   SCIP_CONS *cons;
   Poly p;
   Q lo{0}, hi{0};
   bool haslo = false, hashi = false;
   Raw raw;
};
struct Source {
   std::vector<SCIP_VAR *> vars;
   std::vector<std::pair<Q, Q>> bounds;
   std::vector<SourceRow> original;
   std::vector<Row> rows;
   Poly obj, binaryobj, lift;
   int carrier = -1;
   Q carriercoef{0}, epsilon{0};
   Raw epiraw;
   Q episide{0}, epicoef{0};
};
struct Plan {
   bool enabled = false, attempted = false, applicable = false, acted = false, ready = false,
        printed = false;
   double seconds = 0, enumeration = 0, search = 0;
   uint64_t columns = 0, scans = 0;
   std::string outcome = "refused", reason = "none";
   Q exactbound{0}, acceptedbound{0};
   Source source;
   std::chrono::steady_clock::time_point deadline;
   std::vector<Q> winner;
};

Q margin(const Raw &raw, const Q &side, const Q &epsilon);
Source read(SCIP *scip, Budget &budget);
Q safeBound(const Source &source, Q bound);
Q publicationBound(const Source &source, const Pool &pool, const Structure &structure,
                   const Q &optimum);
SCIP_RETCODE checkWinner(SCIP *scip, const Source &source, const std::vector<Q> &point,
                         const Q &optimum, SCIP_Bool *feasible, SCIP_SOL **output);
} // namespace scipadapter
} // namespace partitionpatterns

// The data type has a name of its own: a second C++ definition of
// SCIP_PresolData in the program would break the one-definition rule.
struct PartitionpatternsData {
   SCIP_Bool enabled = TRUE;
   int searchlimit = 200000000;
   partitionpatterns::scipadapter::Plan plan;
   scip_floor::Audit audit{"partitionpatterns"};
};
inline PartitionpatternsData *partitionpatternsData(SCIP_PRESOL *presol) {
   return reinterpret_cast<PartitionpatternsData *>(SCIPpresolGetData(presol));
}
#endif
