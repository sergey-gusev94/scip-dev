/* Private raw structural diagnostic. No API or storage exists without the define. */
#ifndef SCIP_BT11_RAW_H
#define SCIP_BT11_RAW_H
#ifdef SCIP_BT11_RAW_NATIVE
#include "lpi/lpi.h"
void bt11RawSelect(const void* owner, int index, int side, int varindex, int status,
   int probindex, int lppos, SCIP_Real endpoint);
void bt11RawBegin(const void* owner);
void bt11RawDispatch(const void* owner, SCIP_LPI* lpi, int supported);
void bt11RawEnter(const void* owner, SCIP_LPI* lpi, int algorithm, int supported);
void bt11RawReturn(const void* owner, SCIP_LPI* lpi, SCIP_RETCODE retcode);
void bt11RawEnd(const void* owner);
#endif
#endif
