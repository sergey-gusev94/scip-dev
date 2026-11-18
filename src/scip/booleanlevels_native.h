/* Copyright (c) 2026 Zuse Institute Berlin (ZIB). Apache-2.0. */
#ifndef SCIP_BOOLEANLEVELS_NATIVE_H
#define SCIP_BOOLEANLEVELS_NATIVE_H
#include "scip/scip.h"
SCIP_RETCODE SCIPpresolveBooleanLevels(SCIP *scip, SCIP_Bool *applicable, SCIP_Bool *acted,
                                       int *changes, double maxseconds);
#endif
