/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PRESOL_BINARYALIASES_H
#define SCIP_PRESOL_BINARYALIASES_H
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C" {
#endif
/** Includes the default-off binary endpoint/strict-domination presolver. */
SCIP_EXPORT SCIP_RETCODE SCIPincludePresolBinaryaliases(SCIP* scip);
#ifdef __cplusplus
}
#endif
#endif
