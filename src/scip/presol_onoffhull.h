/* Copyright (c) 2026. Licensed under the Apache License, Version 2.0. */
#ifndef SCIP_PRESOL_ONOFFHULL_H
#define SCIP_PRESOL_ONOFFHULL_H
#include "scip/def.h"
#include "scip/type_retcode.h"
#include "scip/type_scip.h"
#ifdef __cplusplus
extern "C"
{
#endif
   SCIP_EXPORT SCIP_RETCODE SCIPincludePresolOnOffHull(SCIP *scip);
   /** Reject widening a live certificate's acceptance tolerance; restart first. */
   SCIP_EXPORT SCIP_Bool SCIPonoffHullAllowsFeastol(SCIP *scip, SCIP_Real feastol);
#ifdef __cplusplus
}
#endif
#endif
