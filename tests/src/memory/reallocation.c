/* Licensed under the Apache License, Version 2.0. */
/** Real realloc refusal and buffer ownership, with an explicitly tracked BMS diagnostic. */
#include "scip/config.h"
#undef SCIP_THREADSAFE
#undef NDEBUG
#define ENABLE_MEMLIST_CHECKS
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
static int failat;
static int calls;
static int failmalloc;
static void* refusingRealloc(void* ptr, size_t size)
{
   ++calls;
   if( failat > 0 && calls == failat )
      return NULL;
   return realloc(ptr, size);
}
static void* refusingMalloc(size_t size)
{
   if( failmalloc ) { failmalloc = 0; return NULL; }
   return malloc(size);
}
#define realloc refusingRealloc
#define malloc refusingMalloc
#include "blockmemshell/memory.c"
#undef realloc
#undef malloc
#define CHECK(x) do { if( !(x) ) { fprintf(stderr,"reallocation:%d: %s\n",__LINE__,#x); abort(); } } while(0)
static void regular(void)
{
   int* ptr = NULL;
   int* old;
   long long used;
   int n = 4;
   failmalloc = 1;
   CHECK(BMSallocMemoryArray(&ptr,4) == NULL && ptr == NULL);
   failat = 1; calls = 0;
   CHECK(BMSreallocMemoryArray(&ptr,4) == NULL && ptr == NULL);
   failat = 0;
   calls = 0;
   CHECK(BMSreallocMemoryArray(&ptr,n++) != NULL && n == 5 && calls == 1);
   ptr[0] = 1234; ptr[3] = -91; old = ptr;
   used = BMSgetMemoryUsed();
   failat = 1; calls = 0;
   CHECK(BMSreallocMemoryArray(&ptr,128) == NULL);
   CHECK(ptr == old && ptr[0] == 1234 && ptr[3] == -91);
   CHECK(BMSgetMemoryUsed() == used && BMSgetPointerSize(ptr) == 4*sizeof(*ptr));
   calls = 0;
   CHECK(BMSreallocMemorySize(&ptr,1024) == NULL && ptr == old);
   failat = 0;
   CHECK(BMSreallocMemoryArray(&ptr,SIZE_MAX) == NULL && ptr == old);
   CHECK(BMSgetMemoryUsed() == used);
   CHECK(BMSreallocMemorySize(&ptr,SIZE_MAX) == NULL && ptr == old && BMSgetMemoryUsed() == used);
   CHECK(BMSreallocMemoryArray(&ptr,128) != NULL && ptr[0] == 1234 && ptr[3] == -91);
   CHECK(BMSgetPointerSize(ptr) == 128*sizeof(*ptr));
   { uintptr_t address = (uintptr_t)ptr;
      CHECK(BMSreallocMemoryArray(&ptr,64) != NULL && (uintptr_t)ptr == address && ptr[0] == 1234);
      address = (uintptr_t)ptr;
      CHECK(BMSreallocMemoryArray(&ptr,1048576) != NULL && (uintptr_t)ptr != address && ptr[0] == 1234);
   }
   CHECK(BMSreallocMemorySize(&ptr,0) != NULL && BMSgetPointerSize(ptr) == 1);
   CHECK(BMSreallocMemoryArray(&ptr,0) != NULL && BMSgetPointerSize(ptr) == 1);
   BMSfreeMemoryArray(&ptr);
   CHECK(BMSgetMemoryUsed() == 0);
}
static void buffers(void)
{
   int k;
#ifndef SCIP_NOBUFFERMEM
   for( k = 1; k <= 3; ++k )
   {
      BMS_BUFMEM* buf = BMScreateBufferMemory(1.0,1,0);
      int* first = NULL;
      int* second = NULL;
      size_t cap;
      long long mem;
      CHECK(buf != NULL && BMSallocBufferMemoryArray(buf,&first,1) != NULL);
      *first = 42; cap = buf->ndata; mem = buf->totalmem;
      failat = k; calls = 0;
      CHECK(BMSallocBufferMemoryArray(buf,&second,1) == NULL && second == NULL);
      failat = 0;
      CHECK(calls == k && buf->ndata == cap && buf->firstfree == 1 && buf->totalmem == mem);
      CHECK(buf->used[0] && buf->data[0] == first && *first == 42);
      CHECK(BMSallocBufferMemoryArray(buf,&second,1) != NULL);
      BMSfreeBufferMemoryArray(buf,&second); BMSfreeBufferMemoryArray(buf,&first);
      BMSdestroyBufferMemory(&buf);
      CHECK(BMSgetMemoryUsed() == 0);
   }
   for( k = 0; k <= 1; ++k )
   {
      BMS_BUFMEM* buf = BMScreateBufferMemory(1.0,1,k);
      char* ptr = NULL;
      void* old;
      long long mem;
      size_t size;
      CHECK(BMSallocBufferMemoryArray(buf,&ptr,4) != NULL);
      old = ptr; size = buf->size[0]; mem = buf->totalmem;
      BMSfreeBufferMemoryArray(buf,&ptr);
      failat = 1; calls = 0;
      CHECK(BMSallocBufferMemoryArray(buf,&ptr,32) == NULL && ptr == NULL);
      failat = 0;
      CHECK(buf->data[0] == old && buf->size[0] == size && buf->totalmem == mem);
      CHECK(!buf->used[0] && buf->firstfree == 0);
      CHECK(BMSallocBufferMemoryArray(buf,&ptr,32) != NULL);
      if( k ) { size_t i; for( i = 0; i < 32; ++i ) CHECK(ptr[i] == 0); }
      BMSfreeBufferMemoryArray(buf,&ptr); BMSdestroyBufferMemory(&buf);
      CHECK(BMSgetMemoryUsed() == 0);
   }
#endif
   {
      BMS_BUFMEM* buf = BMScreateBufferMemory(1.0,1,0);
      int* ptr = NULL;
      int* old;
      CHECK(BMSreallocBufferMemoryArray(buf,&ptr,4) != NULL);
      ptr[0] = 99; old = ptr;
      failat = 1; calls = 0;
      CHECK(BMSreallocBufferMemoryArray(buf,&ptr,128) == NULL && ptr == old && *ptr == 99);
      calls = 0;
      CHECK(BMSreallocBufferMemorySize(buf,&ptr,2048) == NULL && ptr == old && *ptr == 99);
      failat = 0;
      CHECK(BMSreallocBufferMemoryArray(buf,&ptr,128) != NULL && *ptr == 99);
      BMSfreeBufferMemoryArray(buf,&ptr); BMSdestroyBufferMemory(&buf);
      CHECK(BMSgetMemoryUsed() == 0);
   }
}
static void blockContract(void)
{
   BMS_BLKMEM* mem = BMScreateBlockMemory(1,1);
   int* ptr = NULL;
   CHECK(mem != NULL && BMSallocBlockMemoryArray(mem,&ptr,4) != NULL);
   ptr[0] = 77;
#ifndef BMS_NOBLOCKMEM
   failmalloc = 1;
   CHECK(BMSreallocBlockMemoryArray(mem,&ptr,4,8192) == NULL && ptr == NULL);
   CHECK(BMSgetBlockMemoryUsed(mem) == 0);
#else
   { int* old = ptr;
      failat = 1; calls = 0;
      CHECK(BMSreallocBlockMemoryArray(mem,&ptr,4,8192) == NULL && ptr == old && ptr[0] == 77);
      failat = 0;
      BMSfreeBlockMemoryArray(mem,&ptr,4);
   }
#endif
   BMSdestroyBlockMemory(&mem);
   CHECK(BMSgetMemoryUsed() == 0);
}
static void runTest(void)
{
   regular(); buffers(); blockContract();
   puts("PASS regular/buffer real realloc refusal, retry, contents, logical state and genuine memlist teardown");
}
#ifdef REALLOCATION_STANDALONE
int main(void) { runTest(); return 0; }
#else
#include "include/scip_test.h"
Test(reallocation, ownership) { runTest(); }
#endif
