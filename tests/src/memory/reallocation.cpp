/* Licensed under the Apache License, Version 2.0. */
/** Typed C++ public-macro contract, linked to the native C allocator with --wrap=realloc. */
#include "blockmemshell/memory.h"
#include <cstdio>
#include <cstdlib>
static bool refuse;
extern "C" void* __real_realloc(void*, size_t);
extern "C" void* __wrap_realloc(void* ptr, size_t size)
{
   return refuse ? NULL : __real_realloc(ptr,size);
}
#define CHECK(x) do { if( !(x) ) std::abort(); } while(0)
int main()
{
   struct Value { int x; };
   Value* ptr = NULL;
   int count = 3;
   CHECK(BMSreallocMemoryArray(&ptr,count++) != NULL && count == 4);
   ptr[0].x = 17;
   Value* old = ptr;
   refuse = true;
   CHECK(BMSreallocMemoryArray(&ptr,32) == NULL && ptr == old && ptr[0].x == 17);
   CHECK(BMSreallocMemorySize(&ptr,1024) == NULL && ptr == old);
   refuse = false;
   CHECK(BMSreallocMemoryArray(&ptr,32) != NULL && ptr[0].x == 17);
   BMSfreeMemoryArray(&ptr);
   BMS_BUFMEM* buf = BMScreateBufferMemory(1.0,1,0);
   CHECK(BMSreallocBufferMemoryArray(buf,&ptr,4) != NULL);
   old = ptr; ptr[0].x = 81; refuse = true;
   CHECK(BMSreallocBufferMemoryArray(buf,&ptr,128) == NULL && ptr == old && ptr[0].x == 81);
   refuse = false;
   BMSfreeBufferMemoryArray(buf,&ptr); BMSdestroyBufferMemory(&buf);
   std::puts("PASS typed C++ regular/buffer failure and expression return");
}
