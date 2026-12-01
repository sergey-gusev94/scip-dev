#* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
#*                                                                           *
#*                  This file is part of the program and library             *
#*         SCIP --- Solving Constraint Integer Programs                      *
#*                                                                           *
#*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      *
#*                                                                           *
#*  Licensed under the Apache License, Version 2.0 (the "License");          *
#*  you may not use this file except in compliance with the License.         *
#*  You may obtain a copy of the License at                                  *
#*                                                                           *
#*      http://www.apache.org/licenses/LICENSE-2.0                           *
#*                                                                           *
#*  Unless required by applicable law or agreed to in writing, software      *
#*  distributed under the License is distributed on an "AS IS" BASIS,        *
#*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. *
#*  See the License for the specific language governing permissions and      *
#*  limitations under the License.                                           *
#*                                                                           *
#*  You should have received a copy of the Apache-2.0 license                *
#*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         *
#*                                                                           *
#* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *

#@file    tests/CMakeLists.txt
#@brief   CMake lists file for including unit tests
#@author  Gregor Hendel

include(CTest)

# A shared libscip exports only the public interface. A test that compiles a private SCIP source, or needs SCIP
# internals, links in shared builds against this static copy of libscip's sources instead.
function(scip_static_test_core)
    if(NOT SHARED OR TARGET scip_allocation_test_core)
        return()
    endif()
    # Source properties are scoped to the directory that sets them, and only CMake 3.18 can read those of src/,
    # such as a source's C++ standard. An older CMake would build this copy with wrong flags.
    if(CMAKE_VERSION VERSION_LESS 3.18)
        message(FATAL_ERROR "The static test copy of libscip in a shared build needs CMake 3.18 or later")
    endif()
    get_target_property(allocation_sources libscip SOURCES)
    get_target_property(allocation_source_dir libscip SOURCE_DIR)
    set(allocation_absolute_sources)
    foreach(allocation_source IN LISTS allocation_sources)
        get_filename_component(allocation_source "${allocation_source}" ABSOLUTE BASE_DIR "${allocation_source_dir}")
        list(APPEND allocation_absolute_sources "${allocation_source}")
        foreach(allocation_property COMPILE_OPTIONS COMPILE_FLAGS COMPILE_DEFINITIONS LANGUAGE)
            get_source_file_property(allocation_value "${allocation_source}"
                DIRECTORY "${allocation_source_dir}" ${allocation_property})
            if(allocation_value)
                set_property(SOURCE "${allocation_source}" PROPERTY ${allocation_property} "${allocation_value}")
            endif()
        endforeach()
    endforeach()
    add_library(scip_allocation_test_core STATIC EXCLUDE_FROM_ALL ${allocation_absolute_sources})
    foreach(allocation_property INCLUDE_DIRECTORIES COMPILE_OPTIONS COMPILE_DEFINITIONS)
        get_target_property(allocation_values libscip ${allocation_property})
        if(allocation_values)
            set_property(TARGET scip_allocation_test_core PROPERTY ${allocation_property} "${allocation_values}")
        endif()
    endforeach()
    get_target_property(allocation_links libscip LINK_LIBRARIES)
    target_link_libraries(scip_allocation_test_core PUBLIC ${allocation_links})
    target_include_directories(scip_allocation_test_core PUBLIC ${PROJECT_BINARY_DIR} ${CMAKE_CURRENT_SOURCE_DIR}/../src)
    target_compile_definitions(scip_allocation_test_core PUBLIC SCIP_STATIC_DEFINE)
    add_dependencies(scip_allocation_test_core scip_update_githash)
endfunction()

add_executable(unittest-onoffhull-math EXCLUDE_FROM_ALL src/presol/onoffhull_math.cpp)
target_include_directories(unittest-onoffhull-math PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../src)
add_test(NAME unittest-onoffhull-math-build
    COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --target unittest-onoffhull-math)
add_test(NAME unittest-onoffhull-math COMMAND unittest-onoffhull-math)
set_tests_properties(unittest-onoffhull-math PROPERTIES DEPENDS unittest-onoffhull-math-build)


# The feature's C++ interval and native acceptance checks need no Criterion.
# The test calls SCIP functions that a shared libscip does not export: SCIPinterrupted() (interrupt.h),
# SCIPclockSetTime() (clock.h) and the separator's private test hook SCIPfrustratedcyclesBasicPowers(). A shared
# build links it against the static test copy of libscip instead of widening the library's interface.
# Ordinary shared builds still configure with an older CMake; they only lack this test, and say so.
if(SHARED AND CMAKE_VERSION VERSION_LESS 3.18)
    message(WARNING "unittest-frustratedcycles is not available: a shared build needs CMake 3.18 or later for it")
else()
    add_executable(unittest-frustratedcycles EXCLUDE_FROM_ALL src/sepa/frustratedcycles.cpp)
    if(SHARED)
        scip_static_test_core()
        target_link_libraries(unittest-frustratedcycles PRIVATE scip_allocation_test_core)
    else()
        target_link_libraries(unittest-frustratedcycles PRIVATE libscip)
    endif()
    target_include_directories(unittest-frustratedcycles PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../src)
    add_dependencies(unittests unittest-frustratedcycles)
    add_test(NAME frustratedcycles-build
        COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --target unittest-frustratedcycles --parallel 4)
    add_test(NAME frustratedcycles COMMAND unittest-frustratedcycles)
    set_tests_properties(frustratedcycles-build PROPERTIES RESOURCE_LOCK libscip)
    set_tests_properties(frustratedcycles PROPERTIES DEPENDS frustratedcycles-build RESOURCE_LOCK libscip)
endif()

# Registration and order of the separators: the current default plugins with and without this separator's include.
add_executable(unittest-frustratedcycles-order EXCLUDE_FROM_ALL src/sepa/frustratedcycles_order.cpp)
target_include_directories(unittest-frustratedcycles-order PRIVATE ${PROJECT_BINARY_DIR} ${CMAKE_CURRENT_SOURCE_DIR}/../src)
target_link_libraries(unittest-frustratedcycles-order PRIVATE libscip)
add_dependencies(unittests unittest-frustratedcycles-order)
add_test(NAME frustratedcycles-order-build
    COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --target unittest-frustratedcycles-order --parallel 4)
add_test(NAME frustratedcycles-order COMMAND unittest-frustratedcycles-order)
set_tests_properties(frustratedcycles-order-build PROPERTIES RESOURCE_LOCK libscip)
set_tests_properties(frustratedcycles-order PROPERTIES DEPENDS frustratedcycles-order-build RESOURCE_LOCK libscip)
add_executable(unittest-relax-facilitylagrangian EXCLUDE_FROM_ALL
    src/relax/facilitylagrangian.cpp)
target_include_directories(unittest-relax-facilitylagrangian PRIVATE
    ${PROJECT_BINARY_DIR} ${CMAKE_CURRENT_SOURCE_DIR}/../src)
target_link_libraries(unittest-relax-facilitylagrangian libscip)
add_test(NAME facilitylagrangian COMMAND unittest-relax-facilitylagrangian)
# Header-only arithmetic tests also run in the benchmark's GMP-off build.
add_executable(unittest-dualgap-certificate EXCLUDE_FROM_ALL dualgap_certificate.cpp)
target_include_directories(unittest-dualgap-certificate PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../src ${Boost_INCLUDE_DIRS})
target_compile_features(unittest-dualgap-certificate PRIVATE cxx_std_17)
add_test(NAME dualgap-certificate COMMAND unittest-dualgap-certificate)
add_executable(dualgap-scan EXCLUDE_FROM_ALL dualgap_scan.cpp)
target_link_libraries(dualgap-scan PRIVATE libscip)
add_executable(unittest-dualgap-native EXCLUDE_FROM_ALL dualgap_native.cpp)
target_link_libraries(unittest-dualgap-native PRIVATE libscip)
target_compile_definitions(unittest-dualgap-native PRIVATE DUALGAP_DATA_DIR="${CMAKE_CURRENT_SOURCE_DIR}/data/dualgap")
add_test(NAME dualgap-native COMMAND unittest-dualgap-native)

# Publication checks run without Criterion or GMP/MPFR.
add_executable(unittest-reflectionrescue-publication EXCLUDE_FROM_ALL
    src/presol/reflectionrescue_publication.cpp)
target_link_libraries(unittest-reflectionrescue-publication PRIVATE libscip)
target_include_directories(unittest-reflectionrescue-publication PRIVATE
    ${PROJECT_BINARY_DIR} ${CMAKE_CURRENT_SOURCE_DIR}/../src ${Boost_INCLUDE_DIRS})
add_test(NAME reflectionrescue-publication COMMAND unittest-reflectionrescue-publication)
add_executable(unittest-booleanlowreach-publication EXCLUDE_FROM_ALL
    src/presol/booleanlowreach_publication.cpp)
target_link_libraries(unittest-booleanlowreach-publication PRIVATE libscip)
target_include_directories(unittest-booleanlowreach-publication PRIVATE
    ${PROJECT_BINARY_DIR} ${CMAKE_CURRENT_SOURCE_DIR}/../src ${Boost_INCLUDE_DIRS})
add_test(NAME booleanlowreach-publication COMMAND unittest-booleanlowreach-publication)
# This exact/native certificate test does not require Criterion.
# It compiles the separator's source, which calls SCIP functions a shared libscip does not export.
# Ordinary shared builds still configure with an older CMake; they only lack this test, and say so.
if(SHARED AND CMAKE_VERSION VERSION_LESS 3.18)
    message(WARNING "unittest-optionzonotopes is not available: a shared build needs CMake 3.18 or later for it")
else()
    add_executable(unittest-optionzonotopes EXCLUDE_FROM_ALL optionzonotopes.cpp)
    target_include_directories(unittest-optionzonotopes PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../src)
    if(SHARED)
        scip_static_test_core()
        target_link_libraries(unittest-optionzonotopes scip_allocation_test_core)
    else()
        target_link_libraries(unittest-optionzonotopes libscip)
    endif()
    add_dependencies(unittests unittest-optionzonotopes)
    add_test(NAME optionzonotopes-build
        COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --target unittest-optionzonotopes --parallel 4)
    add_test(NAME optionzonotopes COMMAND unittest-optionzonotopes)
    set_tests_properties(optionzonotopes-build PROPERTIES RESOURCE_LOCK libscip)
    set_tests_properties(optionzonotopes PROPERTIES DEPENDS optionzonotopes-build RESOURCE_LOCK libscip)
endif()

#
# this directory contains unit tests for certain units of SCIP
#
# the build file generation recursively scans all src-directories for
# C-files and creates an executable that respects the given directory
# structure (relative to ./src/) in the build directory under tests/.
# The executable is dynamically linked to (and automatically depends on)
# the generated SCIP library.
#
# Finally, a test is added for every executable.
#

#
# define the C99 standard for older compilers (gcc < 5.0)
#
set(CMAKE_C_STANDARD 99)
set(CMAKE_C_STANDARD_REQUIRED on)

# Ipopt's linear solvers start one OpenMP thread per CPU unless told otherwise. On a many-core
# machine the spinning threads make a tiny NLP solve hundreds of times slower, and tests that set
# SCIP's CPU clock also count their CPU time. Tests that solve NLPs under a time limit or a test
# timeout therefore run single-threaded, as benchmark runs do.
set(SINGLE_THREAD_ENV "OMP_NUM_THREADS=1;OPENBLAS_NUM_THREADS=1")

#
# unit tests depend on the presence of the Criterion framework
#
if( CRITERION_FOUND )

    #
    # glob recurse into the src/ subdirectory and collect all C-files
    #
    file(GLOB_RECURSE TEST_SRCS RELATIVE ${CMAKE_CURRENT_SOURCE_DIR}/src
        ${CMAKE_CURRENT_SOURCE_DIR}/src/*.c)
    list(APPEND TEST_SRCS presol/onehot_source_acceptance.cpp)
    list(APPEND TEST_SRCS presol/booleanlowreach_core.cpp)
    list(APPEND TEST_SRCS presol/integerenergy_arithmetic.cpp)
    list(APPEND TEST_SRCS presol/reflectionrescue_core.cpp)

    list(APPEND TEST_SRCS misc/pumpfloors.cpp)
    list(APPEND TEST_SRCS presol/conditioned_assignment.cpp)

    #
    # besides Criterion, we also include the current source directory for test specific implementations,
    # and the source directory of the parent SCIP directory to be able to include C-sources of SCIP
    # into our unittests
    #
    include_directories(BEFORE PUBLIC ${CRITERION_INCLUDE_DIRS} ${CMAKE_CURRENT_SOURCE_DIR} ${CMAKE_CURRENT_SOURCE_DIR}/../src)

    if(SANITIZE)
        find_package(Sanitizers)
    endif(SANITIZE)

    #
    # Prepare unit test executable for every source file
    #
    foreach(testSrc ${TEST_SRCS})
        #
        # extract the filename without an extension and directory (NAME_WE)
        # and extract the directory name (DIRECTORY) in dedicated variables.
        #
        get_filename_component(testName ${testSrc} NAME_WE)
        get_filename_component(dir ${testSrc} DIRECTORY)

        # intel compiler segfaults on cons_nonlinear, so skip these tests when compiler is intel
        if((CMAKE_CXX_COMPILER_ID MATCHES "Intel") AND (${dir} STREQUAL "cons/nonlinear"))
            continue()
        endif()


        #
        # replace forward slashes by hyphens
        #
        string(REPLACE "/" "-" dirhyphen ${dir})
        set(testName "unittest-${dirhyphen}-${testName}")

        #
        # add compile target
        #
        add_executable(${testName} src/${testSrc})
        if(testName STREQUAL "unittest-presol-conditioned_assignment")
            target_compile_features(${testName} PRIVATE cxx_std_17)
        endif()

        #
        # link the executable against both criterion and the SCIP library target
        #
        # Included native owners need private SCIP symbols and an allocator in the
        # executable. A shared libscip hides those symbols and bypasses --wrap.
        # Every test that compiles a private SCIP source links the same way: such a source may
        # call any SCIP function, and the shared libscip exports only the public interface.
        # potts_registration renames library functions in its included sources; a static copy
        # would define them a second time.
        file(STRINGS ${CMAKE_CURRENT_SOURCE_DIR}/src/${testSrc} private_source_includes
            REGEX "^#include \"(scip|lpi|blockmemshell|symmetry|tclique|dijkstra)/[A-Za-z0-9_]+\\.c\"")
        if(testName STREQUAL "unittest-presol-potts_registration")
            set(private_source_includes)
        endif()
        if(private_source_includes OR testName MATCHES "^unittest-(lp-(rowallocation|lpallocation)|memory-(reallocation|callercapacity)|misc-pluginorder)$")
            scip_static_test_core()
            if(SHARED)
                target_link_libraries(${testName} ${CRITERION_LIBRARIES} scip_allocation_test_core m)
            else()
                target_link_libraries(${testName} ${CRITERION_LIBRARIES} libscip m)
            endif()
        else()
            target_link_libraries(${testName} ${CRITERION_LIBRARIES} libscip m)
        endif()

        # These tests intercept real libc realloc refusals at the ELF linker boundary.
        if(testName STREQUAL "unittest-lp-lpallocation" OR testName STREQUAL "unittest-memory-callercapacity")
            if(NOT UNIX OR APPLE)
                set_target_properties(${testName} PROPERTIES EXCLUDE_FROM_ALL TRUE)
                continue()
            endif()
            set_property(TARGET ${testName} APPEND_STRING PROPERTY LINK_FLAGS " -Wl,--wrap=realloc")
        endif()


        if(SANITIZE)
            add_sanitizers(${testName})
        endif(SANITIZE)

        #
        # use the directory name (relative to src/) to build the executable
        #
        set_target_properties(${testName} PROPERTIES
            RESOURCE_LOCK libscip
            RUNTIME_OUTPUT_DIRECTORY ${dir})
        #
        # add the newly created executable to the dependencies of the unittest target
        #
        add_dependencies(unittests ${testName})

        #
        # add a test to build this unit test
        #
        add_test(NAME ${testName}-build
                COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --target ${testName}
                )

        #
        # avoid that several build jobs try to concurrently build the SCIP library
        # note that this ressource lock name is not the actual libscip target
        #
        set_tests_properties(${testName}-build
                            PROPERTIES
                                RESOURCE_LOCK libscip
                            )

        #
        # Finally, add the executable as a test to the test framework
        #
        if( COVERAGE )
            set( ADDITIONAL_FLAGS "--no-early-exit" )
        else()
            set( ADDITIONAL_FLAGS "" )
        endif()

        if(NOT ((${testName} STREQUAL "unittest-cons-nonlinear-vertexpolyhedral") AND (${LPS} STREQUAL "xprs")))
        add_test(NAME ${testName}
            COMMAND $<TARGET_FILE:${testName}> ${ADDITIONAL_FLAGS}
            WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}
            )
        set_tests_properties(${testName}
                            PROPERTIES
                                DEPENDS ${testName}-build
                                RESOURCE_LOCK libscip
                            )
        endif()  # LP Error: Xpress returned 120, #3724 (LPS=xprs, unittest-cons-nonlinear-vertexpolyhedral)
    endforeach(testSrc)
    # The Intel guard above skips the cons/nonlinear tests, so set the property only where the
    # test exists.
    foreach(pinned unittest-cons-nonlinear-powdomain unittest-presol-onoffhull)
        if(TEST ${pinned})
            set_tests_properties(${pinned} PROPERTIES ENVIRONMENT "${SINGLE_THREAD_ENV}")
        endif()
    endforeach()
endif()

# This feature's exact arithmetic tests also run in the benchmark's GMP-off build.
add_executable(unittest-exclusive-regions EXCLUDE_FROM_ALL exclusive_regions_test.cpp)
target_link_libraries(unittest-exclusive-regions libscip)
target_include_directories(unittest-exclusive-regions PRIVATE ${PROJECT_SOURCE_DIR}/src)

target_compile_definitions(unittest-exclusive-regions PRIVATE EXCLUSIVE_REGION_TEST_CIP="${CMAKE_CURRENT_SOURCE_DIR}/data/exclusive_regions_implicit.cip")
# These C++ certificate tests use assertions, including in release builds.
foreach(kind core native)
    set(name unittest-presol-locationallocation-${kind})
    add_executable(${name} EXCLUDE_FROM_ALL src/presol/locationallocation_${kind}.cpp)
    target_include_directories(${name} BEFORE PRIVATE ${PROJECT_BINARY_DIR} ${PROJECT_SOURCE_DIR}/src)
    target_compile_features(${name} PRIVATE cxx_std_17)
    if(MSVC)
        target_compile_options(${name} PRIVATE /UNDEBUG)
    else()
        target_compile_options(${name} PRIVATE -UNDEBUG)
    endif()
    if(kind STREQUAL "native")
        target_link_libraries(${name} libscip)
    endif()
    add_test(NAME ${name}-build COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --target ${name})
    set_tests_properties(${name}-build PROPERTIES RESOURCE_LOCK libscip)
    add_test(NAME ${name} COMMAND $<TARGET_FILE:${name}>)
    set_tests_properties(${name} PROPERTIES DEPENDS ${name}-build RESOURCE_LOCK libscip)
    if(kind STREQUAL "native")
        set_tests_properties(${name} PROPERTIES ENVIRONMENT "${SINGLE_THREAD_ENV}")
    endif()
endforeach()

# Header-only rational certificate regressions do not need Criterion.
add_executable(unittest-presol-mixfix EXCLUDE_FROM_ALL src/presol/mixfix_certificate.cpp)
target_include_directories(unittest-presol-mixfix PRIVATE ${PROJECT_SOURCE_DIR}/src ${Boost_INCLUDE_DIRS})
add_test(NAME mixfix-certificate-build
    COMMAND ${CMAKE_COMMAND} --build ${PROJECT_BINARY_DIR} --config $<CONFIG>
        --target unittest-presol-mixfix --parallel 4)
add_test(NAME mixfix-certificate COMMAND unittest-presol-mixfix)
set_tests_properties(mixfix-certificate-build PROPERTIES RESOURCE_LOCK libscip)
set_tests_properties(mixfix-certificate PROPERTIES DEPENDS mixfix-certificate-build RESOURCE_LOCK libscip)

# Inspect actual original-constraint flags through the native capture adapter.
add_executable(unittest-presol-mixfix-capture EXCLUDE_FROM_ALL src/presol/mixfix_capture.cpp)
target_include_directories(unittest-presol-mixfix-capture PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR} ${Boost_INCLUDE_DIRS})
target_compile_features(unittest-presol-mixfix-capture PRIVATE cxx_std_14)
target_link_libraries(unittest-presol-mixfix-capture PRIVATE libscip)
add_test(NAME mixfix-capture-build
    COMMAND ${CMAKE_COMMAND} --build ${PROJECT_BINARY_DIR} --config $<CONFIG>
        --target unittest-presol-mixfix-capture --parallel 4)
add_test(NAME mixfix-capture COMMAND unittest-presol-mixfix-capture)
set_tests_properties(mixfix-capture-build PROPERTIES RESOURCE_LOCK libscip)
set_tests_properties(mixfix-capture PROPERTIES DEPENDS mixfix-capture-build RESOURCE_LOCK libscip)
# The stored-row certificate regression does not require Criterion.
add_executable(sharedservice-row-test src/sepa/sharedservice_row.cpp)
target_include_directories(sharedservice-row-test PRIVATE ${PROJECT_SOURCE_DIR}/src)
target_link_libraries(sharedservice-row-test PRIVATE libscip)
add_test(NAME sharedservice-row-test COMMAND sharedservice-row-test)
set_tests_properties(sharedservice-row-test PROPERTIES TIMEOUT 30 RESOURCE_LOCK libscip)

add_executable(sharedservice-tolerance-test src/sepa/sharedservice_tolerance.cpp)
target_link_libraries(sharedservice-tolerance-test PRIVATE libscip)
add_test(NAME sharedservice-tolerance-test COMMAND sharedservice-tolerance-test)
set_tests_properties(sharedservice-tolerance-test PROPERTIES TIMEOUT 30 RESOURCE_LOCK libscip)

add_executable(sharedservicemodels-test src/relax/sharedservicemodels.cpp)
target_include_directories(sharedservicemodels-test PRIVATE ${PROJECT_SOURCE_DIR}/src)
add_test(NAME sharedservicemodels-test COMMAND sharedservicemodels-test)
set_tests_properties(sharedservicemodels-test PROPERTIES TIMEOUT 15)

add_executable(sharedservice-premise-test src/sepa/sharedservice_premise.cpp)
target_include_directories(sharedservice-premise-test PRIVATE ${PROJECT_SOURCE_DIR}/src)
target_link_libraries(sharedservice-premise-test PRIVATE libscip)
add_test(NAME sharedservice-premise-test COMMAND sharedservice-premise-test ${PROJECT_SOURCE_DIR}/tests/src/sepa/sharedservice_aggregated.cip)
set_tests_properties(sharedservice-premise-test PROPERTIES TIMEOUT 30 RESOURCE_LOCK libscip)

add_executable(sharedservicemodels-publication-test src/relax/sharedservicemodels_publication.cpp)
target_include_directories(sharedservicemodels-publication-test PRIVATE ${PROJECT_SOURCE_DIR}/src)
target_link_libraries(sharedservicemodels-publication-test PRIVATE libscip)
foreach(case best-within-epsilon native-witness native-objective first-comparison stored-witness-representation stored-native-witness stored-objective post-incumbent final-witness-comparison final-cutoff-comparison corrupt-row corrupt-bound corrupt-objective original-objective original-incumbent native-retransport)
  add_test(NAME sharedservicemodels-${case} COMMAND sharedservicemodels-publication-test ${case} ${PROJECT_SOURCE_DIR}/tests/src/relax/sharedservicemodels_publication.cip)
  set_tests_properties(sharedservicemodels-${case} PROPERTIES TIMEOUT 30 RESOURCE_LOCK libscip)
endforeach()
set_tests_properties(sharedservicemodels-best-within-epsilon PROPERTIES PASS_REGULAR_EXPRESSION "refusal=witness-not-best")
set_tests_properties(sharedservicemodels-native-witness PROPERTIES PASS_REGULAR_EXPRESSION "refusal=native-witness")
set_tests_properties(sharedservicemodels-native-objective sharedservicemodels-first-comparison sharedservicemodels-stored-objective PROPERTIES PASS_REGULAR_EXPRESSION "refusal=precision|refusal=does-not-close")
set_tests_properties(sharedservicemodels-stored-witness-representation PROPERTIES PASS_REGULAR_EXPRESSION "refusal=stored-witness-representation")
set_tests_properties(sharedservicemodels-stored-native-witness PROPERTIES PASS_REGULAR_EXPRESSION "refusal=stored-native-witness")
set_tests_properties(sharedservicemodels-post-incumbent PROPERTIES PASS_REGULAR_EXPRESSION "refusal=incumbent-guard")
set_tests_properties(sharedservicemodels-final-witness-comparison sharedservicemodels-final-cutoff-comparison PROPERTIES PASS_REGULAR_EXPRESSION "refusal=does-not-close")
add_test(NAME sharedservicemodels-rounded-objective COMMAND sharedservicemodels-publication-test rounded-objective ${PROJECT_SOURCE_DIR}/tests/src/relax/sharedservicemodels_rounded.cip)
set_tests_properties(sharedservicemodels-rounded-objective PROPERTIES TIMEOUT 30 RESOURCE_LOCK libscip PASS_REGULAR_EXPRESSION "refusal=precision")
# The fractional certificate regression does not require Criterion.
add_executable(unittest-presol-fractional src/presol/fractional_test.cpp)
target_include_directories(unittest-presol-fractional PRIVATE ${PROJECT_BINARY_DIR} ${PROJECT_SOURCE_DIR}/src)
target_compile_definitions(unittest-presol-fractional PRIVATE FRACTIONAL_TEST_DATA="${CMAKE_CURRENT_SOURCE_DIR}/src/presol")
target_link_libraries(unittest-presol-fractional libscip m)
add_dependencies(unittests unittest-presol-fractional)
add_test(NAME unittest-presol-fractional COMMAND unittest-presol-fractional)
# Small exact proof/row tests also run on installations without Criterion.
add_executable(unittest-termwise EXCLUDE_FROM_ALL termwise.c)
target_link_libraries(unittest-termwise libscip m)
target_include_directories(unittest-termwise PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR} ${PROJECT_SOURCE_DIR}/tests/include)
add_test(NAME termwise COMMAND unittest-termwise)
add_executable(unittest-termwise-box EXCLUDE_FROM_ALL termwise_box.cpp)
target_link_libraries(unittest-termwise-box libscip)
target_include_directories(unittest-termwise-box PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR})
add_test(NAME termwise-box COMMAND unittest-termwise-box)
add_executable(unittest-solution-adoption EXCLUDE_FROM_ALL solution_adoption_test.c)
target_link_libraries(unittest-solution-adoption libscip)
target_include_directories(unittest-solution-adoption PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR})
add_test(NAME solution-adoption COMMAND unittest-solution-adoption)
# Header-only exact categorical kernel tests do not depend on Criterion.
add_executable(unittest-presol-pottselimination src/presol/pottselimination.cpp)
target_include_directories(unittest-presol-pottselimination PRIVATE ${PROJECT_SOURCE_DIR}/src)
add_test(NAME presol-pottselimination COMMAND unittest-presol-pottselimination)
find_package(Python3 COMPONENTS Interpreter QUIET)
if(Python3_Interpreter_FOUND)
    add_test(NAME presol-potts-native
        COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/regression/potts_elimination.py $<TARGET_FILE:scip>)
endif()

# These source-preservation and tolerance-lift checks use only the public API.
# Keep them runnable in benchmark builds without the optional Criterion package.
add_executable(finitelog_test EXCLUDE_FROM_ALL finitelog_test.cpp)
target_include_directories(finitelog_test PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR})
target_link_libraries(finitelog_test libscip)

# Header-only exact certificate tests do not require Criterion.
add_executable(unittest-presol-pedigreelift src/presol/pedigreelift_test.cpp)
target_include_directories(unittest-presol-pedigreelift PRIVATE ${PROJECT_SOURCE_DIR}/src)
add_test(NAME unittest-presol-pedigreelift COMMAND unittest-presol-pedigreelift)
add_executable(unittest-pedigreelift-adoption EXCLUDE_FROM_ALL pedigreelift/check_adoption.cpp)
target_link_libraries(unittest-pedigreelift-adoption libscip)
target_include_directories(unittest-pedigreelift-adoption PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR})
add_dependencies(unittests unittest-pedigreelift-adoption)
add_test(NAME pedigreelift-adoption COMMAND unittest-pedigreelift-adoption)
# The layout certificate tests do not require Criterion.
add_executable(rectanglelayouts_test src/presol/rectanglelayouts.cpp)
target_include_directories(rectanglelayouts_test PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR})
target_link_libraries(rectanglelayouts_test PRIVATE libscip)
add_dependencies(unittests rectanglelayouts_test)
add_test(NAME rectanglelayouts_certificate COMMAND rectanglelayouts_test)
set_tests_properties(rectanglelayouts_certificate PROPERTIES ENVIRONMENT "${SINGLE_THREAD_ENV}")

# Two C++ definitions of one SCIP_* plugin data struct break the one-definition rule; the
# linker then keeps one constructor for all of them. The check scans the C++ plugin sources
# and headers that git lists; outside a git checkout it is skipped.
add_test(NAME cxx-type-names COMMAND sh ${CMAKE_CURRENT_SOURCE_DIR}/check_cxx_type_names.sh ${PROJECT_SOURCE_DIR})
set_tests_properties(cxx-type-names PROPERTIES SKIP_RETURN_CODE 77)
# The solver must start and exit. On a build with assertions this catches plugin
# registration errors and wrong constructors that run at startup.
add_test(NAME start-quit COMMAND $<TARGET_FILE:scip> -c quit)

add_executable(booleanlevels_core EXCLUDE_FROM_ALL booleanlevels/core.cpp)
target_include_directories(booleanlevels_core PRIVATE ${PROJECT_SOURCE_DIR}/src)
add_test(NAME booleanlevels-core COMMAND booleanlevels_core)

foreach(leveltest publication gate source witness witness_window permission)
  add_executable(booleanlevels_${leveltest} EXCLUDE_FROM_ALL booleanlevels/${leveltest}.cpp)
  target_include_directories(booleanlevels_${leveltest} PRIVATE ${PROJECT_SOURCE_DIR}/src)
  target_link_libraries(booleanlevels_${leveltest} libscip)
endforeach()
add_test(NAME booleanlevels-publication COMMAND booleanlevels_publication)
add_test(NAME booleanlevels-source COMMAND booleanlevels_source)
add_test(NAME booleanlevels-witness COMMAND booleanlevels_witness)
add_test(NAME booleanlevels-witness-window COMMAND booleanlevels_witness_window)

add_test(NAME booleanlevels-permission COMMAND booleanlevels_permission)
set_tests_properties(sharedservicemodels-original-objective sharedservicemodels-native-retransport PROPERTIES PASS_REGULAR_EXPRESSION "refusal=publication-contract")

set_tests_properties(sharedservicemodels-original-incumbent PROPERTIES PASS_REGULAR_EXPRESSION "refusal=incumbent-guard")

# Standalone tests for the default-off exact root certificate. No Criterion
# dependency: the benchmark build deliberately disables SCIP's GMP backend.
include(CheckIncludeFileCXX)
check_include_file_cxx("boost/multiprecision/cpp_int.hpp" CHORDALSHOR_HAS_BOOST)
if(CHORDALSHOR_HAS_BOOST)
    add_executable(chordalshor_exact EXCLUDE_FROM_ALL chordalshor.cpp)
    target_include_directories(chordalshor_exact PRIVATE ${PROJECT_SOURCE_DIR}/src)
    add_executable(chordalshor_native EXCLUDE_FROM_ALL chordalshor_native.cpp)
    target_include_directories(chordalshor_native PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR})
    target_link_libraries(chordalshor_native PRIVATE libscip)
    add_test(NAME chordalshor_exact COMMAND chordalshor_exact)
    add_test(NAME chordalshor_native COMMAND chordalshor_native)
endif()

# The allocation exact search and its SCIP plugin; does not require Criterion.
add_executable(allocationexact_test EXCLUDE_FROM_ALL src/event/allocationexact.cpp)
target_include_directories(allocationexact_test PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR} ${Boost_INCLUDE_DIRS})
target_link_libraries(allocationexact_test PRIVATE libscip)
add_dependencies(unittests allocationexact_test)
add_test(NAME allocationexact COMMAND allocationexact_test)

# The exact overload of the shared optimum guard; does not require Criterion.
add_executable(unittest-optimum-publication-guard EXCLUDE_FROM_ALL src/presol/optimum_publication_guard.cpp)
target_include_directories(unittest-optimum-publication-guard PRIVATE ${PROJECT_SOURCE_DIR}/src ${PROJECT_BINARY_DIR}
    ${Boost_INCLUDE_DIRS})
target_link_libraries(unittest-optimum-publication-guard PRIVATE libscip)
add_dependencies(unittests unittest-optimum-publication-guard)
add_test(NAME optimum-publication-guard COMMAND unittest-optimum-publication-guard)
