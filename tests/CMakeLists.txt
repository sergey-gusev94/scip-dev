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

#
# unit tests depend on the presence of the Criterion framework
#
if( CRITERION_FOUND )

    #
    # glob recurse into the src/ subdirectory and collect all C-files
    #
    file(GLOB_RECURSE TEST_SRCS RELATIVE ${CMAKE_CURRENT_SOURCE_DIR}/src
        ${CMAKE_CURRENT_SOURCE_DIR}/src/*.c)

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

        #
        # link the executable against both criterion and the SCIP library target
        #
        # Included native owners need private SCIP symbols and an allocator in the
        # executable. A shared libscip hides those symbols and bypasses --wrap.
        if(testName MATCHES "^unittest-(lp-(rowallocation|lpallocation)|memory-(reallocation|callercapacity))$")
            if(SHARED AND NOT TARGET scip_allocation_test_core)
                get_target_property(allocation_sources libscip SOURCES)
                get_target_property(allocation_source_dir libscip SOURCE_DIR)
                set(allocation_absolute_sources)
                foreach(allocation_source IN LISTS allocation_sources)
                    get_filename_component(allocation_source "${allocation_source}" ABSOLUTE BASE_DIR "${allocation_source_dir}")
                    list(APPEND allocation_absolute_sources "${allocation_source}")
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
            endif()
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
endif()

# Include the finite-log owner to inject errors only at its native API boundary.
add_executable(unittest-presol-finitelog_resources EXCLUDE_FROM_ALL src/presol/finitelog_resources.cpp)
target_include_directories(unittest-presol-finitelog_resources PRIVATE ${PROJECT_BINARY_DIR} ${PROJECT_SOURCE_DIR}/src)
target_link_libraries(unittest-presol-finitelog_resources libscip)
add_test(NAME unittest-presol-finitelog_resources COMMAND unittest-presol-finitelog_resources)
add_dependencies(unittests unittest-presol-finitelog_resources)

# Native allocation failures after output assignment. Fault cases quarantine the
# SCIP instance until process exit; this does not qualify constructor rollback.
if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND SHARED)
    # RTLD_NEXT requires the allocator in a shared core; static linking conflicts.
    add_executable(unittest-presol-finitelog_incomplete EXCLUDE_FROM_ALL src/presol/finitelog_incomplete.cpp)
    target_include_directories(unittest-presol-finitelog_incomplete PRIVATE ${PROJECT_BINARY_DIR} ${PROJECT_SOURCE_DIR}/src)
    target_link_libraries(unittest-presol-finitelog_incomplete libscip ${CMAKE_DL_LIBS})
    set_target_properties(unittest-presol-finitelog_incomplete PROPERTIES ENABLE_EXPORTS ON)
    foreach(stage 0 1)
        add_test(NAME finitelog-completed-${stage} COMMAND unittest-presol-finitelog_incomplete 0 1 ${stage})
        foreach(occurrence 1 5)
            add_test(NAME finitelog-var-name-${stage}-${occurrence} COMMAND unittest-presol-finitelog_incomplete 1 ${occurrence} ${stage})
        endforeach()
        foreach(kind 3 4 5)
            add_test(NAME finitelog-incomplete-${kind}-${stage} COMMAND unittest-presol-finitelog_incomplete ${kind} 1 ${stage})
        endforeach()
    endforeach()
    foreach(occurrence 1 5)
        add_test(NAME finitelog-var-event-${occurrence} COMMAND unittest-presol-finitelog_incomplete 2 ${occurrence} 1)
    endforeach()
    add_test(NAME finitelog-post-insertion-event COMMAND unittest-presol-finitelog_incomplete 6 1 1)
    add_test(NAME unittest-presol-finitelog_incomplete-build
        COMMAND ${CMAKE_COMMAND} --build ${CMAKE_BINARY_DIR} --parallel 1 --target unittest-presol-finitelog_incomplete)
    set_tests_properties(unittest-presol-finitelog_incomplete-build PROPERTIES RESOURCE_LOCK libscip)
    get_property(finitelog_incomplete_tests DIRECTORY PROPERTY TESTS)
    list(FILTER finitelog_incomplete_tests INCLUDE REGEX "^finitelog-")
    set_tests_properties(${finitelog_incomplete_tests} PROPERTIES
        DEPENDS unittest-presol-finitelog_incomplete-build RESOURCE_LOCK libscip)
    add_dependencies(unittests unittest-presol-finitelog_incomplete)
endif()
