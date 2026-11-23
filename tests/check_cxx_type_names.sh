#!/bin/sh
# Fails when a SCIP_* struct or class is defined in more than one C++ source or header
# of the library. Two different C++ definitions under one name break the one-definition
# rule: the linker keeps one constructor and destructor for all of them.
# The LP interfaces under src/lpi are left out: only one of them is linked.
# usage: check_cxx_type_names.sh <repository root>
cd "$1" || exit 2
dups=$(git ls-files 'src/scip/*.cpp' 'src/scip/*.hpp' 'src/objscip/*.cpp' | xargs grep -hoE '^[[:space:]]*(struct|class)[[:space:]]+SCIP_[A-Za-z0-9_]+[[:space:]]*($|\{|:)' \
   | awk '{print $2}' | tr -d '{:' | sort | uniq -d)
if [ -n "$dups" ]; then
   echo "SCIP_* types defined in more than one C++ file:"
   for d in $dups; do echo "  $d:"; git ls-files 'src/scip/*.cpp' 'src/scip/*.hpp' 'src/objscip/*.cpp' | xargs grep -lE "^[[:space:]]*(struct|class)[[:space:]]+$d[[:space:]]*(\$|\{|:)" | sed 's/^/    /'; done
   exit 1
fi
echo "no SCIP_* type is defined in more than one C++ file"
