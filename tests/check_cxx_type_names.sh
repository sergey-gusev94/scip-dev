#!/bin/sh
# Scans the C++ plugin sources and headers under src/scip and src/objscip, as listed by git, and fails when
# a SCIP_* struct or class is defined in more than one of them. Two different C++ definitions under one name
# break the one-definition rule: the linker keeps one constructor and destructor for all of them.
# The scan matches definitions that start a line ("struct SCIP_Foo {", "class SCIP_Foo final :", ...).
# The LP interfaces under src/lpi are left out: only one of them is linked.
# Exit codes: 0 no duplicate, 1 duplicates, 2 the file list could not be made, 77 not a git checkout (skip).
# usage: check_cxx_type_names.sh <repository root>
cd "$1" || exit 2
if ! git rev-parse --git-dir > /dev/null 2>&1; then
   echo "not a git checkout; the scan needs git's file list, skipped"
   exit 77
fi
files=$(git ls-files 'src/scip/*.cpp' 'src/scip/*.hpp' 'src/objscip/*.cpp') || { echo "git ls-files failed"; exit 2; }
if [ -z "$files" ]; then
   echo "git lists no C++ plugin source"
   exit 2
fi
pattern='^[[:space:]]*(struct|class)[[:space:]]+SCIP_[A-Za-z0-9_]+[[:space:]]*(final[[:space:]]*)?($|\{|:)'
dups=$(echo "$files" | xargs grep -hoE "$pattern" | awk '{print $2}' | tr -d '{:' | sort | uniq -d)
if [ -n "$dups" ]; then
   echo "SCIP_* types defined in more than one C++ file:"
   for d in $dups; do
      echo "  $d:"
      echo "$files" | xargs grep -lE "^[[:space:]]*(struct|class)[[:space:]]+$d[[:space:]]*(final[[:space:]]*)?(\$|\{|:)" | sed 's/^/    /'
   done
   exit 1
fi
echo "no SCIP_* type is defined in more than one of $(echo "$files" | wc -l) C++ plugin files"
