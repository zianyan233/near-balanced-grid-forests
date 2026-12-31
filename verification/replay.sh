#!/bin/sh
set -eu
cd "$(dirname "$0")"
for name in enumerate_forests.py strip_checks.py frontier.py; do
    echo "Checking $name"
    rc=0
    python3 -B -u "$name" || rc=$?
    echo "$name: exit $rc"
    [ "$rc" -eq 0 ] || exit "$rc"
done
