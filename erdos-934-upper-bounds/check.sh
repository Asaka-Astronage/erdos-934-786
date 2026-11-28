#!/bin/sh
set -eu
cd "$(dirname "$0")"
for source in UpperGeneral.lean UpperOddTwoD.lean H45_upper.lean H47_upper.lean H44_207.lean H49_upper.lean; do
    printf 'Checking %s\n' "$source"
    lake env lean -DwarningAsError=true "$source"
done
