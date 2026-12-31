#!/bin/bash
HERE=$(cd "$(dirname "$0")" && pwd)
prog=$(readlink -f "$1")
cd "$HERE" && swipl rqsl_lang.pl "$prog"
