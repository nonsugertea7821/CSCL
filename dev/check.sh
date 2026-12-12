#!/bin/bash
set -eu
cd "$(git rev-parse --show-toplevel)"
unset CSCL_CONFIG
python3 cscl/bootstrap/type_checker/type_checker.py
python3 cscl/bootstrap/runtime/test_worlds.py
python3 cscl/bootstrap/type_checker/test_strata.py
python3 cscl/bootstrap/limits/test_limits.py
CSCL_CONFIG=cscl.sig_class.yaml python3 cscl/bootstrap/type_checker/type_checker.py
