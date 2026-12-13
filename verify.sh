#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Audit.lean
python3 verify_trees.py --lean
