#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
for name in core cached-core cached-four minor-signals minor-independent; do
  c++ -O3 -std=c++20 "$name.cpp" -o "$name"
done
python3 minors.py
python3 minor-cache.py
python3 minor-two.py
python3 second-minors.py
python3 third-minors.py
sha256sum --check minor-digests.txt
python3 minor-audit.py
