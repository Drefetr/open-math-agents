#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p obj
sed -e '/^\/\/ Test all replacements/,$d' -e 's/21-n-sizeOf/9-sizeOf/g;s/17-n-sizeOf/4-sizeOf/g' exchange.cpp >obj/orientation.hpp
g++ -std=c++17 -O3 -march=native -Iobj finish9.cpp -o obj/finish
python3 -B inputs.py obj
