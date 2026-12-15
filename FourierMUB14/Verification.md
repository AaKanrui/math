# Reproduce the checks

Run from this directory with a C++17 compiler supporting 128-bit integers (such as g++) and Python 3.10 or later. No third-party Python packages are required. Keep assertions enabled: do not pass `-O` to Python or define `NDEBUG` in C++.

```sh
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 cyclic.cpp -o /tmp/cyclic14-count
/tmp/cyclic14-count
python3 -B exact14.py
python3 -B profiles14.py
python3 -B bases14.py
```

To check the complex root count using the independent, nonmodular implementation:

```sh
g++ -O3 -std=c++17 cyclic_exact.cpp -o /tmp/cyclic14-count-exact
/tmp/cyclic14-count-exact
```

Expected results: 8,464,344 distinct complex roots; 78,288 rays unbiased to both fixed bases; 1,260 rays with an unbiased partner among those; and 43,100 third bases. The last count splits into 21,316 product-ray bases and 21,784 nonproduct-ray bases in the $2\times7$ coordinate decomposition. The [theorem](fourier14.md) and [counting proof](bases14.md) explain how the exact checks and the explicit constructions fit together. A successful replay checks the finite certificates, not every deduction in the prose.
