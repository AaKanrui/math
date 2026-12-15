#!/usr/bin/env python3
"""Replay the rank-two threshold's exact certificates in an isolated temporary tree.
Requires Python 3.9+, 64-bit Linux, g++ with C++17, GMP and GMP C++ headers.
No solver, network access or non-standard Python packages are needed.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from subprocess import run
import sys

FILES = (
    ('SmallOrders', ('verify_four.py', 'compare_permanent.py')),
    ('RankTwoBapatSunder', ('verify_five.py',)),
    ('SharpTraceSix', ('verify_trace_six.py', 'compare_permanent.py')),
    ('RankTwoSix', ('verify_six.py',)),
    ('TwoPolygons', ('verify_eight.py',)),
    ('RankTwoSeven', ('verify_trace_seven.py', 'compare_permanent.py', 'verify_seven.py')),
)


def main():
    root=Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="rank-two-check-") as temp:
        work=Path(temp)
        seen=set()
        for line in (root/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
            digest,name=line.split("  ",1)
            path=Path(name)
            if path.is_absolute() or ".." in path.parts or path in seen:
                raise ValueError("Unexpected path: "+name)
            seen.add(path)
            payload=(root/path).read_bytes()
            if sha256(payload).hexdigest()!=digest:
                raise ValueError("Checksum mismatch: "+name)
            (work/path).parent.mkdir(parents=True,exist_ok=True)
            (work/path).write_bytes(payload)
        print("Checksums OK:",len(seen),"files",flush=True)
        for directory,scripts in FILES:
            folder=work/directory
            if directory=="RankTwoSeven":
                run(["g++","-O3","-std=c++17","verify_kernel.cpp","-lgmpxx","-lgmp",
                     "-o","verify_kernel"],cwd=folder,check=True)
            for script in scripts:
                print(directory+"/"+script,flush=True)
                run([sys.executable,"-I",script],cwd=folder,check=True)
    print("PASS: all finite threshold certificate checks and regression tests.")


if __name__=="__main__":
    main()
