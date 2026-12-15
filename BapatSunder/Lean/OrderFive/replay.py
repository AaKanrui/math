"""Rebuild all local Lean modules from source, in dependency order.

Run from this folder with: lake env python3 replay.py
Requires only the standard library of Python 3.8 or later.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


def sources():
    entries = []
    seen = set()
    for line in Path("sources.sha256").read_text(encoding="utf-8").splitlines():
        sha, name = line.split("  ", 1)
        if not re.fullmatch(r"(?:Bapat/([a-zA-Z0-9_]+/)*[a-zA-Z0-9_]+|Proof)\.lean", name):
            raise ValueError(f"unexpected source: {name!r}")
        path = Path(name)
        raw = path.read_bytes()
        # Git may use Windows line endings after checkout.
        digest = hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()
        if digest != sha:
            raise ValueError(f"source checksum mismatch: {name}")
        imports = re.findall(r"^import\s+(Bapat\.[A-Za-z0-9_.]+)\s*$", raw.decode(), re.M)
        for module in imports:
            if module not in seen:
                raise ValueError(f"dependency {module} is missing before {name}")
        entries.append(path)
        seen.add(name[:-5].replace("/", "."))
    if not entries or entries[-1] != Path("Proof.lean"):
        raise ValueError("missing root proof")
    return entries


def main():
    files = sources()
    with tempfile.TemporaryDirectory(prefix="rank-two-", dir=".lake") as tmp:
        output = Path(tmp).resolve()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(output), env.get("LEAN_PATH", "")])
        start = time.monotonic()
        for i, f in enumerate(files, 1):
            print(f"[{i}/{len(files)}] {f}", flush=True)
            obj = output / f.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-j1", "-s65536", "-o", str(obj), str(f)],
                           check=True, env=env)
        print(f"Lean checked {len(files)} modules in {time.monotonic()-start:.1f} s.")


if __name__ == "__main__":
    main()
