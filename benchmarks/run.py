#!/usr/bin/env python3
"""Run deterministic offline client microbenchmarks against one or two revisions."""
import argparse
import hashlib
import json
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = {
    "base58": (120000, "3840000\n"),
    "schedule": (20, "5343520 1d5de117591fd16f1ff0db8867305afa8f21a62314373ad08e89ebe5d7abac62\n"),
}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def revision(root):
    result = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root,
                            capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else None


def cpu_name():
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor()


def compile_case(root, case, output, timeout):
    compiler = root / "bootstrap/leanc"
    subprocess.run([str(compiler), "-I", "rt", "-I", "lib", "-o", str(output),
                    str(HERE / f"{case}.lean")], cwd=root, check=True, timeout=timeout)


def measure(binary, expected, timeout):
    start = time.perf_counter_ns()
    result = subprocess.run([str(binary)], capture_output=True, check=True, timeout=timeout)
    elapsed = time.perf_counter_ns() - start
    if result.stdout != expected.encode():
        raise RuntimeError(f"{binary.name}: incorrect benchmark output: {result.stdout!r}")
    return elapsed / 1e6


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--case", choices=CASES, action="append")
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--timeout", type=float, default=120)
    args = parser.parse_args()
    if args.runs < 3 or args.timeout <= 0:
        parser.error("at least three runs and a positive timeout are required")
    roots = {"candidate": args.repo.resolve()}
    if args.baseline:
        roots["baseline"] = args.baseline.resolve()
    report = {"platform": platform.platform(), "cpu": cpu_name(), "runs": args.runs,
              "revisions": {label: {"commit": revision(root),
                                    "compiler_sha256": sha256(root / "bootstrap/leanc")}
                            for label, root in roots.items()}, "cases": {}}
    with tempfile.TemporaryDirectory(prefix="leansol-bench-") as tmp:
        for case in args.case or CASES:
            operations, expected = CASES[case]
            binaries = {label: Path(tmp) / f"{case}-{label}" for label in roots}
            samples = {label: [] for label in roots}
            for label, root in roots.items():
                compile_case(root, case, binaries[label], args.timeout)
                measure(binaries[label], expected, args.timeout)  # warm-up and correctness gate
            for i in range(args.runs):
                order = list(roots)
                if i % 2:
                    order.reverse()
                for label in order:
                    samples[label].append(measure(binaries[label], expected, args.timeout))
            result = {"operations": operations, "expected": expected.strip(),
                      "workload_sha256": sha256(HERE / f"{case}.lean"), "results": {}}
            for label, times in samples.items():
                median = statistics.median(times)
                result["results"][label] = {"samples_ms": times, "median_ms": median,
                                            "operations_per_second": operations * 1000 / median,
                                            "binary_bytes": binaries[label].stat().st_size,
                                            "binary_sha256": sha256(binaries[label])}
            if "baseline" in roots:
                result["speedup"] = (result["results"]["baseline"]["median_ms"] /
                                     result["results"]["candidate"]["median_ms"])
            report["cases"][case] = result
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
