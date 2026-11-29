# Offline microbenchmarks

Run from any directory using Python 3 and the checked-in Linux x86-64 compiler:

    python3 benchmarks/run.py --runs 7
    python3 benchmarks/run.py --baseline /path/to/previous-checkout --runs 7

The same workload source is compiled separately against each checkout's libraries
and bootstrap compiler. Each executable gets a warm-up, every result is checked
against a fixed expected output, and baseline/candidate timings alternate order.
The JSON report records raw timings, medians, throughput, compiler and executable
hashes, workload hash, CPU and revision (when available). Compilation is not timed.

- `base58`: 120,000 decodes of four fixed 32-byte public keys.
- `schedule`: 20 leader tables with 8,192 synthetic voters and 10,000 slots.

Run on an idle machine with comparable CPU settings. These workloads include
process startup and input construction; they are not network or replay throughput
benchmarks. They do not compare against Agave or Firedancer. Use the same machine,
fixture and verified output for any external comparison. Do not infer validator-wide
speedups from these measurements. No network, identity, stake or funds are used.

The microbenchmarks workflow compares the proposed merge revision with the exact
pull request base revision when relevant files change, and uploads the JSON
report. Output mismatches and execution errors fail CI; timing changes are
reported, not treated as pass/fail thresholds on shared runners.
