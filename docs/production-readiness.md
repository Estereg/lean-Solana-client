# Production readiness — validation branch

This branch integrates the contributor's tested changes. It is **not a
production-ready validator release**. Do not use this validation branch to
vote with real stake, handle live validator keys or produce mainnet blocks.

## Evidence and limits

| Area | Current evidence | Required before production |
| --- | --- | --- |
| Compiler and native runtime | Native suites; bootstrap comparison; Lean reference tests | Independent compiler/runtime review; long-running differential tests on supported CPUs |
| Execution and replay | Offline fixtures and Agave oracle cases; checkpoint recovery tests | Sustained catch-up and steady-state replay, feature activation compatibility, complete fork/restart agreement across epoch transitions |
| Storage | Recovery and durable checkpoint tests | Bounded long-term disk growth, compaction, crash recovery on realistic data volumes |
| JIT | Native differential cases and executable mapping budget | Correct reclamation, bounded overall memory and sustained replay benchmarks |
| Consensus and voting | Existing certificate/vote tests | Protocol-wide independent validation of safety, liveness, restart and fork behavior; isolated testnet trials |
| Leader/block production | Not established by this contribution set | Complete implementation and independent end-to-end protocol validation |
| Networking | Existing offline and unit fixtures | Sustained testnet interoperability, load and failure tests |
| Releases and operation | Reproducible checks and gated packaging | Reviewed operational procedures, incident response and independent security review |
| Performance | Base58 and leader-table microbenchmarks | Controlled end-to-end comparison against pinned Agave and Firedancer versions on equivalent hardware |

An individual successful CI job, a passing proof obligation or a faster
microbenchmark does not establish consensus safety, complete protocol
compatibility or readiness for mainnet. Record the exact revision, fixture,
hardware, commands, outputs and limitations of every validation run.

## Local reproducible checks

From the repository root on Linux x86-64:

    make
    make test
    make verify-seed
    make lean-check
    make oracle
    python3 tests/runner_timeout.py
    python3 benchmarks/run.py --runs 7

Lean and Agave reference commands need their corresponding toolchains.
The benchmarks are offline and are not network or validator throughput tests.
The combined PR should be reviewed and validated before any merge. No
mainnet deployment is part of these checks.
