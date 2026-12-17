<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="chopcert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `E-Graphs, Data, Prob & Tools` · Related: [`sqlcert-frontier`](https://github.com/inSeas0n/sqlcert-frontier) · [`datalog-guard-frontier`](https://github.com/inSeas0n/datalog-guard-frontier) · [`weakmemcert-frontier`](https://github.com/inSeas0n/weakmemcert-frontier) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/chopcert-frontier) · [Preprint PDF](https://jordanendres.com/papers/chopcert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# ChopCert v1.0.0

**Proof-Carrying Trigger-Aware Transaction Chopping, Selfish-Model Query Containment & Induction-Reduction Concurrency Certifier**

[![CI](https://github.com/inSeas0n/chopcert-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/chopcert-frontier/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25315670.svg)](https://doi.org/10.5281/zenodo.25315670)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0_Pure--Init-blue)](lean/lean-toolchain)
[![Z3](https://img.shields.io/badge/Z3-5%2F5_Verified-brightgreen)](proofs/symbolic/verify_chopcert_z3.py)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC0--1.0-lightgrey)](LICENSE)

`ChopCert` is a strictly `0 B`-GPU formal verification and synthesis toolkit unifying three database and concurrency formalisms inside a single constructive Pure-`Init` Lean `4.37.0` proof tower, a zero-dependency C++20/AVX-512F bitmatrix kernel, a Z3 symbolic verifier, and a live in-memory SQLite 3 operational schedule oracle:

1. **Trigger-Aware Transaction Chopping (`CH1`–`CH3`, grounded in Zacouris et al., `arXiv:2612.02127`):** Expands explicit read/write sets across transitive database triggers (`C_exp ∪ C_trig`), verifies trigger-expanded SC-graph acyclicity (`CH1`), enforces Rollback-First-Piece atomicity confining `RAISE(ABORT)` and FK/UNIQUE aborts to piece `0` (`CH2`), proves trigger-cascade DAG termination via strict `Nat` topological ranks (`CH3`), and synthesizes minimal-coalesced safe chop plans.
2. **Selfish-Model Query & Trigger-Guard Containment (`CH4`, grounded in Chen, `arXiv:2612.02237`):** Certifies conjunctive-query and trigger `WHEN`-guard containment `Q1 <=_Sigma Q2` via canonical finite chase homomorphisms or extracts minimal finite selfish countermodels when constraints are dropped.
3. **Induction-Reduction Unbounded-Thread Linearizability (`CH5`, grounded in Nicola et al., `arXiv:2612.00280`):** Verifies contextual Lipton `R*; N?; L*` mover phase order and disjoint-footprint commutation lifting piece reductions to linearizability for unbounded thread count `K >= 1`.

---

## Verified Evidence Summary (`v1.0.0`, `0 B` GPU)

| Verification Gate | Result | Details |
| :--- | :---: | :--- |
| **Pure-`Init` Lean `4.37.0` Tower** | **79 / 79** | 5 modules (`lean/ChopCert/`): `25` zero-axiom + `54` `propext`/`Quot.sound` only; `0` Mathlib, `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `bv_decide`, `0` `grind` (`VerifyAxioms.lean`). |
| **Lean Kernel Negative Controls** | **10 / 10** | `lean/neg/neg_01..neg_10.lean` fail genuine Lean kernel elaboration (`rc = 1`, `Tactic 'decide' proved that the proposition ... is false`). |
| **Z3 Symbolic Proof Suite** | **5 / 5** | `proofs/symbolic/verify_chopcert_z3.py` (`Z3 5.5.0`): `SAT` anti-vacuity + `UNSAT` negation for `CH1`–`CH5` plus concrete `BUG1`–`BUG5`, `ATK-02`, and `ATK-10` witnesses. |
| **Cohort A: 4-Way Golden Parity** | **19 / 19** | `100%` bit-exact parity (`Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Z3 <-> Live SQLite 3 Oracle`), canonical SHA-256 `384918f5...c27607f` verified. |
| **Cohort A: Structured Workloads** | **24 / 24** | 10 OLTP/Finechop + 8 Selfish-Model + 6 Induction-Reduction benchmarks (`100%` pass). |
| **Cohort B: Read-Only SQLite Audit** | **25 / 25 DBs** | Strictly read-only (`?mode=ro&immutable=1`, `0` writes verified): 16 live Hippo SQLite DBs (26 live triggers incl. `chunks_ai/ad/au` & `evidence_records_no_update/delete`) + 9 Connectome WAL DBs (`0` triggers), all certified. |
| **Cohort B: AVX-512F Bitmatrix** | **Up to 111.04x** | Quiescent AMD Ryzen 7 9800X3D AVX-512F vs. Pure-Python (`0` parity mismatches): `9.62x` (`N=64`: `0.0523 ms` vs. `0.5033 ms`), `21.45x` (`N=256`: `0.1762 ms` vs. `3.7801 ms`), `38.02x` (`N=512`: `0.3725 ms` vs. `14.1610 ms`), `76.76x` (`N=1024`: `0.8181 ms` vs. `62.7936 ms`), `111.04x` (`N=2048`: `1.9424 ms` vs. `215.6929 ms`). |
| **Cohort C: Red-Team Gates** | **12 / 12** | `ATK-01..ATK-12` (hidden trigger cycles, late `RAISE(ABORT)`, mutual/self trigger loops, dropped inclusion deps, non-mover promotion, split check-then-act, BEFORE/AFTER inversion, SHA-256 bit tamper) blocked fail-closed. |
| **Python Hygiene & Test Suite** | **16 / 16** | `pytest -v` (`16 passed` in `6.85s`), `ruff check` (`0` diagnostics), `ty check` (`0` diagnostics). |

---

## Quick Start

```powershell
# 1. Install Python dependencies (CPython 3.12+ via uv)
uv sync --extra dev

# 2. Build Pure-Init Lean 4.37.0 tower & verify axioms sequentially
Push-Location lean
lake build ChopCert
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location

# 3. Compile zero-dep C++20/AVX-512F native DLL (Windows VS 2022 BuildTools)
pwsh -NoLogo -NoProfile -NonInteractive -File csrc\build_avx512.ps1

# 4. Run Z3 proofs, 3-cohort benchmarks, and full test suite
uv run --no-sync python proofs/symbolic/verify_chopcert_z3.py
uv run --no-sync python bench/run_all_cohorts.py
uv run --no-sync pytest -v
```

### Drop-In Python API & CLI

```python
from chopcert import (
    audit_sqlite_schema,
    synthesize_chop,
    check_containment,
    check_movers,
    verify_cert,
)

# Strictly read-only (?mode=ro&immutable=1) audit of any SQLite database
report = audit_sqlite_schema("path/to/app.sqlite")
assert report["certified"]
assert verify_cert(report["certificate"]).valid
```

```powershell
uv run --no-sync chopcert audit-sqlite path/to/app.sqlite --emit-lean cert.lean
uv run --no-sync chopcert verify --golden artifacts/golden_vectors.json
```

---

## Repository Layout

- `lean/` — 5-module Pure-`Init` Lean `4.37.0` proof tower (`ChopTxIR`, `TriggerExpandedSCGraph`, `RollbackAndTriggerDAG`, `SelfishModelContainment`, `InductionReductionMovers`), `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, and `neg/neg_01..neg_10.lean`.
- `csrc/` — Zero-dependency C++20/AVX-512F bitmatrix SC-cycle, trigger-DAG rank, rollback/mover mask, and FIPS 180-4 SHA-256 kernel (`chopcert_avx512.{h,cpp}` + `build_avx512.ps1`).
- `proofs/symbolic/` — Z3 symbolic proof suite (`verify_chopcert_z3.py`).
- `src/chopcert/` — `ir.py`, `sqlite_parser.py`, `finechop.py`, `selfish_containment.py`, `mover_checker.py`, `sqlite_oracle.py`, `lean_emitter.py`, `native_bridge.py`, `verify.py`, `shim.py`, and `cli.py`.
- `bench/` — 3-cohort `0 B`-GPU benchmark & red-team runner (`run_all_cohorts.py`).
- `artifacts/` — Lean-emitted `golden_vectors.json` + `.sha256` and `phase1_report.json`.
- `tests/` — End-to-end verification tests covering Lean, Z3, C++20/AVX-512F, SQLite oracle, CLI, and all 3 cohorts.

---

## Author, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (Independent Researcher; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); `jdendres93@gmail.com`)
- **AI Assistance:** Developed with AI engineering assistance from **Gemini 4 Neon xHigh**; all formal proofs, native C++20/AVX-512F kernels, Z3 encodings, and operational oracle checks are independently machine-verified by the Lean `4.37.0` kernel, Z3 `5.5.0`, MSVC C++20/AVX-512F, and live SQLite 3.
- **Licenses:** Source code is licensed under the [MIT License](LICENSE); formal proofs, golden vectors, and benchmark artifacts under `lean/`, `proofs/`, and `artifacts/` are dedicated to the public domain under [CC0-1.0](LICENSE-DATA-CC0). See [CITATION.cff](CITATION.cff) for citation metadata.

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
