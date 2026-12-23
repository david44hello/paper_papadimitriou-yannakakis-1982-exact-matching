# Deterministic Exact Matching in Subexponential Time

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/RIDWD.MANIW  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25573903  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.24587196  
**Hexagon:** https://hexagonmath.org/2611.01193  
**Palomar formalization entry:** https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000009&version=1  

## Abstract

Writing exp_2(t) := 2^t, on general n-vertex graphs (n ≥ 2) we give a deterministic algorithm running in time exp_2(exp_2(K'(log_2 n)^{3/4})) = 2^{n^{o(1)}} (for a constant K' > 0) for the Exact Matching problem posed by Papadimitriou and Yannakakis (1982)—given a graph with red and blue edges and an integer k, decide whether it contains a perfect matching with exactly k red edges, and output one if it exists—and likewise (with K' depending on C) for finding a perfect matching of prescribed integer weight when edge weights lie in [-n^C, n^C] or prescribed label sum in any finite abelian group of order at most n^C (C > 0). Mulmuley, Vazirani, and Vazirani placed Exact Matching in randomized parallel and polynomial time (RNC ⊆ RP) in 1987, yet on general n-vertex graphs no deterministic subexponential (2^{o(n)}) algorithm was known before the November 2026 permanent lower bounds. For low-degree integer polynomial identity testing (PIT) on arithmetic circuits over Z of encoding length at most s ≥ 2 computing polynomials of total degree and coefficient bit-length at most s, the same method runs in deterministic time exp_2(exp_2(K(log_2 s)^{3/4})) = 2^{s^{o(1)}} (for a constant K > 0). These bounds are based on the November 2026 permanent lower bound of Anthropic, or independently that of OpenAI; the stronger OpenAI bound further sharpens the Exact Matching time to exp_2(exp_2(O((log_2 n)^{1/2} log_2 log_2(n+2)))). Whereas Kabanets and Impagliazzo (2004) with division-free Pfaffians already convert any superpolynomial permanent lower bound into deterministic time 2^{n^ε} for each fixed ε > 0, our explicit quantitative hardness–randomness tradeoff and unified division-free Pfaffian circuit over integral group rings sharpen this uniformly into 2^{n^{o(1)}} and extend it to arbitrary polynomial-order finite abelian groups.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v2.20/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000009` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000009&version=1 registers 5 selected statements, test correctness and evaluation count of Theorem 1 and decision and witness recovery of Theorem 2 parts a–c, on tag https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v2.01/lean ). 34 of 35 checked statements are proved unconditionally (32 self-contained statements covering the design of Lemma 2.1, root-finding circuit existence and Lemma 2.2, test correctness and evaluation counts of Theorem 1 under the stated permanent lower bound, the group-ring Pfaffian identity and division-free circuit of Proposition 3.1, the decision, witness-recovery, and evaluation-count reductions of Theorem 2 parts a–c under that bound, Remark 2, and supporting steps, together with 2 declarations of Corollary 1 proved via a locally checked Lean 4 port of Anthropic's permanent lower bound (November 2026)), and 1 (the parameter tradeoff, test correctness, and evaluation-point bound of Remark 1) is proved from OpenAI's permanent lower bound (November 2026), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem A, the deterministic running-time and polynomial-time constructibility clauses of Theorems 1 and 2, Corollary 1, Remark 1, Lemma 2.1, and Proposition 3.1, the standalone OpenAI-to-H paragraph after Corollary 1, and the randomized and parallel complexity remarks of Table 1 are not formalized as stated.

## What is in this repository

- `paper/` — frozen PDF of the paper (`Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3.pdf`, v3).
- `tex/` — public LaTeX source (`Goel_Deterministic_Exact_Matching_in_Subexponential_Time_v3.tex`, v3).
- [lean/](lean/) — verified Lean 4 formalization companion (pinned at tag [`v2.20`](https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v2.20/lean)).
- [comparator/](comparator/) — independent `lake comparator` challenge harness.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:02:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
