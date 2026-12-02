# Deterministic Exact Matching in Subexponential Time

Author: Dave Goel

## Paper (v2.20)

- Hexagon: https://hexagonmath.org/2611.01193
- Zenodo (all versions): https://doi.org/10.5281/zenodo.24587196
- Palomar formalization entry: https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000009&version=1

## Summary

On general $n$-vertex graphs ($n \ge 2$), this paper gives a deterministic subexponential algorithm running in time $2^{2^{K'(\log_2 n)^{3/4}}} = 2^{n^{o(1)}}$ for Exact Matching (including witness recovery), as well as for finding a perfect matching of prescribed integer weight when edge weights lie in $[-n^C, n^C]$ or prescribed label sum in any finite abelian group of order at most $n^C$, and the corresponding $2^{s^{o(1)}}$ deterministic algorithm for low-degree integer polynomial identity testing (PIT). These bounds are based on the November 2026 permanent lower bound of Anthropic, or independently that of OpenAI; the stronger OpenAI bound further sharpens the Exact Matching time to $2^{2^{O((\log_2 n)^{1/2}\log_2\log_2(n+2))}}$.

## What is in this repository

- `paper/` — frozen PDF of the paper (`exact_matching_short_v2.20.pdf`, v2.20).
- `tex/` — public LaTeX source (`exact_matching_short_v2.20.tex`, v2.20).
- [lean/](lean/) — the Lean 4 formal statements, proofs, claim audit, and verification scripts (35 declarations in `ExactMatching.Paper`: 32 proved self-contained, Corollary 1's 2 declarations proved from Lean's three standard axioms alone via the locally checked Apache-2.0 Lean 4.35.0 port of `[A26]` `Paper.Rate` at `anthropics/formal-math` `11b6c7e3` — see [lean/THIRD_PARTY_A26_NOTICE.md](lean/THIRD_PARTY_A26_NOTICE.md) — and Remark 1's tradeoff proved given `[O26]` `O26_Thm_1_1` unrefereed; deterministic running-time bounds including Theorem A(a)–(b), the standalone `[O26]`-to-`H(c)` paragraph after Corollary 1, and randomized/parallel complexity remarks are outside this verification). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the independent minimal-mode challenge statements and configuration for comparing all 35 target declarations against the proof library with `lake comparator`.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
