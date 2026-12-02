# Third-Party Attribution: `vp-vnp` (`Ov/`, `Nc/`, `NS1/`, `Paper/`)

The Lean 4 modules under `lean/Ov/`, `lean/Nc/`, `lean/NS1/`, and `lean/Paper/` are a Lean `v4.35.0` module-system port of the
transitive dependency closure of `Paper.Rate` (`Paper.thm_main`, 301 modules: `Ov/` 11, `Nc/` 231, `NS1/` 22, `Paper/` 37) from:

- **Repository:** `https://github.com/anthropics/formal-math` (`vp-vnp/`)
- **Pinned upstream commit:** `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`
- **Original upstream toolchain / Mathlib:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- **License:** Apache License, Version 2.0 (see `../LICENSE`; original copyright headers preserved verbatim on all 301 files).

## Scope & Modifications (Apache 2.0 §4(b))

All 301 files carry prominent Apache-2.0 §4(b) modification comments right below their preserved copyright headers:

- **286 of 301 files** (including `Paper/Rate.lean`) have zero body edits relative to upstream commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, carrying only the mechanical Lean `v4.35.0` `module` / `public import` / `@[expose] public section` header.
- **15 of 301 files** carry both the mechanical Lean `v4.35.0` `module` header and mechanical Lean/Mathlib `v4.33.1 → v4.35.0` API compatibility updates (zero semantic or statement changes):
  - `Ov/Core/Wire.lean`
  - `Nc/CaseI/Multi.lean`
  - `Nc/End/Thm.lean`
  - `Nc/FinDom.lean`
  - `Nc/Grp/StepRole.lean`
  - `Nc/PermCoeff.lean`
  - `Nc/PermGrid.lean`
  - `Nc/Price/BorderFew.lean`
  - `Nc/Rate/Defs.lean`
  - `Nc/Tow/Slp4.lean`
  - `Paper/CircuitPhi.lean`
  - `Paper/Crossing.lean`
  - `Paper/Extension.lean`
  - `Paper/LowDegChains.lean`
  - `Paper/States.lean`

## Upstream `NOTICE` (verbatim, Apache 2.0 §4(d))

*Note: This repository distributes Lean sources only; the `paper.pdf` referenced in the upstream notice below is upstream-only and is not included here.*

> vp-vnp: a Lean 4 formalization of "VP != VNP over every field"
> Copyright 2026 Anthropic, PBC
>
> This product is licensed under the Apache License, Version 2.0 (see LICENSE).
>
> The comments of the Lean files and the documents of this product quote statements and sentences of the paper named
> above, which lies in this folder as paper.pdf. The paper is included under the Apache License, Version 2.0.
>
> This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
> mathlib4 with its standard dependency set, fetched by the build tool from their public repositories at the
> revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
> plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
> MIT License (Copyright (c) 2021 mhuisi). None of these dependencies is included in this product.
