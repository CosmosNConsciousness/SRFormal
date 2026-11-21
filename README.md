# SRFormal
Formalizing the Spectral Realization Framework in Lean 4 with Mathlib.

- Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml` / `lake-manifest.json`).
- Build: `lake exe cache get` (prebuilt Mathlib), then `lake build`.
- Axiom check: `lake env lean scripts/Axioms.lean`.
- Statement cards (paper ↔ Lean, for sign-off): `cards/`.

## Stage 1: the directed bordism category Bord^dir_1 (P3 §5)

| File | Content |
|---|---|
| `SRFormal/Bord/Basic.lean`, `Monoidal.lean` | Definition 5.1 (skeletal), symmetric monoidal structure |
| `SRFormal/Bord/Theorems.lean` | Theorems 1, 2, 3, 5 |
| `SRFormal/Free/*.lean` | Theorem 4 (freeness): existence, uniqueness, and the equivalence `StrongSymFun C ≌ EndoPair C` |
