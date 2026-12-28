# rank-one-torsion-tests-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Testing power series on rank-one torsion points of a formal torus* (Concept DOI `10.5281/zenodo.25723436`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `RankOneTorsion.VerifyRoot`
- **Audited endpoints** (`RankOneTorsion/AxiomAudit.lean`):
  - `Proofs.RankOneTorsion.RT_G1.paperO_theorem_1_1`
  - `Proofs.RankOneTorsion.RT_G1.paperO_theorem_4_1`
  - `Proofs.RankOneTorsion.RT_G1.paperO_theorem_5_1`
  - `Proofs.RankOneTorsion.RT_G1.paperO_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
