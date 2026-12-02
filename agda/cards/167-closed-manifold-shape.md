# Card 167 — Layer 2: the shape of a closed manifold is its homotopy type (cited)

**Status:** a cited hypothesis, stated in `Cited.agda` (Stage 26 review, decision 2), and two
consequences proved from it. Checked with `--cubical --safe --guardedness --cohesion`. No
postulates. Cited-dependent: not counted.

**Citation and model:**
- Schreiber, *Differential cohomology in a cohesive ∞-topos*, arXiv:1310.7930, §4.4: in smooth
  ∞-groupoids, Π of a paracompact manifold is its singular ∞-groupoid.
- Shulman, *Brouwer's fixed-point theorem in real-cohesive HoTT*, arXiv:1509.07584, §8–9.

In the model (P1's 𝓔_dSt, or Sh_∞(CartSp)), ʃ of a closed manifold is the homotopy type of its
underlying space.

**Paper reference:** P1 §2.3.1, "precisely when $\pi_1(G)=0$", for $G$ a Lie group (π₁ topological);
P1 Rem sm-app's SU(2) and SO(3); survey §5.B.

**Agda files:** `ClosedManifoldShape`, `Sph`, `sumSq` in `agda/SRFormal/Cohesion/Cited.agda`;
`manifold-cell≃π₁`, `S³-silent` in `agda/SRFormal/Cohesion/GeneralG.agda`

## Agda statements

```agda
Sph R n = Σ[ x ∈ Vec R (suc n) ] sumSq x ≡ 1r             -- the unit n-sphere
record ClosedManifoldShape R ʃ : ClosedManifold, homotopyType,
  shape : ʃ M ≃ homotopyType M m ;  sphere n ;  sphere-type : homotopyType (Sph n) _ ≡ S₊ n
manifold-cell≃π₁ : G ≃ M → Conn (ʃ G) → (cell invertible) ≃ isContr ∥ h₀ ≡ h₀ ∥₂
S³-silent : G ≃ Sph R 3 → (cell invertible)       -- e.g. SU(2): it enters silently
```

## What it implies that is open in plain HoTT

With a crisp group structure on the unit 3-sphere (SU(2) as unit quaternions) and its delooping
BSU(2), [My] Lemma 2.4.1 makes ʃBSU(2) a delooping of ʃSU(2) ≃ S³. A delooping of S³ is an open
problem in plain HoTT (Buchholtz–Rijke, arXiv:1610.01134; survey §5.B). It holds in the model,
where ʃBSU(2) is the classifying space BSU(2) ≃ ℍP^∞. The hypothesis is therefore not provable
from the axioms of the layer alone, and it is used only where P1 speaks of a Lie group's
topological π₁.

## Differences from the paper

1. **Instances.** The spheres are named as closed manifolds, and since Step 10a (a) also
   SO(3) ≅ ℝP³ (`so3`, `so3-type`, card 176). `S³-silent` takes a crisp delooping of G and an
   equivalence G ≃ Sph 3 as inputs; the quaternion group structure on Sph 3 is constructed in
   card 175 (`SU2`), which applies it.

**Sign-off:** ☒ approved — 2026-12-02
