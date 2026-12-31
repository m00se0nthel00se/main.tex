-- fact_torelli_quasi_finite: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_torelli_quasi_finite_7df57b30) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry

/-- Complex points in the fiber of a scheme lift over the complex point indexed by `y`. -/
def AlgebraicMapLift.complexFiber {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (j : AlgebraicMapLift A B f) (y : Y) :
    Set (QPComplexPoint A.scheme) :=
  (fun x : QPComplexPoint A.scheme => x.map j.hom) ⁻¹' {B.iota y}

/-- Oort–Steenbrink: each complex fiber of the scheme lift of the level-three Torelli
map has at most two complex points. Local quasi-finiteness is a consequence, not
an additional assumption: use `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_ratPoints`
with the finite-type complex models and the identification of complex points with
closed points. -/
theorem levelThreeTorelli_fiber_ncard_le_two (g : ℕ) (hg : 2 ≤ g)
    (y : SiegelLevelThree g) :
    ((levelThreeTorelli g hg).property.1.schemeLift.complexFiber y).Finite ∧
      ((levelThreeTorelli g hg).property.1.schemeLift.complexFiber y).ncard ≤ 2 := by sorry