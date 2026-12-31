-- fact_proper_finite_fibers_finite: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_proper_finite_fibers_finite_c33feb2e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace

/-- Analytic properness implies algebraic properness. The analytic topology is
on the canonical complex points, and the analytic map is the one identified
with `f` by `IsAlgebraicMap.schemeLift_spec`.

The companion steps use `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_closedPoints`
and `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_closedPoints_over_field`
for finite fibers, `AlgebraicGeometry.Scheme.Hom.isConstructible_image` and
`Topology.IsConstructible.subset_iff_inter_closedPoints_subset` for surjectivity,
and `AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite` for finiteness. -/
theorem IsAlgebraicMap.isProper_of_analytification
    {X Y : Type} {A : ComplexAlgebraicModel X} {B : ComplexAlgebraicModel Y}
    {f : X → Y} (ha : IsAlgebraicMap A B f)
    [IsQuasiProjective (A.scheme ↘ Spec (.of ℂ))]
    [IsQuasiProjective (B.scheme ↘ Spec (.of ℂ))]
    (hp : IsProperMap (ha.schemeLift.hom.analytificationMap (K := ℂ))) :
    IsProper ha.schemeLift.hom := by sorry