-- proposition_algebraicmorphism: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_algebraicmorphism_951ee9b0) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson Topology AlgebraicGeometry CategoryTheory
open scoped Manifold

attribute [local instance] hrTeichProper hrTeichContinuous hrTeichFree hrTeichLocallyCompact

variable {g : ℕ} [hg : Fact (2 ≤ g)]
  (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [H.FiniteIndex]
  {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
  [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
  [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
  [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]

/-- In the holomorphic presentation, the standing descent is induced by an
isomorphism of the given quasiprojective models over `ℂ`. -/
theorem hrPluriharmonicDescent_isAlgebraicIso
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S) (hMax : C.IsMaximal (hrBasedRepresentation H x))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (hu : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g)
      (⇑(hrPluriharmonicDescent H S x).map)) :
    letI := @teichmullerSubgroupChartedSpace g hg
    letI := @teichmullerSubgroupIsManifold g hg
    letI := @teichmullerSubgroupConnectedSpace g hg
    ∃ ha : IsAlgebraicMap (.ofQuasiProjective S)
        (.ofQuasiProjective (moduliQuasiProjectiveStructure H))
        (⇑(hrPluriharmonicDescent H S x).map),
      IsIso ha.schemeLift.hom := by
  letI := @teichmullerSubgroupChartedSpace g hg
  letI := @teichmullerSubgroupIsManifold g hg
  letI := @teichmullerSubgroupConnectedSpace g hg
  obtain ⟨ha, hf, _⟩ := hrPluriharmonicDescent_finite_surjective H S x C hMax hDim hu
  obtain ⟨equiv, _⟩ := hrPluriharmonicDescent_exists_homotopyEquiv H S x
  letI := S.finiteCWType
  letI := (moduliQuasiProjectiveStructure H).finiteCWType
  exact ⟨ha, finite_moduli_cover_map_isIso_of_eulerChar_eq hg.out H S
    (moduliQuasiProjectiveStructure H) _ ⟨ha, hf⟩
    (hrPluriharmonicDescent_surjective H S x C hMax hDim) equiv.eulerChar_eq⟩

open scoped ContDiff
open TopologicalSpace

set_option maxHeartbeats 800000
/-- The standing descent in the holomorphic presentation is a biholomorphism. -/
theorem hrPluriharmonicDescent_exists_biholomorphism
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S) (hMax : C.IsMaximal (hrBasedRepresentation H x))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (hu : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g)
      (⇑(hrPluriharmonicDescent H S x).map)) :
    ∃ e : Diffeomorph (modelWithCornersSelf ℂ E)
        (modelWithCornersSelf ℂ (TeichmullerComplexModel g))
        (GrowthQuotient H X) (hrTeichQuotient H) ⊤,
      (⇑e) = (⇑(hrPluriharmonicDescent H S x).map) := by
  have standing_eval_pullback {A B : Scheme.{0}} [A.Over (Spec (.of ℂ))]
      [B.Over (Spec (.of ℂ))] (φ : A ⟶ B) (p : QPComplexPoint A) (q : QPComplexPoint B)
      (heq : p.val ≫ φ = q.val) (U : B.Opens) (hp : p.point ∈ φ ⁻¹ᵁ U)
      (hq : q.point ∈ U) (sectionVal : Γ(B, U)) :
      q.eval U hq sectionVal = p.eval _ hp (φ.app U sectionVal) := by
    obtain ⟨q, hq'⟩ := q
    change p.val ≫ φ = q at heq
    subst q
    unfold QPComplexPoint.eval QPComplexPoint.point
    dsimp only
    erw [Scheme.residueFieldMap_comp p.val φ (IsLocalRing.closedPoint ℂ)]
    exact congrArg (fun value => (p.val.residueFieldMap (IsLocalRing.closedPoint ℂ) ≫
      (Scheme.Spec.residueFieldIsoOfField (IsLocalRing.closedPoint ℂ)).hom) value)
      (Scheme.evaluation_naturality_apply φ p.point hp sectionVal)
  
  have standing_smooth_of_regular {F G M N : Type}
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
      [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ⊤ M] [ConnectedSpace M]
      [TopologicalSpace N] [ChartedSpace G N] [IsManifold 𝓘(ℂ, G) ⊤ N] [ConnectedSpace N]
      (source : SmoothQuasiProjectiveStructure F M) (target : SmoothQuasiProjectiveStructure G N)
      (f : M → N) (hc : Continuous f) (φ : source.X_alg ⟶ target.X_alg)
      (heq : ∀ z, (source.iota z).val ≫ φ = (target.iota (f z)).val) :
      ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ⊤ f := by
    suffices hs : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ f from
      (hs.mdifferentiable (by simp)).contMDiff
    intro z
    obtain ⟨U, _, V, hz, hV, sections, W, chart, hchart⟩ := target.local_coordinates (f z)
    let D : Opens M := ⟨f ⁻¹' V, V.isOpen.preimage hc⟩
    let restricted : D → V := fun y => ⟨f y.val, y.property⟩
    let region : Opens M := ⟨{y | (source.iota y).point ∈ φ ⁻¹ᵁ U}, source.isOpen_preimage _⟩
    have hsub : D ≤ region := by
      intro y hy
      change ((source.iota y).val ≫ φ) (IsLocalRing.closedPoint ℂ) ∈ U
      rw [heq]
      exact hV (restricted ⟨y, hy⟩)
    have hcoord : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, Fin (Module.finrank ℂ G) → ℂ) ∞
        (chart ∘ restricted) := by
      apply (ContMDiff.subtypeVal_comp_iff W _).mp
      apply contMDiff_pi_module_iff.mpr
      intro j
      have hfun : (fun y : D => (chart (restricted y)).val j) =
          (fun y : region => (source.iota y.val).eval _ y.property (φ.app U (sections j))) ∘
            Opens.inclusion hsub := by
        funext y
        rw [hchart]
        exact standing_eval_pullback φ _ _ (heq y.val) U (hsub y.property) _ _
      simp only [Function.comp_apply]
      rw [hfun]
      exact (source.holomorphic_eval _ (φ.app U (sections j))).contMDiff.comp
        (contMDiff_inclusion hsub)
    have hr : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ restricted := by
      simpa only [Function.comp_def, Diffeomorph.symm_apply_apply] using
        (chart.symm.contMDiff.of_le (show (∞ : ℕ∞ω) ≤ ⊤ from le_top)).comp hcoord
    exact (contMDiffAt_subtype_iff (f := f) (x := (⟨z, hz⟩ : D))).mp
      ((contMDiff_subtype_val.comp hr) _)
  
  letI := @teichmullerSubgroupChartedSpace g hg
  letI := @teichmullerSubgroupIsManifold g hg
  letI := @teichmullerSubgroupConnectedSpace g hg
  obtain ⟨ha, hiso⟩ := hrPluriharmonicDescent_isAlgebraicIso H S x C hMax hDim hu
  let target := moduliQuasiProjectiveStructure H
  let f := (hrPluriharmonicDescent H S x).map
  let φ : S.X_alg ⟶ target.X_alg := ha.schemeLift.hom
  haveI : IsIso φ := hiso
  have heq (z) : (S.iota z).val ≫ φ = (target.iota (f z)).val :=
    congrArg Subtype.val (ha.schemeLift_spec z)
  have hinj : Function.Injective f := by
    intro a b hab
    apply S.iota.injective
    apply Subtype.ext
    rw [← cancel_mono φ, heq, heq, hab]
  let equiv := Equiv.ofBijective f ⟨hinj, hrPluriharmonicDescent_surjective H S x C hMax hDim⟩
  have hc : Continuous equiv.symm := (equiv.toHomeomorphOfContinuousClosed f.continuous
    (hrPluriharmonicDescent_isProperMap H S x C hMax).isClosedMap).symm.continuous
  refine ⟨{ toEquiv := equiv, contMDiff_toFun := hu.contMDiff,
            contMDiff_invFun := standing_smooth_of_regular target S equiv.symm hc (inv φ) ?_ }, rfl⟩
  intro y
  rw [← cancel_mono φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id, heq]
  exact congrArg (fun t => (target.iota t).val) (equiv.apply_symm_apply y).symm