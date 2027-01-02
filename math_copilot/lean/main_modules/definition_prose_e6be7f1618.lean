import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Topology.MetricSpace.CATZero
import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.RingTheory.Nagata
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_teich_contractible_2fa7b5f4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_wp_isometry_69852887
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_large_1132924c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_proper_discontinuous_10fb6c2d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wp_kahler_negative_f66606e1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_biholomorphic_047197dd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_6c116ae380_dc61e84c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_pluriharmonic_4549b660
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb : String := "f90d282b7a2c43378fe7d7a17a3c3ac0"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson UniformSpace Bundle Topology
open scoped Manifold ContDiff

attribute [local instance] IsometryEquiv.instMulAction

-- Generic descent lemmas for local isometries, coverings and Kähler forms.

section
open TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 2 P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]
  [IsContMDiffRiemannianBundle K 1 G (fun z : P ↦ TangentSpace K z)]

/-- Postcomposition with a local isometry carries the tension field by its differential. -/
theorem hrDescentAux_tensionField_postcomp [J.Boundaryless] [K.Boundaryless]
    {f : N → P} (hf : IsLocalRiemannianIsometry J K f) {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) :
    tensionField I K (f ∘ φ) x = mfderiv J K f (φ x) (tensionField I J φ x) := by
  have hf2 : ContMDiffAt J K 2 f (φ x) := hf.contMDiff.contMDiffAt.of_le (by simp)
  symm
  rw [eq_tensionField_iff (hf2.comp x hφ) (stdOrthonormalBasis ℝ (TangentSpace I x))]
  intro u hu
  have hu' : ContMDiffAt K 𝓘(ℝ) 2 u (f (φ x)) := hu
  have huf : ContMDiffAt J 𝓘(ℝ) 2 (u ∘ f) (φ x) := hu'.comp (φ x) hf2
  have h := laplaceBeltrami_comp_manifold hφ huf (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [inner_mgradient] at h
  rw [inner_mgradient]
  rw [show u ∘ (f ∘ φ) = (u ∘ f) ∘ φ from rfl, h]
  congr 1
  · exact mvfderiv_comp_apply (φ x) (hu'.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (φ x)) _
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf.hessian_comp hu', mfderiv_comp_apply x (hf.mdifferentiableAt (φ x))
      (hφ.mdifferentiableAt (by simp))]
    rfl

/-- Precomposition with a local isometry preserves the tension field. -/
theorem hrDescentAux_tensionField_precomp [K.Boundaryless]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {φ : N → P} {x : M}
    (hφ : ContMDiffAt J K 2 φ (f x)) :
    tensionField I K (φ ∘ f) x = tensionField J K φ (f x) := by
  have hf2 : ContMDiffAt I J 2 f x := hf.contMDiff.contMDiffAt.of_le (by simp)
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  symm
  rw [eq_tensionField_iff (hφ.comp x hf2) b]
  intro u hu
  have hu' : ContMDiffAt K 𝓘(ℝ) 2 u (φ (f x)) := hu
  have huφ : ContMDiffAt J 𝓘(ℝ) 2 (u ∘ φ) (f x) := hu'.comp (f x) hφ
  have h := laplaceBeltrami_comp_manifold hφ hu' (b.map e)
  rw [show u ∘ (φ ∘ f) = (u ∘ φ) ∘ f from rfl, hf.laplaceBeltrami_comp huφ, h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he, mfderiv_comp_apply x (hφ.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt x)]
  rfl
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an open submanifold with the restricted metric is a local isometry. -/
theorem hrDescentAux_subtype_val_isometry
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : TopologicalSpace.Opens M) :
    IsLocalRiemannianIsometry I I (Subtype.val : U → M) where
  contMDiff := contMDiff_subtype_val
  isInvertible_mfderiv x :=
    ⟨Manifold.tangentSpaceOpenEquiv (I := I) x, (Manifold.mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [Manifold.inner_tangentSpace_open U x v w, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    rfl

/-- Inclusion between open submanifolds is a local isometry for the restricted metrics. -/
theorem hrDescentAux_inclusion_isometry
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {V U : TopologicalSpace.Opens M} (h : V ≤ U) :
    IsLocalRiemannianIsometry I I (TopologicalSpace.Opens.inclusion h : V → U) := by
  have hV := hrDescentAux_subtype_val_isometry (I := I) V
  have hU := hrDescentAux_subtype_val_isometry (I := I) U
  have hi : ContMDiff I I ∞ (TopologicalSpace.Opens.inclusion h : V → U) := contMDiff_inclusion h
  have hd (x : V) (v : TangentSpace I x) :
      mfderiv I I (Subtype.val : V → M) x v =
        mfderiv I I (Subtype.val : U → M) (TopologicalSpace.Opens.inclusion h x) (mfderiv I I (TopologicalSpace.Opens.inclusion h : V → U) x v) :=
    mfderiv_comp_apply x (hU.mdifferentiableAt _) (hi.mdifferentiableAt (by simp)) v
  refine ⟨hi, fun x ↦ ?_, fun x v w ↦ ?_⟩
  · obtain ⟨A, hA⟩ := hV.isInvertible_mfderiv x
    obtain ⟨B, hB⟩ := hU.isInvertible_mfderiv (TopologicalSpace.Opens.inclusion h x)
    refine ⟨A.trans B.symm, ?_⟩
    ext v
    apply B.injective
    have h1 := hd x v
    rw [← hA, ← hB] at h1
    simpa using h1
  · rw [← hU.inner_mfderiv, ← hV.inner_mfderiv, hd x v, hd x w]
end

section
open TauCeti.Manifold
open scoped TauCeti TauCeti.ComplexManifold

/-- Pluriharmonicity descends along a local biholomorphism of the source and a local isometry of
the target. -/
theorem hrDescentAux_pluriharmonic_descend {E F X M T Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ∞ X]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ∞ M]
    [TopologicalSpace T] [ChartedSpace F T] [IsManifold (modelWithCornersSelf ℂ F) ∞ T]
    [RiemannianBundle (fun y : T => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun y : T => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    {p : X → M} (hp : IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ∞ p)
    (hps : Function.Surjective p)
    {q : T → Y} (hq : IsLocalRiemannianIsometry (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q)
    {u : X → T} (hu : IsKahlerPluriharmonicMap (E := E) (F := F) u)
    {m : M → Y} (hm : ∀ x, m (p x) = q (u x)) :
    IsKahlerPluriharmonicMap (E := E) (F := F) m := by
  have hsm : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞ m := by
    intro y
    obtain ⟨x, rfl⟩ := hps y
    have hx := (hp x).restrictScalars ℝ
    have h1 : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞
        (q ∘ u ∘ hx.localInverse) (p x) :=
      hq.contMDiff.contMDiffAt.comp _ (hu.1.contMDiffAt.comp _ hx.contMDiffAt_localInverse)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hx.localInverse.open_source.mem_nhds hx.localInverse_mem_source] with y hy
    rw [Function.comp_apply, Function.comp_apply, ← hm, hx.localInverse_right_inv hy]
  refine ⟨hsm, fun U φ hφ ↦ ?_⟩
  rw [isHarmonicMap_iff_forall_isHarmonicMapAt]
  intro z
  obtain ⟨x, hx⟩ := hps (φ z)
  have hl := hp x
  have hφR : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) 2 φ := by
    simpa using (hφ.contMDiff (n := 2)).restrictScalars ℝ
  have hmφ : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ F) 2 (m ∘ φ) :=
    (hsm.of_le (by simp)).comp hφR
  let V : TopologicalSpace.Opens ℂ :=
    ⟨Subtype.val '' (φ ⁻¹' hl.localInverse.source),
      U.isOpen.isOpenMap_subtype_val _ (hl.localInverse.open_source.preimage hφ.continuous)⟩
  have hVU : V ≤ U := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hVs (w : V) : φ (TopologicalSpace.Opens.inclusion hVU w) ∈ hl.localInverse.source := by
    obtain ⟨_, w', hw', rfl⟩ := w
    exact hw'
  have hzV : (z : ℂ) ∈ V := ⟨z, by
    change φ z ∈ hl.localInverse.source
    rw [← hx]
    exact hl.localInverse_mem_source, rfl⟩
  have hi := hrDescentAux_inclusion_isometry (I := modelWithCornersSelf ℝ ℂ) hVU
  let ψ : V → X := fun w ↦ hl.localInverse (φ (TopologicalSpace.Opens.inclusion hVU w))
  have hψ : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) ψ := fun w ↦
    (hl.localInverse.mdifferentiableAt (by simp) (hVs w)).comp w
      ((hφ _).comp w ((contMDiff_inclusion (n := 1) hVU).mdifferentiable (by simp) w))
  have hh := hu.2 V ψ hψ
  have hcomp : (m ∘ φ) ∘ (TopologicalSpace.Opens.inclusion hVU) = q ∘ (u ∘ ψ) := by
    funext w
    change m (φ (TopologicalSpace.Opens.inclusion hVU w)) = q (u (ψ w))
    rw [← hm, hl.localInverse_right_inv (hVs w)]
  let zV : V := ⟨z, hzV⟩
  have h1 := hrDescentAux_tensionField_precomp hi (x := zV) (hmφ.contMDiffAt)
  have h2 := hrDescentAux_tensionField_postcomp hq (hh.1.contMDiffAt (x := zV))
  have h3 : ∀ f₁ f₂ : V → Y, f₁ = f₂ →
      tensionField (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ F) f₂ zV = 0 →
      tensionField (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ F) f₁ zV = 0 := by
    rintro _ _ rfl h
    exact h
  refine ⟨hmφ.contMDiffAt, h1.symm.trans (h3 _ _ hcomp (h2.trans ?_))⟩
  rw [hh.2 zV, map_zero]
end

section
open scoped unitInterval

/-- An equivariant lift identifies the deck labels of a loop and of its image. -/
theorem hrDescentAux_fundamentalGroupEquiv_map {G X T M Y : Type*} [Group G]
    [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace M] [TopologicalSpace Y]
    [MulAction G X] [MulAction G T] [SimplyConnectedSpace X] [SimplyConnectedSpace T]
    {p : X → M} {q : T → Y} (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q G)
    {u : X → T} (hu : Continuous u) (hG : ∀ (a : G) (y : X), u (a • y) = a • u y)
    (m : C(M, Y)) (hm : ∀ y, m (p y) = q (u y)) (x : X)
    (c : FundamentalGroup M (p x)) (e : {t : T // q t = m (p x)}) (he : e.val = u x) :
    hq.fundamentalGroupEquiv e (FundamentalGroup.map m (p x) c) =
      hp.fundamentalGroupEquiv ⟨x, rfl⟩ c := by
  change hq.fundamentalGroupToMulOpposite e (FundamentalGroup.map m (p x) c) =
    hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ c
  obtain ⟨γ, rfl⟩ : ∃ γ : Path (p x) (p x), c = .of (.mk γ) := by
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep c.asHom
    exact ⟨γ, congrArg CategoryTheory.End.of hγ.symm⟩
  let Γ : C(I, X) := hp.isCoveringMap.liftPath γ x (by simp)
  have hΓ : p ∘ Γ = γ := hp.isCoveringMap.liftPath_lifts _ _ _
  have hΓ0 : Γ 0 = x := hp.isCoveringMap.liftPath_zero _ _ _
  obtain ⟨g, hg⟩ : ∃ g : G, Γ 1 = g • x := by
    have h1 : p (Γ 1) = p x := (congrFun hΓ 1).trans (by simp)
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h1
    exact ⟨g, hg.symm⟩
  have h1 := hp.fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨x, rfl⟩) hΓ hΓ0 hg
  have h2 := hq.fundamentalGroupToMulOpposite_apply_mk_eq (e := e) (γ := γ.map m.continuous)
    (g := g) (Γ := ⟨u ∘ Γ, hu.comp Γ.continuous⟩)
    (by
      funext t
      change q (u (Γ t)) = m (γ t)
      rw [← hm]
      exact congrArg m (congrFun hΓ t))
    (by
      change u (Γ 0) = e.val
      rw [hΓ0, he])
    (by
      change u (Γ 1) = g • e.val
      rw [hg, hG, he])
  exact h2.trans h1.symm
end

section
open scoped TauCeti.ComplexManifold

/-- The real differential of a holomorphic map commutes with multiplication by `i`. -/
theorem hrDescentAux_mfderiv_smul_I {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M}
    (hf : MDifferentiableAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) f x)
    (D : E →L[ℝ] F)
    (hD : D = mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) f x) (v : E) :
    D (Complex.I • v) = Complex.I • D v := by
  subst hD
  have h := hf.mfderiv_restrictScalars ℝ
  have h1 := DFunLike.congr_fun h (Complex.I • v)
  have h2 := DFunLike.congr_fun h v
  exact h1.trans (((mfderiv (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) f x).map_smul
    Complex.I v).trans (congrArg (fun w : F => Complex.I • w) h2.symm))

/-- The fundamental form of a metric is preserved by holomorphic isometries. -/
theorem hrDescentAux_form_invariant {F T : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace T] [ChartedSpace F T]
    [IsManifold (modelWithCornersSelf ℝ F) ∞ T]
    (g : T → F → F → ℝ) (om : SmoothTwoForm (modelWithCornersSelf ℝ F) T)
    (h : ∀ (x : T) (u v : F), g x u v = om.val x ![u, Complex.I • v])
    {f : T → T} (hf : ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) ∞ f)
    (hfC : MDifferentiable (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ F) f)
    (hfg : ∀ (x : T) (u v : F),
      g (f x) (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) f x u)
        (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) f x v) = g x u v) :
    SmoothForm.mpullback f hf om = om := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  obtain ⟨w', rfl⟩ : ∃ w' : F, w = Complex.I • w' :=
    ⟨-(Complex.I • (show F from w)), by
      rw [smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]⟩
  have h1 := (h _ _ _).symm.trans ((hfg x v w').trans (h _ _ _))
  have h2 := hrDescentAux_mfderiv_smul_I (hfC x) _ rfl w'
  exact (congrArg (fun z : F => om.val (f x)
    ![mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) f x v, z]) h2).trans h1

/-- A Kähler form with its metric descends along a surjective local biholomorphism. -/
theorem hrDescentAux_isKahler_descend {F T Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace T] [ChartedSpace F T] [IsManifold (modelWithCornersSelf ℂ F) ∞ T]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ∞ Y]
    {q : T → Y} (hq : IsLocalDiffeomorph (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ F) ∞ q)
    (hqs : Function.Surjective q)
    (gT : T → F → F → ℝ) (gY : Y → F → F → ℝ)
    (om : SmoothTwoForm (modelWithCornersSelf ℝ F) T) (eta : SmoothTwoForm (modelWithCornersSelf ℝ F) Y)
    (hom : om.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F T))
    (hgT : ∀ (x : T) (u v : F), gT x u v = om.val x ![u, Complex.I • v])
    (hqR : ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) ∞ q)
    (heta : SmoothForm.mpullback q hqR eta = om)
    (hgY : ∀ (x : T) (u v : F),
      gY (q x) (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x u)
        (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x v) = gT x u v) :
    eta.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F Y) ∧
      ∀ (y : Y) (u v : F), gY y u v = eta.val y ![u, Complex.I • v] := by
  have hqR' := hq.restrictScalars ℝ
  have hinv (x : T) := hqR'.isInvertible_mfderiv (by simp) x
  have hD (x : T) := hrDescentAux_mfderiv_smul_I (hq.mdifferentiable (by simp) x) _ rfl
  have hev (x : T) (u v : F) : om.eval₂ x u v =
      eta.eval₂ (q x) (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x u)
        (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x v) := by
    rw [← heta]
    exact SmoothForm.eval₂_mpullback q hqR eta x u v
  have hJ (x : T) (v : TangentSpace (modelWithCornersSelf ℝ F) x) :
      SmoothAlmostComplexStructure.ofComplexManifold F Y (q x)
        (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x v) =
      mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x
        (SmoothAlmostComplexStructure.ofComplexManifold F T x v) :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) (q x) _).trans
      ((hD x v).symm.trans (congrArg
        (mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x)
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := F) x v).symm))
  rw [SmoothTwoForm.isKahler_ofComplexManifold_iff] at hom ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hqR'.isClosed_mpullback_iff hqs]
    rw [← heta] at hom
    exact hom.1
  · intro y v w
    obtain ⟨x, rfl⟩ := hqs y
    obtain ⟨v, rfl⟩ := (hinv x).surjective v
    obtain ⟨w, rfl⟩ := (hinv x).surjective w
    rw [hJ, hJ]
    exact (hev x _ _).symm.trans ((hom.2.invariant x v w).trans (hev x v w))
  · intro y v hv
    obtain ⟨x, rfl⟩ := hqs y
    obtain ⟨v, rfl⟩ := (hinv x).surjective v
    have hv' : v ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    rw [hJ]
    exact (hom.2.tames x v hv').trans_eq (hev x v _)
  · intro y v w
    obtain ⟨x, rfl⟩ := hqs y
    obtain ⟨v, rfl⟩ := (hinv x).surjective v
    obtain ⟨w, rfl⟩ := (hinv x).surjective w
    exact ((hgY x v w).trans (hgT x v w)).trans ((hev x v (Complex.I • (show F from w))).trans
      (congrArg (fun z : F => eta.val (q x)
        ![mfderiv (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ F) q x v, z]) (hD x w)))
end

variable {g : ℕ} [hg : Fact (2 ≤ g)]


local instance hrTeichComplex : IsManifold 𝓘(ℂ, TeichmullerComplexModel g) ⊤ (TeichmullerSpace g) :=
  teichmullerIsManifold g hg.out

local instance hrTeichMetricOne : IsContMDiffRiemannianBundle (teichmullerRealModel g) 1
    (TeichmullerComplexModel g) (fun x : TeichmullerSpace g => TangentSpace (teichmullerRealModel g) x) :=
  (instWPIsContMDiffRiemannianBundle g).of_le (WithTop.coe_le_coe.mpr le_top)

local instance hrTeichCompletionCAT : IsCATZeroSpace (Completion (TeichmullerSpace g)) :=
  wpCompletion_isCATZeroSpace g

local instance hrTeichSimplyConnected : SimplyConnectedSpace (TeichmullerSpace g) := by
  letI := (teichmuller_contractible g hg.out).some.contractibleSpace
  infer_instance

variable (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H]

local instance hrTeichProper : ProperlyDiscontinuousSMul H (TeichmullerSpace g) := by
  letI := mcg_properlyDiscontinuousSMul hg.out
  infer_instance

local instance hrTeichContinuous : ContinuousConstSMul H (TeichmullerSpace g) :=
  ⟨fun a => (mcg_smul_mdifferentiable hg.out a.val).continuous⟩

local instance hrTeichFree : IsCancelSMul H (TeichmullerSpace g) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun a x ha => ?_
  let b : MulAction.stabilizer H x := ⟨a, ha⟩
  letI : Finite (MulAction.stabilizer H x) := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  obtain ⟨n, hn, hb⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite b)
  have hp : a ^ n = 1 := congrArg Subtype.val hb
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right a) (by simpa using hp)

local instance hrTeichLocallyCompact : LocallyCompactSpace (TeichmullerSpace g) :=
  ChartedSpace.locallyCompactSpace (TeichmullerComplexModel g) _

local instance hrTeichComplexAction : ContMDiffConstSMul 𝓘(ℂ, TeichmullerComplexModel g) ⊤ H (TeichmullerSpace g) :=
  ⟨fun a => (mcg_smul_mdifferentiable hg.out a.val).contMDiff⟩

local instance hrTeichRealAction : ContMDiffConstSMul (teichmullerRealModel g) ∞ H (TeichmullerSpace g) :=
  ⟨fun a => (wp_smul_contMDiff a.val).of_le le_top⟩

/-- The target of the descended map, namely the orbits for the restricted action of Γ'. -/
abbrev hrTeichQuotient := MulAction.orbitRel.Quotient H (TeichmullerSpace g)

noncomputable abbrev hrTeichProjection : TeichmullerSpace g → hrTeichQuotient H :=
  Quotient.mk (MulAction.orbitRel H (TeichmullerSpace g))

abbrev hrTeichCovering : IsQuotientCoveringMap (hrTeichProjection H) H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

local instance hrTeichQuotientComplex : IsManifold 𝓘(ℂ, TeichmullerComplexModel g) ⊤ (hrTeichQuotient H) :=
  TauCeti.instIsManifoldQuotient

noncomputable def hrTeichQuotientMetric : ContMDiffRiemannianMetric (teichmullerRealModel g) ∞
    (TeichmullerComplexModel g) (fun x : hrTeichQuotient H => TangentSpace (teichmullerRealModel g) x) := by
  letI := teichmullerRealIsManifold g
  exact (weilPeterssonMetricData g).metric.quotient (fun a => wp_smul_preserves_metric a.val)

noncomputable instance hrTeichQuotientBundle : RiemannianBundle
    (fun x : hrTeichQuotient H => TangentSpace (teichmullerRealModel g) x) :=
  ⟨(hrTeichQuotientMetric H).toRiemannianMetric⟩

local instance hrTeichQuotientMetricOne : IsContMDiffRiemannianBundle (teichmullerRealModel g) 1
    (TeichmullerComplexModel g) (fun x : hrTeichQuotient H => TangentSpace (teichmullerRealModel g) x) :=
  (Bundle.instIsContMDiffRiemannianBundle (hrTeichQuotientMetric H)).of_le (WithTop.coe_le_coe.mpr le_top)

/-- The complex orbit projection is a local biholomorphism. -/
abbrev hrTeichProjection_localBiholomorphism :
    IsLocalDiffeomorph 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, TeichmullerComplexModel g) ⊤
      (hrTeichProjection H) := TauCeti.isLocalDiffeomorph_quotientMk

/-- The Kähler form of the WP metric upstairs. -/
noncomputable def hrWPForm : SmoothTwoForm (teichmullerRealModel g) (TeichmullerSpace g) :=
  (wp_isKahler g).choose

/-- Invariance of the WP form under the restricted action, used for its descent. -/
theorem hrWPForm_invariant (a : H) :
    SmoothForm.mpullback (fun x : TeichmullerSpace g => a • x)
      (contMDiff_const_smul a : ContMDiff (teichmullerRealModel g) (teichmullerRealModel g) ∞ _) hrWPForm =
        hrWPForm := by
  have := teichmullerRealIsManifold g
  exact hrDescentAux_form_invariant
    (fun (x : TeichmullerSpace g) (u v : TeichmullerComplexModel g) =>
      (weilPeterssonMetricData g).metric.inner x u v) hrWPForm
    (wp_isKahler g).choose_spec.2 _ (mcg_smul_mdifferentiable hg.out a.val)
    (fun x u v => wp_smul_preserves_metric a.val x u v)

/-- The WP Kähler form on `𝓜'`, obtained by smooth-form descent. -/
noncomputable def hrTeichQuotientForm : SmoothTwoForm (teichmullerRealModel g) (hrTeichQuotient H) := by
  letI := teichmullerRealIsManifold g
  exact SmoothForm.descend hrWPForm (hrWPForm_invariant H)

/-- The descended form is Kähler and induces the descended metric. -/
theorem hrTeichQuotientForm_isKahler :
    letI := IsManifold.restrictScalars ℝ (hrTeichQuotientComplex (H := H))
    (hrTeichQuotientForm H).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (TeichmullerComplexModel g) (hrTeichQuotient H)) ∧
    ∀ (x : hrTeichQuotient H) (v w : TeichmullerComplexModel g),
      (hrTeichQuotientMetric H).inner x v w = ((↑(hrTeichQuotientForm H) : RoughForm (teichmullerRealModel g) (hrTeichQuotient H) ℝ 2) x)
        ![v, Complex.I • w] := by
  have := teichmullerRealIsManifold g
  have := IsManifold.restrictScalars ℝ (hrTeichQuotientComplex (H := H))
  exact hrDescentAux_isKahler_descend (q := hrTeichProjection H)
    TauCeti.isLocalDiffeomorph_quotientMk Quotient.mk_surjective
    (fun (x : TeichmullerSpace g) (u v : TeichmullerComplexModel g) =>
      (weilPeterssonMetricData g).metric.inner x u v)
    (fun (x : hrTeichQuotient H) (u v : TeichmullerComplexModel g) =>
      (hrTeichQuotientMetric H).inner x u v)
    hrWPForm (hrTeichQuotientForm H)
    (wp_isKahler g).choose_spec.1 (wp_isKahler g).choose_spec.2
    TauCeti.isLocalDiffeomorph_quotientMk.contMDiff
    SmoothForm.mpullback_quotientMk_descend
    (fun x u v => (weilPeterssonMetricData g).metric.quotient_inner_mfderiv
      (fun a => wp_smul_preserves_metric a.val) x u v)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
  [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
  [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
  [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]

abbrev hrSourceCovering : IsQuotientCoveringMap (growthProjection H X) H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The deck representation is inclusion. This based fundamental-group input to the
existence theorem compensates for the inverse used in `growthDeckRepresentation`. -/
noncomputable def hrBasedRepresentation (x : X) :
    FundamentalGroup (GrowthQuotient H X) (growthProjection H X x) →* MappingClassGroup g :=
  H.subtype.comp (((hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩).trans
    (MulEquiv.inv' H).symm).toMonoidHom

omit [IsMulTorsionFree H] in
/-- Read through the deck action, the based representation is the inclusion of `Γ'`. -/
theorem hrDescentAux_based_deck (x : X) (a : H) :
    hrBasedRepresentation H x (((MulEquiv.inv' H).trans
      ((hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩).symm) a) = a.val := by
  simp [hrBasedRepresentation]

omit [IsMulTorsionFree H] in
theorem hrBasedRepresentation_isSufficientlyLarge [Subgroup.FiniteIndex H] (x : X) :
    (hrBasedRepresentation H x).IsSufficientlyLarge := by
  obtain ⟨a, ha, b, hb, hab⟩ := mcg_finiteIndex_isSufficientlyLarge H
  exact ⟨a, ⟨_, hrDescentAux_based_deck H x ⟨a, ha⟩⟩, b, ⟨_, hrDescentAux_based_deck H x ⟨b, hb⟩⟩, hab⟩

noncomputable abbrev hrCompletionRepresentation (x : X) :=
  (mcgCompletionAction g).comp (hrBasedRepresentation H x)

omit [IsMulTorsionFree H] in
theorem hrSemisimpleMonodromy (x : X) (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) :
    HasSemisimpleLocalMonodromies (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) S := by
  intro f hf he a
  exact mcgCompletionAction_isSemisimple _

/-- The lift selected by the existence and uniqueness theorem for the inclusion of Γ'. -/
noncomputable def hrChosenLift [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) : X → TeichmullerSpace g :=
  ⇑(existsUnique_wp_equivariant_pluriharmonic_map (hrSourceCovering H) S
    (growthProjection H X x) ⟨x, rfl⟩ (hrBasedRepresentation H x)
    (hrBasedRepresentation_isSufficientlyLarge H x)).exists.choose

/-- The equivariant lift and its descent, based at a point of the source universal cover. -/
structure HRPluriharmonicDescent [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) where
  lift : X → TeichmullerSpace g
  lift_eq_chosen : lift = hrChosenLift H S x
  equivariant : ∀ (a : H) (y : X), lift (a • y) = a • lift y
  lift_pluriharmonic : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) lift
  completion_equivariant : IsRhoEquivariant
    (growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x))
    (fun y => Completion.coe' (lift y))
  logarithmic_growth : IsRhoEquivariant.HasLogarithmicEnergyGrowth
    (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) S (hrSemisimpleMonodromy H x S)
    completion_equivariant
  map : C(GrowthQuotient H X, hrTeichQuotient H)
  commutes : ⇑map ∘ growthProjection H X = hrTeichProjection H ∘ lift
  map_pluriharmonic : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑map)
  fundamentalGroup_identity : ∀ c : FundamentalGroup (GrowthQuotient H X) (growthProjection H X x),
    ∀ e : {t : TeichmullerSpace g // hrTeichProjection H t = map (growthProjection H X x)},
      e.val = lift x →
      (hrTeichCovering H).fundamentalGroupEquiv e (FundamentalGroup.map map (growthProjection H X x) c) =
        (hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩ c

/-- The chosen lift is equivariant for the given action of `Γ'`. -/
theorem hrDescentAux_lift_equivariant [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) (a : H) (y : X) :
    hrChosenLift H S x (a • y) = a • hrChosenLift H S x y := by
  have h := (existsUnique_wp_equivariant_pluriharmonic_map (hrSourceCovering H) S
    (growthProjection H X x) ⟨x, rfl⟩ (hrBasedRepresentation H x)
    (hrBasedRepresentation_isSufficientlyLarge H x)).exists.choose.map_smul' a y
  refine h.trans ?_
  change mcgWPIsometryHom g (hrBasedRepresentation H x (((MulEquiv.inv' H).trans
      ((hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩).symm) a)) (hrChosenLift H S x y) = _
  rw [hrDescentAux_based_deck]
  rfl

/-- The chosen lift is pluriharmonic. -/
theorem hrDescentAux_lift_pluriharmonic [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (hrChosenLift H S x) :=
  (existsUnique_wp_equivariant_pluriharmonic_map (hrSourceCovering H) S
    (growthProjection H X x) ⟨x, rfl⟩ (hrBasedRepresentation H x)
    (hrBasedRepresentation_isSufficientlyLarge H x)).exists.choose_spec.1

/-- The chosen lift is equivariant for the action on the completion. -/
theorem hrDescentAux_lift_completion_equivariant [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    IsRhoEquivariant
      (growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x))
      (fun y => Completion.coe' (hrChosenLift H S x y)) := by
  intro a y
  change Completion.coe' (hrChosenLift H S x (a • y)) =
    mcgCompletionAction g (hrBasedRepresentation H x (((MulEquiv.inv' H).trans
      ((hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩).symm) a))
      (Completion.coe' (hrChosenLift H S x y))
  rw [hrDescentAux_based_deck, mcgCompletionAction_coe, hrDescentAux_lift_equivariant]
  rfl

/-- The chosen lift has logarithmic energy growth. -/
theorem hrDescentAux_lift_growth [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    IsRhoEquivariant.HasLogarithmicEnergyGrowth
      (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) S (hrSemisimpleMonodromy H x S)
      (hrDescentAux_lift_completion_equivariant H S x) :=
  (existsUnique_wp_equivariant_pluriharmonic_map (hrSourceCovering H) S
    (growthProjection H X x) ⟨x, rfl⟩ (hrBasedRepresentation H x)
    (hrBasedRepresentation_isSufficientlyLarge H x)).exists.choose_spec.2

/-- The map induced by the chosen lift on orbit spaces. -/
noncomputable def hrDescentAux_map [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    C(GrowthQuotient H X, hrTeichQuotient H) where
  toFun := Quotient.map (hrChosenLift H S x) (by
    rintro _ y ⟨a, rfl⟩
    exact ⟨a, (hrDescentAux_lift_equivariant H S x a y).symm⟩)
  continuous_toFun :=
    (hrDescentAux_lift_pluriharmonic H S x).1.continuous.quotient_map' _

/-- The orbit projection is a local isometry for the descended metric. -/
theorem hrDescentAux_projection_isometry :
    IsLocalRiemannianIsometry (teichmullerRealModel g) (teichmullerRealModel g)
      (hrTeichProjection H) where
  contMDiff := by
    have := teichmullerRealIsManifold g
    exact TauCeti.isLocalDiffeomorph_quotientMk.contMDiff
  isInvertible_mfderiv x := by
    have := teichmullerRealIsManifold g
    exact (TauCeti.isLocalDiffeomorph_quotientMk (n := ∞)).isInvertible_mfderiv (by simp) x
  inner_mfderiv x v w := by
    have := teichmullerRealIsManifold g
    exact (weilPeterssonMetricData g).metric.quotient_inner_mfderiv
      (fun a => wp_smul_preserves_metric a.val) x v w

/-- Apply `existsUnique_wp_equivariant_pluriharmonic_map` to `hrBasedRepresentation` and
then descend the resulting lift through the two orbit coverings. -/
noncomputable def hrPluriharmonicDescent [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    HRPluriharmonicDescent H S x :=
  { lift := hrChosenLift H S x
    lift_eq_chosen := rfl
    equivariant := hrDescentAux_lift_equivariant H S x
    lift_pluriharmonic := hrDescentAux_lift_pluriharmonic H S x
    completion_equivariant := hrDescentAux_lift_completion_equivariant H S x
    logarithmic_growth := hrDescentAux_lift_growth H S x
    map := hrDescentAux_map H S x
    commutes := rfl
    map_pluriharmonic := hrDescentAux_pluriharmonic_descend (p := growthProjection H X)
      TauCeti.isLocalDiffeomorph_quotientMk Quotient.mk_surjective
      (hrDescentAux_projection_isometry H) (hrDescentAux_lift_pluriharmonic H S x) (fun _ => rfl)
    fundamentalGroup_identity := fun c e he =>
      hrDescentAux_fundamentalGroupEquiv_map (hrSourceCovering H) (hrTeichCovering H)
        (hrDescentAux_lift_pluriharmonic H S x).1.continuous (hrDescentAux_lift_equivariant H S x)
        (hrDescentAux_map H S x) (fun _ => rfl) x c e he }

 theorem hrPluriharmonicDescent_equivariant [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) (a : H) (y : X) :
    (hrPluriharmonicDescent H S x).lift (a • y) = a • (hrPluriharmonicDescent H S x).lift y :=
  (hrPluriharmonicDescent H S x).equivariant a y

 theorem hrPluriharmonicDescent_commutes [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    ⇑(hrPluriharmonicDescent H S x).map ∘ growthProjection H X =
      hrTeichProjection H ∘ (hrPluriharmonicDescent H S x).lift :=
  (hrPluriharmonicDescent H S x).commutes

 theorem hrPluriharmonicDescent_lift_pluriharmonic [Subgroup.FiniteIndex H]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g)
      (hrPluriharmonicDescent H S x).lift :=
  (hrPluriharmonicDescent H S x).lift_pluriharmonic
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb"
  let nodes := parse "AwmState"
  let stamps := parse "AwmBuild"
  -- The module's own constants, and the index of the module that holds them: imported, the
  -- module's; at the end of its own source (`inline`), none, as Lean has for whatever the
  -- file being elaborated declares.
  let _ := modName
  let ownIdx : Option ModuleIdx := Option.none
  let ownNames : Array Name := env.constants.map₂.toList.toArray.map (·.1)
  let moduleNames := env.header.moduleNames
  -- Everything a constant refers to, a theorem's proof included: the compiled module holds it.
  let refsOf : ConstantInfo → Array Name := fun ci =>
    let base := ci.type.getUsedConstants
    let more : Array Name :=
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else if let .thmInfo tv := ci then tv.value.getUsedConstants
      else if let .inductInfo iv := ci then iv.ctors.toArray ++ iv.all.toArray
      else if let .ctorInfo cv := ci then #[cv.induct]
      else if let .recInfo rv := ci then rv.all.toArray
        ++ (rv.rules.toArray.map (fun r => r.rhs.getUsedConstants.push r.ctor)).flatten
      else #[]
    base ++ more
  -- A theorem Lean made up for another declaration (an equation lemma, a matcher's, a
  -- `simp` auxiliary, a proof it abstracted out of a definition) is no declaration of the
  -- text: it is written wherever it is first needed, so which module holds it depends on
  -- what that module imports, and Lean lets several modules hold the same one (only while
  -- they state the same: one kept from a declaration's earlier body is refused beside the
  -- new one, see below and `STALE_AXIOMS_QUERY`). It has no
  -- place in the source and its name extends the declaration's; it stands for that
  -- declaration here.
  let baseOf : Name → Option Name := fun c => Id.run do
    for start in [c, privateToUserName c] do
      let mut p := start.getPrefix
      for _ in [0:64] do
        if p.isAnonymous then break
        if env.contains p then return Option.some p
        p := p.getPrefix
    return Option.none
  let isAux : Name → CommandElabM Bool := fun c => do
    if !((env.find? c).any (fun ci => ci matches .thmInfo _)) then return false
    if (← findDeclarationRanges? c).isSome then return false
    return (baseOf c).isSome
  -- An interface twin (`name.mcInterface`) is how `name` was read off its signature: a proof
  -- Lean abstracted out of that signature is written under the twin, and `name`'s type cites
  -- it, so a proof restating that type refers to it (2026-11-29, project 28). It is `name`'s.
  let written : Name → CommandElabM Name := fun c => do
    let mut r := c
    for _ in [0:8] do
      if let .str p "mcInterface" := r then
        r := p
        continue
      if !(← isAux r) then break
      r := (baseOf r).getD r
    return r
  let mut decls : Array (Name × ConstantInfo) := #[]
  -- Of `decls`, those Lean made up for a declaration and wrote no source for (a `match`'s
  -- auxiliary definition, a recursor): their names depend on what the environment already
  -- held, so two builds of one text on different imports may name them differently
  -- (2026-12-21, project 48: `….match_1_1` on every earlier node, `….match_1_3` on the
  -- nodes the text names). Reported apart; no fingerprint covers the list.
  let mut generated : NameSet := {}
  let mut openData : NameSet := {}
  let mut ownRefs : Array (Name × Array Name) := #[]
  let mut seen : NameSet := {}
  let mut used : Array (Name × Name) := #[]
  -- Of each own constant naming `sorryAx`: the declaration it stands for, whether the `sorry`
  -- is in that declaration's own type, and whether it is synthetic (`sorryAx _ true`, Lean's
  -- mark for a term it failed to elaborate). Only words the refusal; `sorried` is the verdict.
  let mut sorryParts : Array (Name × Bool × Bool) := #[]
  for (c, ci) in ownNames.filterMap (fun c => (env.find? c).map (fun ci => (c, ci))) do
    -- the module's stamp is the build's, not the text's
    if stamps.isPrefixOf c then continue
    -- nor are the twins the interface commands elaborate to read a type off
    if (`McInterface).isPrefixOf c then continue
    if let .str _ "mcInterface" := c then continue
    let mut owner := c
    if ← isAux c then
      -- A proof Lean took out of one of this module's declarations is part of it: what the
      -- proof refers to, the declaration does (2026-11-25, project 9: a definition used an
      -- earlier node's theorem only inside such a proof, and the node was not imported).
      owner ← written c
      if owner == c then continue
    else
      decls := decls.push (c, ci)
      if (← findDeclarationRanges? c).isNone && (baseOf c).isSome then
        generated := generated.insert c
      if let .axiomInfo _ := ci then
        if !(← liftTermElabM (Meta.isProp ci.type)) then
          openData := openData.insert c
    -- One Lean made up here for a declaration of another module (an equation lemma a proof
    -- here unfolded it by) states that declaration as it was when this module was built, and
    -- whatever imports this module reads it so. So what it refers to, this module rests on,
    -- the declaration itself above all, though no term of this module names either: a
    -- definitional unfolding leaves no trace in a proof (2026-12-18, project 48:
    -- `SymSurface.kappaM.eq_1`, kept from the definition's earlier body by a close that
    -- did not move when it was redrafted, and refused beside a module built on the new
    -- one). It is no declaration of this module, so nothing else here counts it.
    if owner == c || env.getModuleIdxFor? owner == ownIdx then
      ownRefs := ownRefs.push (owner, refsOf ci)
      if (refsOf ci).contains ``sorryAx then
        let val? : Option Expr :=
          if let .defnInfo dv := ci then Option.some dv.value
          else if let .opaqueInfo ov := ci then Option.some ov.value
          else if let .thmInfo tv := ci then Option.some tv.value
          else Option.none
        sorryParts := sorryParts.push (owner, owner == c && ci.type.hasSorry,
          ci.type.hasSyntheticSorry || val?.any (·.hasSyntheticSorry))
    for r0 in refsOf ci do
      let r ← written r0
      if seen.contains r then continue
      seen := seen.insert r
      if let Option.some j := env.getModuleIdxFor? r then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          used := used.push (moduleNames[j.toNat]!, r)
  -- A made-up theorem a term refers to counts by what it states, not by its name: Lean
  -- shares one abstracted proof among every declaration of a module that needs the same
  -- fact, under the name of whichever came first, so the name says what else the module
  -- holds (2026-11-25, project 3: a definition's term named a proof of the line above it in
  -- the draft and one of a helper the close added). Every term hashed below refers only to
  -- the constants listed here.
  let mut auxKeys : Std.HashMap Name UInt64 := {}
  let mut looked : NameSet := {}
  for (_, rs) in ownRefs ++ (used.filterMap fun (_, r) => (env.find? r).map ((r, refsOf ·))) do
    for r in rs do
      if looked.contains r then continue
      looked := looked.insert r
      if ← isAux r then
        if let Option.some ci := env.find? r then
          auxKeys := auxKeys.insert r (mixHash 13 (hash ci.type))
  let binfo : BinderInfo → UInt64 := fun bi =>
    if bi matches .default then 1 else if bi matches .implicit then 2
    else if bi matches .strictImplicit then 3 else 4
  let kids : Expr → List Expr := fun e =>
    if let .app f a := e then [f, a] else if let .lam _ t b _ := e then [t, b]
    else if let .forallE _ t b _ := e then [t, b]
    else if let .letE _ t v b _ := e then [t, v, b] else if let .mdata _ b := e then [b]
    else if let .proj _ _ b := e then [b] else []
  -- A binder Lean named itself (`[Fintype n]`) has a name made from where the text stood,
  -- another one in every text: only the name as written is the declaration's.
  let bname : Name → UInt64 := fun n => hash n.eraseMacroScopes
  let node : Expr → List UInt64 → UInt64 := fun x hs =>
    let sub := hs.foldl mixHash 31
    if let .bvar i := x then mixHash 1 (hash i)
    else if let .fvar f := x then mixHash 2 (hash f.name)
    else if let .mvar m := x then mixHash 3 (hash m.name)
    else if let .sort l := x then mixHash 4 (hash l)
    else if let .const n ls := x then mixHash 5 (mixHash ((auxKeys.get? n).getD (hash n)) (hash ls))
    else if x matches .app .. then mixHash 6 sub
    else if let .lam n _ _ bi := x then mixHash 7 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .forallE n _ _ bi := x then mixHash 8 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .letE n _ _ _ nd := x then mixHash 9 (mixHash (bname n) (mixHash (hash nd) sub))
    else if let .lit l := x then mixHash 10 (hash l)
    else if x matches .mdata .. then sub
    else if let .proj s i _ := x then mixHash 12 (mixHash (hash s) (mixHash (hash i) sub))
    else sub   -- unreachable: every constructor of `Expr` is above
  let _strictBEq : BEq Expr := ⟨Expr.equal⟩
  let strict : Expr → StateM (Std.HashMap Expr UInt64) (Option UInt64) := fun e => do
    let mut stack : List (Expr × Bool) := [(e, false)]
    for _ in [0:4000000] do
      if let (x, ready) :: rest := stack then
        stack := rest
        let memo ← get
        if memo.contains x then continue
        let ks := kids x
        if !ready && !ks.isEmpty then
          stack := (ks.map (·, false)) ++ ((x, true) :: stack)
        else
          let hs := ks.filterMap memo.get?
          if hs.length != ks.length then return Option.none
          modify (·.insert x (node x hs))
      else
        break
    if !stack.isEmpty then return Option.none
    return (← get).get? e
  let constHash : Name → ConstantInfo → StateM (Std.HashMap Expr UInt64) (Option UInt64) :=
    fun c ci => do
      let ty? ← strict ci.type
      if ty?.isNone then return Option.none
      let base := mixHash (hash c) (mixHash (ty?.getD 0) (hash ci.levelParams))
      let mut kindPart : UInt64 := 28           -- `.quotInfo`
      if let .defnInfo dv := ci then
        let v? ← strict dv.value
        if v?.isNone then return Option.none
        kindPart := mixHash 21 (mixHash (v?.getD 0) (hash (dv.safety == .safe, dv.safety == .unsafe)))
      else if let .opaqueInfo ov := ci then
        let v? ← strict ov.value
        if v?.isNone then return Option.none
        kindPart := mixHash 22 (mixHash (v?.getD 0) (hash ov.isUnsafe))
      -- proved or assumed: the same to whoever uses it
      else if ci matches .thmInfo _ then
        kindPart := 23
      else if let .axiomInfo av := ci then
        kindPart := if av.isUnsafe then 24 else 23
      else if let .inductInfo iv := ci then
        kindPart := mixHash 25 (mixHash (hash (iv.numParams, iv.numIndices,
            iv.isRec, iv.isUnsafe, iv.numNested)) (mixHash (hash iv.ctors) (hash iv.all)))
      else if let .ctorInfo cv := ci then
        kindPart := mixHash 26 (hash (cv.induct, cv.cidx, cv.numParams, cv.numFields))
      else if let .recInfo rv := ci then
        kindPart := mixHash 27 (hash (rv.numParams, rv.numIndices, rv.numMotives,
            rv.numMinors, rv.k))
      return Option.some (mixHash base kindPart)
  let show_ : Option UInt64 → Json := fun h? =>
    if let Option.some h := h? then Json.str (toString h) else Json.str ""
  let mut memo : Std.HashMap Expr UInt64 := {}
  let mut declares : Array (String × Json) := #[]
  let mut unknown : Array Json := #[]
  for (c, ci) in decls do
    let (h, memo') := (constHash c ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString c))
    declares := declares.push (toString c, show_ h)
  let mut uses : Array Json := #[]
  for (m, r, ci) in used.filterMap (fun (m, r) => (env.find? r).map (fun ci => (m, r, ci))) do
    let (h, memo') := (constHash r ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString r))
    uses := uses.push (Json.mkObj [("module", Json.str (toString m)),
      ("name", Json.str (toString r)), ("fingerprint", show_ h)])
  -- A declaration whose terms still name `sorryAx` (a `sorry` that was not built as its axiom)
  -- is no module: everything that imports it would rest on `sorry` without a word.
  let mut sorried : NameSet := {}
  for (c, rs) in ownRefs do
    if rs.contains ``sorryAx then sorried := sorried.insert c
  let mut sorryKinds : Std.HashMap Name (Bool × Bool) := {}
  for (c, inType, synth) in sorryParts do
    let was := (sorryKinds.get? c).getD (false, false)
    sorryKinds := sorryKinds.insert c (was.1 || inType, was.2 || synth)
  -- what rests on open data, here: its fingerprint moves with theirs
  let mut grew := !openData.isEmpty
  while grew do
    grew := false
    for (c, rs) in ownRefs do
      if !openData.contains c && rs.any openData.contains then
        openData := openData.insert c
        grew := true
  -- The library constants the module's declarations name in their statements and in their
  -- definitions' bodies (not in proofs, and not Lean's core): which of the plan's carriers a
  -- text uses, for carrier tracking (owner, 2026-12-15). Read by `read_library_refs`; no
  -- fingerprint covers it, so adding it moved no recorded verdict.
  let mut libRefs : NameSet := {}
  for (_, ci) in decls do
    let rs := ci.type.getUsedConstants ++ (
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else #[])
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !nodes.isPrefixOf mn && !stamps.isPrefixOf mn && !(`Init).isPrefixOf mn
            && !(`Std).isPrefixOf mn && !(`Lean).isPrefixOf mn then
          libRefs := libRefs.insert r
  -- The modules declaring what the module's own constants refer to, proofs included, that
  -- the prelude does not bring (it and what it imports, Lean's core with them) and that are
  -- no node's nor stamp: the library modules the text needs imported of its own (owner,
  -- 2026-12-22). Read by `read_library_modules`; no fingerprint covers it.
  let prelude := parse "AwmPrelude"
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:moduleNames.size] do
    index := index.insert moduleNames[i]! i
  let mut base : NameSet := {}
  let mut todo : Array Name := moduleNames.filter (prelude.isPrefixOf ·)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if base.contains m then continue
    base := base.insert m
    if let Option.some i := index.get? m then
      for imp in env.header.moduleData[i]!.imports do
        if !base.contains imp.module then todo := todo.push imp.module
  let mut libMods : NameSet := {}
  for (_, rs) in ownRefs do
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !base.contains mn && !nodes.isPrefixOf mn && !stamps.isPrefixOf mn then
          libMods := libMods.insert mn
  -- The axioms of other node modules the module's declarations rest on, as Lean collects
  -- them (`collectAxioms`, which for an imported constant reads what its module kept), and
  -- every axiom among the module's own constants. A module keeps the axioms its
  -- declarations reached when it was built, and was elaborated with them opaque: once one
  -- is a definition or a theorem in its owner's module, the module is built again (owner,
  -- 2026-12-27, project 59; `axiom_record`). Read by `read_axiom_record`; no fingerprint
  -- covers either list.
  let mut ownAxioms : NameSet := {}
  for c in ownNames do
    if stamps.isPrefixOf c then continue
    if let Option.some (.axiomInfo _) := env.find? c then
      ownAxioms := ownAxioms.insert c
  let mut reached : NameSet := {}
  for (c, _) in decls do
    for a in (← collectAxioms c) do
      if reached.contains a then continue
      if let Option.some j := env.getModuleIdxFor? a then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          reached := reached.insert a
  let reachedJson : Array Json := reached.toArray.filterMap fun a =>
    (env.getModuleIdxFor? a).map fun j => Json.mkObj [
      ("module", Json.str (toString moduleNames[j.toNat]!)), ("name", Json.str (toString a))]
  IO.println (Json.compress (Json.mkObj [("awm_module_facts", Json.num 1),
    ("axioms", Json.arr (ownAxioms.toArray.map (fun c => Json.str (toString c)))),
    ("reached_axioms", Json.arr reachedJson),
    ("declares", Json.mkObj declares.toList), ("uses", Json.arr uses),
    ("unknown", Json.arr unknown), ("open_data", Json.arr (openData.toArray.map (fun c => Json.str (toString c)))),
    ("sorried", Json.arr (sorried.toArray.map (fun c => Json.str (toString c)))),
    ("sorry_kinds", Json.mkObj (sorryKinds.toList.map (fun p => (toString p.1,
      Json.mkObj [("type", Json.bool p.2.1), ("synthetic", Json.bool p.2.2)])))),
    ("library_refs", Json.arr (libRefs.toArray.map (fun c => Json.str (toString c)))),
    ("library_modules", Json.arr (libMods.toArray.map (fun c => Json.str (toString c)))),
    ("generated", Json.arr (generated.toArray.map (fun c => Json.str (toString c))))]))
