-- definition_prose_e6be7f1618: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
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