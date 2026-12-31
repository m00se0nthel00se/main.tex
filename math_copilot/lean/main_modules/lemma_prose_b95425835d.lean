-- lemma_prose_b95425835d: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_b95425835d_21236958) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold

attribute [local instance] IsometryEquiv.instMulAction

variable {E H X M Z G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [EMetricSpace X] [ChartedSpace H X] [IsManifold I ⊤ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X]
  [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
  [RiemannianBundle (fun b : M => TangentSpace I b)]
  [IsContinuousRiemannianBundle E (fun b : M => TangentSpace I b)]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {ρ : G →* (Z ≃ᵢ Z)} {p : X → M}

theorem ksDescent_countableGroup {Y B Γ : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [SecondCountableTopology Y] [Group Γ] [MulAction Γ Y] {q : Y → B}
    (hq : IsQuotientCoveringMap q Γ) (y : Y) : Countable Γ := by
  have hcover : IsCoveringMap q := IsQuotientCoveringMap.isCoveringMap (f := q) (G := Γ) hq
  have : DiscreteTopology (q ⁻¹' {q y}) := (hcover (q y)).discreteTopology_fiber
  have : Countable (q ⁻¹' {q y}) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let equiv := hq.fiberEquivGroup (⟨y, rfl⟩ : q ⁻¹' {q y})
  exact equiv.symm.injective.countable

theorem ksDescent_smoothDeck (hp : IsQuotientCoveringMap p G)
    (hsmooth : IsLocalDiffeomorph I I ⊤ p) (g : G) :
    ContMDiff I I ⊤ (fun x : X ↦ g • x) := by
  have hcomp : p ∘ (fun x : X ↦ g • x) = p := funext fun _ ↦ hp.map_smul g
  apply ContMDiff.of_comp_isLocalDiffeomorph hsmooth (hp.continuous_const_smul g)
  rw [hcomp]
  exact hsmooth.contMDiff

def ksDescent_deckDiffeomorph (hp : IsQuotientCoveringMap p G)
    (hsmooth : IsLocalDiffeomorph I I ⊤ p) (g : G) : Diffeomorph I I X X ⊤ where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  contMDiff_toFun := ksDescent_smoothDeck hp hsmooth g
  contMDiff_invFun := ksDescent_smoothDeck hp hsmooth g⁻¹

theorem ksDescent_mfderiv_deck (hp : IsQuotientCoveringMap p G)
    (hsmooth : IsLocalDiffeomorph I I ⊤ p) (g : G) (x : X) (v : TangentSpace I x) :
    mfderiv I I p (g • x) (mfderiv I I (fun y : X ↦ g • y) x v) = mfderiv I I p x v := by
  have hcomp : p ∘ (fun y : X ↦ g • y) = p := funext fun _ ↦ hp.map_smul g
  have hchain := mfderiv_comp x (hsmooth.mdifferentiable (by simp) (g • x))
    ((ksDescent_smoothDeck hp hsmooth g).mdifferentiable (by simp) x)
  rw [hcomp] at hchain
  exact (congrArg (fun deriv ↦ deriv v) hchain).symm

/-- The squared KS gradient is deck-invariant and descends almost everywhere
along a universal covering equipped with the lifted Riemannian metric. -/
theorem equivariantKSEnergyDensity_descends [SimplyConnectedSpace X]
    (hp : IsQuotientCoveringMap p G) (hsmooth : IsLocalDiffeomorph I I ⊤ p)
    (hmetric : ∀ (x : X) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I p x v) (mfderiv I I p x w) = inner ℝ v w)
    (f : MulActionHom (⇑ρ) X Z)
    (hf : HasLocallyFiniteKSEnergy I Set.univ (f : X → Z)) :
    (∀ g : G, ∀ᵐ x ∂riemannianVolume I X,
      ksEnergyDensity I hf (g • x) = ksEnergyDensity I hf x) ∧
    (∃ e : M → ℝ, ∀ᵐ x ∂riemannianVolume I X,
      e (p x) = ksEnergyDensity I hf x) := by
  have hdeck (g : G) : ∃ φ : Diffeomorph I I X X ⊤,
      (∀ x, φ x = g • x) ∧ ∀ (x : X) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w := by
    refine ⟨ksDescent_deckDiffeomorph hp hsmooth g, fun _ ↦ rfl, ?_⟩
    intro x v w
    change inner ℝ (mfderiv I I (fun y : X ↦ g • y) x v)
      (mfderiv I I (fun y : X ↦ g • y) x w) = inner ℝ v w
    let baseInner (b : M) (a c : E) : ℝ := inner ℝ (show TangentSpace I b from a) c
    calc
      _ = baseInner (p (g • x))
          (mfderiv I I p (g • x) (mfderiv I I (fun y : X ↦ g • y) x v))
          (mfderiv I I p (g • x) (mfderiv I I (fun y : X ↦ g • y) x w)) :=
        (hmetric (g • x) _ _).symm
      _ = baseInner (p x) (mfderiv I I p x v) (mfderiv I I p x w) := by
        rw [ksDescent_mfderiv_deck hp hsmooth g x v, ksDescent_mfderiv_deck hp hsmooth g x w,
          hp.map_smul g]
      _ = _ := hmetric x v w
  have hinv := ksEnergyDensity_ae_deck_invariant I
    (fun g x ↦ map_smulₛₗ f g x) hf hdeck
  refine ⟨hinv, ?_⟩
  have hX := ((simply_connected_iff_unique_homotopic X).mp inferInstance).1
  have : Countable G := ksDescent_countableGroup hp (Classical.choice hX)
  obtain ⟨lift, hlift⟩ := hp.surjective.hasRightInverse
  refine ⟨fun b ↦ ksEnergyDensity I hf (lift b), ?_⟩
  filter_upwards [ae_all_iff.mpr hinv] with x hx
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hlift (p x))
  exact hg ▸ hx g

theorem ksDescent_form_congr {U V : Set X} {f₁ f₂ : X → Z}
    (hU : U = V) (hfun : f₁ = f₂)
    (hf₁ : HasLocallyFiniteKSEnergy I U f₁) (hf₂ : HasLocallyFiniteKSEnergy I V f₂) :
    (ksPullbackTensor I hf₁).form = (ksPullbackTensor I hf₂).form := by
  subst V f₂
  rfl

/-- The KS pullback form is deck-invariant and descends to the base, with the
comparison in both tangent slots made using the differential of the covering. -/
theorem equivariantKSPullbackTensor_descends [SimplyConnectedSpace X]
    (hp : IsQuotientCoveringMap p G) (hsmooth : IsLocalDiffeomorph I I ⊤ p)
    (hmetric : ∀ (x : X) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I p x v) (mfderiv I I p x w) = inner ℝ v w)
    (f : MulActionHom (⇑ρ) X Z)
    (hf : HasLocallyFiniteKSEnergy I Set.univ (f : X → Z)) :
    (∀ g : G, ∀ᵐ x ∂riemannianVolume I X,
      ∀ v w : TangentSpace I x,
        (ksPullbackTensor I hf).form (g • x)
          (mfderiv I I (fun y : X => g • y) x v)
          (mfderiv I I (fun y : X => g • y) x w) =
        (ksPullbackTensor I hf).form x v w) ∧
    (∃ t : (b : M) → LinearMap.BilinForm ℝ (TangentSpace I b),
      ∀ᵐ x ∂riemannianVolume I X, ∀ v w : TangentSpace I x,
        t (p x) (mfderiv I I p x v) (mfderiv I I p x w) =
          (ksPullbackTensor I hf).form x v w) := by
  have hinv (g : G) : ∀ᵐ x ∂riemannianVolume I X, ∀ v w : TangentSpace I x,
      (ksPullbackTensor I hf).form (g • x)
        (mfderiv I I (fun y : X ↦ g • y) x v) (mfderiv I I (fun y : X ↦ g • y) x w) =
      (ksPullbackTensor I hf).form x v w := by
    let φ := ksDescent_deckDiffeomorph hp hsmooth g
    obtain ⟨hdom, hdom_ae⟩ := ksPullbackTensor_comp_diffeomorph I I hf φ
    obtain ⟨htar, htar_ae⟩ := ksPullbackTensor_comp_target_isometry I hf (ρ g)
    have heq : (f : X → Z) ∘ φ = (ρ g : Z → Z) ∘ (f : X → Z) :=
      funext fun x ↦ map_smulₛₗ f g x
    have hform := ksDescent_form_congr Set.preimage_univ heq hdom htar
    rw [show (riemannianVolume I X).restrict (φ ⁻¹' Set.univ) = riemannianVolume I X by simp]
      at hdom_ae
    rw [Measure.restrict_univ] at htar_ae
    filter_upwards [hdom_ae, htar_ae] with x hxdom hxtar
    intro v w
    change (ksPullbackTensor I hf).form (φ x) (mfderiv I I φ x v) (mfderiv I I φ x w) = _
    rw [← hxdom v w, hform, hxtar]
  refine ⟨hinv, ?_⟩
  have hX := ((simply_connected_iff_unique_homotopic X).mp inferInstance).1
  have : Countable G := ksDescent_countableGroup hp (Classical.choice hX)
  obtain ⟨lift, hlift⟩ := hp.surjective.hasRightInverse
  let dp := hsmooth.mfderivToContinuousLinearEquiv (by simp)
  let push (x : X) : LinearMap.BilinForm ℝ (TangentSpace I (p x)) :=
    let inv := (dp x).symm.toContinuousLinearMap.toLinearMap
    ((ksPullbackTensor I hf).form x).comp inv inv
  have hpush (x : X) (v w : TangentSpace I x) :
      push x (mfderiv I I p x v) (mfderiv I I p x w) =
        (ksPullbackTensor I hf).form x v w := by
    change (ksPullbackTensor I hf).form x ((dp x).symm (dp x v)) ((dp x).symm (dp x w)) = _
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨fun b ↦ push (lift b), ?_⟩
  filter_upwards [ae_all_iff.mpr hinv] with x hx
  intro v w
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hlift (p x))
  change push (lift (p x)) (mfderiv I I p x v) (mfderiv I I p x w) = _
  rw [← hg, ← ksDescent_mfderiv_deck hp hsmooth g x v,
    ← ksDescent_mfderiv_deck hp hsmooth g x w, hpush]
  exact hx g v w

/-- Evaluate the distance of the two equivariant lifts at a chosen point over `b`. -/
noncomputable def flatBundleLiftDistanceOnBase {B Y F Γ : Type*}
    [TopologicalSpace B] [TopologicalSpace Y] [Group Γ] [MulAction Γ Y] [MetricSpace F]
    {σ : Γ →* (F ≃ᵢ F)} {q : Y → B} (hq : IsQuotientCoveringMap q Γ)
    (s t : MulActionHom (⇑σ) Y F) (b : B) : ℝ :=
  let y := Classical.choose (hq.toIsQuotientMap.surjective b)
  dist (s y) (t y)

/-- The distance of two sections is independent of the chosen lift. -/
theorem flatBundleDistanceOnBase_apply_lift {B Y F Γ : Type*}
    [TopologicalSpace B] [TopologicalSpace Y] [Group Γ] [MulAction Γ Y] [MetricSpace F]
    {σ : Γ →* (F ≃ᵢ F)} {q : Y → B} (hq : IsQuotientCoveringMap q Γ)
    (s t : MulActionHom (⇑σ) Y F) (y : Y) :
    flatBundleLiftDistanceOnBase hq s t (q y) = dist (s y) (t y) := by
  let lift := Classical.choose (hq.toIsQuotientMap.surjective (q y))
  have hlift : q lift = q y := Classical.choose_spec (hq.toIsQuotientMap.surjective (q y))
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp hlift
  change dist (s lift) (t lift) = _
  rw [← hg, map_smulₛₗ s, map_smulₛₗ t]
  exact (σ g).dist_eq (s y) (t y)

/-- In the associated-bundle presentation the distance is computed from the
coordinates in any common frame. The inverse coordinate construction is
`Bundle.AssociatedBundle.ofEquivariant`, with inverse laws
`Bundle.AssociatedBundle.toEquivariant_ofEquivariant` and
`Bundle.AssociatedBundle.ofEquivariant_toEquivariant`. -/
theorem associatedBundleSectionDistance_descends {B F Γ : Type*}
    [TopologicalSpace B] [Group Γ] [TopologicalSpace Γ] {P : B → Type*}
    [TopologicalSpace (TotalSpace Γ P)] [(b : B) → TopologicalSpace (P b)]
    [FiberBundle Γ P] [(b : B) → MulAction Γᵐᵒᵖ (P b)] [PrincipalBundle Γ P]
    [MetricSpace F] [MulAction Γ F] [ContinuousSMul Γ F] [IsIsometricSMul Γ F]
    (s t : ∀ b, AssociatedBundle Γ P F b) :
    ∃ d : B → ℝ, ∀ x : TotalSpace Γ P,
      d x.proj = dist (Bundle.AssociatedBundle.toEquivariant Γ s x)
        (Bundle.AssociatedBundle.toEquivariant Γ t x) := by
  let frame (b : B) : P b := (FiberBundle.homeomorphAt Γ P b).symm 1
  refine ⟨fun b ↦ dist (Bundle.AssociatedBundle.toEquivariant Γ s ⟨b, frame b⟩)
    (Bundle.AssociatedBundle.toEquivariant Γ t ⟨b, frame b⟩), ?_⟩
  rintro ⟨b, y⟩
  let g := PrincipalBundle.division Γ (frame b) y
  have hg : MulOpposite.op g • frame b = y := PrincipalBundle.smul_division (G := Γ) (frame b) y
  rw [← hg, Bundle.AssociatedBundle.toEquivariant_smul,
    Bundle.AssociatedBundle.toEquivariant_smul, dist_smul]