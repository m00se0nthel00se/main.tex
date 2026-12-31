-- lemma_evaluation: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_evaluation_23e4464b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold

section EvIsometry
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [EMetricSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) 1 X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) X]

/-- Curves which move less have smaller speed. -/
theorem evVelocity_le {γ₁ γ₂ : ℝ → X} (h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ₁ 0)
    (h₂ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ₂ 0)
    (h : ∀ t, edist (γ₁ 0) (γ₁ t) ≤ edist (γ₂ 0) (γ₂ t)) :
    ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₁ 0‖ ≤
      ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₂ 0‖ := by
  set v := TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₁ 0 with hv
  -- the speed of `γ₂` is continuous near `0`
  let O : Set ℝ := {t : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ₂ t}
  have hO : IsOpen O := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have h0O : O ∈ 𝓝 (0 : ℝ) := hO.mem_nhds h₂
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ₂ O :=
    fun t (ht : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ₂ t) => ht.contMDiffWithinAt
  have hcont : ContinuousAt (fun t => ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₂ t‖) 0 :=
    (hsm.continuousOn_norm_curveVelocity hO).continuousAt h0O
  have key : ∀ r : ℝ, 1 < r → ∀ K : ℝ, ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₂ 0‖ < K →
      ‖v‖ ≤ r * K := by
    intro r hr K hK
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hK.le
    -- upper bound for `γ₂`
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ O ∧
        ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ₂ t‖ < K :=
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ O from h0O).and (hcont.eventually (gt_mem_nhds hK))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev2
    have hlip : LipschitzOnWith K.toNNReal γ₂ (Metric.ball 0 δ) :=
      TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := 𝓘(ℝ, ℂ))
        (convex_ball (0 : ℝ) δ).ordConnected (fun t ht => (hball t ht).1)
        (fun t ht => by rw [Real.coe_toNNReal K hK0]; exact (hball t ht).2.le)
    -- lower bound for `γ₁`
    let F := TangentSpace 𝓘(ℝ, ℂ) (γ₁ 0)
    let L : ℂ →L[ℝ] F := ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (γ₁ 0))
    have hchart := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve (I := 𝓘(ℝ, ℂ)) (γ := γ₁)
      (t := (0 : ℝ)) (TauCeti.Manifold.hasMFDerivAt_curveVelocity h₁)
    have hder : HasDerivAt (fun t => L (extChartAt 𝓘(ℝ, ℂ) (γ₁ 0) (γ₁ t))) (L v) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hchart
    have hev := h₁.continuousAt.eventually
      (TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (F := F) (I := 𝓘(ℝ, ℂ))
        (γ₁ 0) hr)
    have hfin := hder.le_of_lip' (C := r * K) (by positivity) (by
      filter_upwards [hev, Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht htδ
      have h3 := ht (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (γ₁ 0)))
      have h4 : edist (γ₂ 0) (γ₂ t) ≤ ENNReal.ofReal (K * ‖t - 0‖) := by
        refine (hlip (Metric.mem_ball_self hδ) htδ).trans ?_
        rw [edist_dist, dist_comm, Real.dist_eq, ENNReal.ofReal_mul hK0]
        rfl
      have h5 : ‖(ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (γ₁ 0)))‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
      have h6 : ‖L (extChartAt 𝓘(ℝ, ℂ) (γ₁ 0) (γ₁ t)) - L (extChartAt 𝓘(ℝ, ℂ) (γ₁ 0) (γ₁ 0))‖ₑ ≤
          ENNReal.ofReal (r * K * ‖t - 0‖) := by
        rw [← map_sub]
        refine h3.trans ?_
        calc ENNReal.ofReal r * ‖(ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (γ₁ 0)))‖ₑ *
              edist (γ₁ 0) (γ₁ t)
            ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal (K * ‖t - 0‖) := by
              gcongr
              exact (h t).trans h4
          _ = ENNReal.ofReal (r * K * ‖t - 0‖) := by
              rw [mul_one, ← ENNReal.ofReal_mul (by linarith), mul_assoc]
      rw [← ofReal_norm] at h6
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6)
    exact hfin
  -- let `r → 1` and `K → ‖γ₂'‖`
  refine le_of_forall_gt_imp_ge_of_dense fun K hK => ?_
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK.le
  have hlim : Tendsto (fun r : ℝ => r * K) (𝓝[>] 1) (𝓝 (1 * K)) :=
    ((continuous_id.mul continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr => key r hr K hK)

/-- A `C¹` isometry of a Riemannian surface preserves the norms of tangent vectors. -/
theorem evNorm_mfderiv_of_isometry {φ : X → X} (hφ : Isometry φ)
    (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ) (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v‖ = ‖v‖ := by
  obtain ⟨γ, hγ0, hγ, hγv⟩ :=
    TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq (I := 𝓘(ℝ, ℂ)) (n := 1) le_rfl x v (0 : ℝ)
  subst hγ0
  have hcomp : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (φ ∘ γ) 0 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (γ 0) v := by
    rw [← hγv, TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply,
      mfderiv_comp 0 ((hs (γ 0)).mdifferentiableAt one_ne_zero) (hγ.mdifferentiableAt one_ne_zero)]
    rfl
  have hφγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (φ ∘ γ) 0 := (hs (γ 0)).comp 0 hγ
  have h1 := evVelocity_le (γ₁ := γ) (γ₂ := φ ∘ γ) (hγ.mdifferentiableAt one_ne_zero) hφγ
    (fun t => (hφ.edist_eq _ _).ge)
  have h2 := evVelocity_le (γ₁ := φ ∘ γ) (γ₂ := γ) (hφγ.mdifferentiableAt one_ne_zero) hγ
    (fun t => (hφ.edist_eq _ _).le)
  rw [hcomp, hγv] at h1 h2
  exact le_antisymm h2 h1

theorem evInner_mfderiv_of_isometry {φ : X → X} (hφ : Isometry φ)
    (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ) (x : X) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x w) = inner ℝ v w := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    evNorm_mfderiv_of_isometry hφ hs, evNorm_mfderiv_of_isometry hφ hs,
    evNorm_mfderiv_of_isometry hφ hs]

end EvIsometry

section EvCarrier
open Set Filter
open scoped ENNReal Topology

/-- The given continuous metric as a bundled `C⁰` metric. -/
theorem evExists_bundledMetric {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) 1 X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)] :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) 0 ℂ (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x),
      ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, ℂ) x), g.inner x v w = inner ℝ v w := by
  obtain ⟨g, hg, hgi⟩ := IsContinuousRiemannianBundle.exists_continuous (F := ℂ)
    (E := fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)
  refine ⟨⟨g, fun b v w => ?_, fun b v hv => ?_, fun b => ?_, contMDiff_zero_iff.2 hg⟩,
    fun x v w => (hgi x v w).symm⟩
  · rw [← hgi, ← hgi, real_inner_comm]
  · rw [← hgi]
    exact real_inner_self_pos.2 hv
  · have h := (RiemannianBundle.g (E := fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)).isVonNBounded b
    convert h using 1
    ext v
    simp only [mem_ofPred_eq, ← hgi]
    rfl

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]

/-- The complement of the punctures as an open subset. -/
def evRegularOpens (S : PuncturedRiemannSurface M n) : TopologicalSpace.Opens M :=
  ⟨S.regularSet, (Set.finite_range S.puncture).isClosed.isOpen_compl⟩

/-- The covering projection, read as a map to an open subset. -/
def evProj (U : PuncturedSurfaceCover A Mt) : Mt → evRegularOpens A.surface := U.projection

theorem evProj_localDiffeo (U : PuncturedSurfaceCover A Mt) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (evProj U) := by
  intro x
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤
      ((Subtype.val : evRegularOpens A.surface → M) ∘ evProj U) x :=
    (U.projection_localBiholomorph x).restrictScalars ℝ
  exact h.of_comp_left (TauCeti.isLocalDiffeomorph_subtype_val _)
    U.quotientCover.continuous.continuousAt

theorem evDeck_contMDiff (U : PuncturedSurfaceCover A Mt)
    (γ : FundamentalGroup A.surface.carrier A.basepoint) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (fun x : Mt => γ • x) := by
  intro x
  have hcomp : evProj U ∘ (fun x : Mt => γ • x) = evProj U :=
    funext fun y => U.quotientCover.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩
  have hcont : ContinuousConstSMul (FundamentalGroup A.surface.carrier A.basepoint) Mt :=
    U.quotientCover.toContinuousConstSMul
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (evProj U ∘ (fun x : Mt => γ • x)) x := by
    rw [hcomp]; exact evProj_localDiffeo U x
  exact (h.of_comp_left (evProj_localDiffeo U _) (continuous_const_smul γ).continuousAt).contMDiffAt

variable [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] 
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]

/-- The structures on the punctured surface needed for the comparison theorem. -/
theorem evExists_baseStructure (U : PuncturedSurfaceCover A Mt)
    (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
      Isometry (fun x : Mt => γ • x)) :
    ∃ (_ : ChartedSpace ℂ A.surface.carrier) (_ : IsManifold 𝓘(ℝ, ℂ) 1 A.surface.carrier)
      (_ : RiemannianBundle (fun b : A.surface.carrier => TangentSpace 𝓘(ℝ, ℂ) b)),
      IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U.projection := by
  have hM : IsManifold 𝓘(ℝ, ℂ) ⊤ M := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ, ℂ) ⊤ M›
  have hM1 : IsManifold 𝓘(ℝ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
  have hO1 : IsManifold 𝓘(ℝ, ℂ) 1 (evRegularOpens A.surface) := inferInstance
  obtain ⟨g, hg⟩ := evExists_bundledMetric (X := Mt)
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (0 + 1) (evProj U) :=
    (evProj_localDiffeo U).of_le le_top
  have hsurj : Function.Surjective (evProj U) := U.quotientCover.surjective
  have hcompat : ∀ (x x' : Mt) (v w : TangentSpace 𝓘(ℝ, ℂ) x) (v' w' : TangentSpace 𝓘(ℝ, ℂ) x'),
      evProj U x = evProj U x' →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) x v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) x' v' →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) x w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) x' w' →
      g.inner x v w = g.inner x' v' w' := by
    intro x x' v w v' w' hxx' hv hw
    obtain ⟨γ, hγ⟩ := U.quotientCover.apply_eq_iff_mem_orbit.1 hxx'
    replace hγ : γ • x' = x := hγ
    subst hγ
    have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y : Mt => γ • y) :=
      (evDeck_contMDiff U γ).of_le le_top
    have hcomp : evProj U ∘ (fun y : Mt => γ • y) = evProj U :=
      funext fun y => U.quotientCover.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩
    have hp : ∀ y, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) y := fun y =>
      ((evProj_localDiffeo U).contMDiff y).mdifferentiableAt (by simp)
    have hchain : ∀ u : TangentSpace 𝓘(ℝ, ℂ) x',
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) (γ • x')
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : Mt => γ • y) x' u) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) x' u := by
      intro u
      have h := mfderiv_comp x' (hp (γ • x')) ((hφ x').mdifferentiableAt one_ne_zero)
      rw [hcomp] at h
      exact (DFunLike.congr_fun h u).symm
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evProj U) (γ • x')) :=
      (((evProj_localDiffeo U).isInvertible_mfderiv (by simp) (γ • x')).bijective).1
    have hv' := hinj (hv.trans (hchain v').symm)
    have hw' := hinj (hw.trans (hchain w').symm)
    rw [hv', hw', hg, hg]
    exact evInner_mfderiv_of_isometry (hdeck γ) hφ x' v' w'
  let c : ChartedSpace ℂ A.surface.carrier := inferInstanceAs (ChartedSpace ℂ (evRegularOpens A.surface))
  refine ⟨c, hO1, ⟨(g.descend hloc hsurj hcompat).toRiemannianMetric⟩, ?_⟩
  let r : RiemannianBundle (fun b : A.surface.carrier => TangentSpace 𝓘(ℝ, ℂ) b) :=
    ⟨(g.descend hloc hsurj hcompat).toRiemannianMetric⟩
  refine ⟨(evProj_localDiffeo U).contMDiff.of_le (by exact_mod_cast le_top),
    fun x => (evProj_localDiffeo U).isInvertible_mfderiv (by simp) x, fun x v w => ?_⟩
  exact (g.descend_inner_mfderiv hloc hsurj hcompat x v w).trans (hg x v w)

end EvCarrier

section EvConformal
open Set Filter
open scoped ENNReal Topology

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The real differential, with tangent vectors read as complex numbers. -/
def evD (f : X → M) (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) x) : ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v

/-- Composing with a holomorphic function multiplies the differential by a complex number. -/
theorem evD_holomorphic_comp {p : X → M} {G : M → ℂ} {x : X}
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p x)
    (hG : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (p x))
    (hinj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (p x))) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      evD (fun y => G (p y)) x v = a * evD p x v := by
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (p x)
  have hDa : ∀ z : ℂ, D z = D 1 * z := fun z => by
    have h := D.map_smul z 1
    simpa [mul_comm] using h
  refine ⟨D 1, fun h0 => ?_, fun v => ?_⟩
  · have h1 : D 1 = D 0 := by rw [h0, map_zero]
    have h2 : (1 : ℂ) = 0 := hinj h1
    exact one_ne_zero h2
  · have hGr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (p x) := hG.restrictScalars ℝ
    have h := mfderiv_comp x hGr hp
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => G (p y)) x v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (p x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p x v) :=
      DFunLike.congr_fun h v
    rw [← hDa]
    exact h2.trans (DFunLike.congr_fun (hG.mfderiv_restrictScalars ℝ) (evD p x v))

theorem evInner_mul (a z w : ℂ) : inner ℝ (a * z) (a * w) = ‖a‖ ^ 2 * inner ℝ z w := by
  simp only [Complex.inner, map_mul]
  have h' : a * w * ((starRingEnd ℂ) a * (starRingEnd ℂ) z) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (w * (starRingEnd ℂ) z) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
  rw [h', Complex.re_ofReal_mul]
end

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]

theorem evBiholChart_deriv {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {e : OpenPartialHomeomorph M ℂ} (he : IsKSBiholChart e) {y : M} (hy : y ∈ e.source) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e y ∧
      Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e y) := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e y :=
    (he.1 y hy).mdifferentiableAt (e.open_source.mem_nhds hy)
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm (e y) :=
    (he.2 (e y) (e.map_source hy)).mdifferentiableAt (e.open_target.mem_nhds (e.map_source hy))
  refine ⟨h1, fun v w hvw => ?_⟩
  have h3 := mfderiv_comp y h2 h1
  have h4 : (e.symm ∘ e) =ᶠ[𝓝 y] id :=
    eventually_of_mem (e.open_source.mem_nhds hy) fun z hz => e.left_inv hz
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  have hv := DFunLike.congr_fun h3 v
  have hw := DFunLike.congr_fun h3 w
  exact hv.trans ((congrArg (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm (e y)) hvw).trans hw.symm)

/-- Holomorphic coordinates of the compact surface are conformal on the cover. -/
theorem evConformal_coordinate (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    (x : Mt) {G : M → ℂ}
    (hG : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (U.projection x : M))
    (hinj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (U.projection x : M))) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      inner ℝ (evD (fun y : Mt => G (U.projection y : M)) x v)
        (evD (fun y : Mt => G (U.projection y : M)) x w) = c * inner ℝ v w := by
  have hC1 : IsManifold 𝓘(ℂ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
  have hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : Mt => (U.projection y : M)) x :=
    (((U.projection_localBiholomorph x).contMDiffAt).mdifferentiableAt (by simp)).restrictScalars ℝ
  obtain ⟨a, ha, haD⟩ := evD_holomorphic_comp hp hG hinj
  obtain ⟨b, hb, hbD⟩ := evD_holomorphic_comp (G := extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M)) hp
    (mdifferentiableAt_extChartAt (mem_chart_source ℂ _))
    ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).bijective).1
  obtain ⟨s, hs, hsD⟩ := hmetric x
  have ha' : 0 < ‖a‖ ^ 2 := by positivity
  have hb' : 0 < ‖b‖ ^ 2 := by positivity
  refine ⟨‖a‖ ^ 2 / (s * ‖b‖ ^ 2), by positivity, fun v w => ?_⟩
  have h1 : inner ℝ v w = s * inner ℝ
      (evD (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x v)
      (evD (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x w) :=
    hsD v w
  rw [h1, haD, haD, hbD, hbD, evInner_mul, evInner_mul]
  field_simp

theorem evConformalOnPunctureDisks (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w)) : U.IsConformalOnPunctureDisks := by
  intro j x hx
  obtain ⟨h1, h2⟩ := evBiholChart_deriv
    (e := A.surface.coordinate j) ⟨A.surface.holomorphic j, A.surface.inverse_holomorphic j⟩ hx.1
  obtain ⟨c, hc, h⟩ := evConformal_coordinate U hmetric x h1 h2
  refine ⟨c, hc, fun v => ?_⟩
  exact (real_inner_self_eq_norm_sq _).symm.trans (h v v)

variable [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]

/-- **Constant distance.** Two harmonic sections of logarithmic energy growth are at constant
distance. -/
theorem evDist_const (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
      Isometry (fun x : Mt => γ • x))
    {h k : PuncturedSurfaceSection U} (hh : h ∈ U.harmonicSections) (hk : k ∈ U.harmonicSections)
    (x y : Mt) : dist (h.toFun x) (k.toFun x) = dist (h.toFun y) (k.toFun y) := by
  obtain ⟨c, hm, g, hloc⟩ := evExists_baseStructure U hdeck
  obtain ⟨D, -, hD⟩ := PuncturedSurfaceSection.distanceOnBase_eq_const h k hloc
    (evConformalOnPunctureDisks U hmetric) hh.1 hk.1 hh.2 hk.2
  have key : ∀ z : Mt, dist (h.toFun z) (k.toFun z) = D := by
    intro z
    rw [← hD (U.projection z)]
    refine (Function.FactorsThrough.extend_apply (f := U.projection)
      (g := fun x => dist (h.toFun x) (k.toFun x)) (fun a b hab => ?_) (fun _ => 0) z).symm
    obtain ⟨γ, hγ⟩ := U.quotientCover.apply_eq_iff_mem_orbit.1 hab
    replace hγ : γ • b = a := hγ
    subst hγ
    simp only [h.equivariant, k.equivariant, (A.rho γ).dist_eq]
  rw [key x, key y]

end EvConformal

section EvBounded
open Set Filter
open scoped ENNReal Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  (U : PuncturedSurfaceCover A Mt)
  (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
    ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
      let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
      inner ℝ v w = s * inner ℝ (D v) (D w))
  (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
    Isometry (fun x : Mt => γ • x))


include hmetric hdeck in
/-- Harmonic sections of logarithmic growth all have the same energy on every set. -/
theorem evEnergy_eq {h k : PuncturedSurfaceSection U} (hh : h ∈ U.harmonicSections)
    (hk : k ∈ U.harmonicSections) (B : Set Mt) :
    ksEnergy 𝓘(ℝ, ℂ) h.locallyFiniteEnergy B = ksEnergy 𝓘(ℝ, ℂ) k.locallyFiniteEnergy B := by
  obtain ⟨c, hm, g, hloc⟩ := evExists_baseStructure U hdeck
  obtain ⟨_, hD⟩ := PuncturedSurfaceSection.geodesicInterpolation_pullbackTensor_eq h k hloc
    (evConformalOnPunctureDisks U hmetric) hh.1 hk.1 hh.2 hk.2 (s := 0) ⟨le_rfl, zero_le_one⟩
  unfold ksEnergy
  refine MeasureTheory.lintegral_congr_ae (MeasureTheory.ae_restrict_of_ae ?_)
  filter_upwards [hD] with x hx
  rw [hx.2.2.2]

include hmetric hdeck in
theorem evLocal_bound (x : Mt) : ∀ᶠ y in 𝓝 x, ∃ C : ℝ, ∀ h ∈ U.harmonicSections,
    dist (h.toFun x) (h.toFun y) ≤ C := by
  have hlc : LocallyCompactSpace Mt := ChartedSpace.locallyCompactSpace ℂ Mt
  rcases (U.harmonicSections).eq_empty_or_nonempty with hempty | ⟨h₀, hh₀⟩
  · exact Eventually.of_forall fun y => ⟨0, fun h hh => by simp [hempty] at hh⟩
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨ε, hε, hεK⟩ := EMetric.mem_nhds_iff.1 hKx
  obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr : 0 < r := by exact_mod_cast hr0
  have hsub : Metric.eball x (r : ℝ≥0∞) ⊆ K := (Metric.eball_subset_eball hrε.le).trans hεK
  have hc : IsCompact (closure (Metric.eball x (r : ℝ≥0∞))) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  obtain ⟨L, hL⟩ := ksHarmonic_lipschitzOnWith_halfBall 𝓘(ℝ, ℂ) x r hr hc
    (ksEnergy 𝓘(ℝ, ℂ) h₀.locallyFiniteEnergy (Metric.eball x (r : ℝ≥0∞)))
  have hr2 : (0 : ℝ≥0∞) < (r : ℝ≥0∞) / 2 := by
    simpa using hr.ne'
  filter_upwards [Metric.eball_mem_nhds x hr2] with y hy
  refine ⟨(L * (r / 2) : NNReal), fun h hh => ?_⟩
  have hlip := hL hh.1 (subset_univ _) (evEnergy_eq U hmetric hdeck hh hh₀ _)
  have h1 := hlip (Metric.mem_eball_self hr2) hy
  rw [← coe_nndist, NNReal.coe_le_coe, ← ENNReal.coe_le_coe, ← edist_nndist]
  refine h1.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_div two_ne_zero, edist_comm]
  gcongr
  exact (Metric.mem_eball.1 hy).le

include hmetric hdeck in
theorem evGlobal_bound (x y : Mt) : ∃ C : ℝ, ∀ h ∈ U.harmonicSections,
    dist (h.toFun x) (h.toFun y) ≤ C := by
  have hopen : IsOpen {y : Mt | ∃ C : ℝ, ∀ h ∈ U.harmonicSections,
      dist (h.toFun x) (h.toFun y) ≤ C} := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨C, hC⟩
    filter_upwards [evLocal_bound U hmetric hdeck y] with z hz
    obtain ⟨C', hC'⟩ := hz
    exact ⟨C + C', fun h hh => (dist_triangle _ _ _).trans (add_le_add (hC h hh) (hC' h hh))⟩
  have hclosed : IsClosed {y : Mt | ∃ C : ℝ, ∀ h ∈ U.harmonicSections,
      dist (h.toFun x) (h.toFun y) ≤ C} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [evLocal_bound U hmetric hdeck y] with z hz
    rintro ⟨C, hC⟩
    obtain ⟨C', hC'⟩ := hz
    exact hy ⟨C + C', fun h hh => (dist_triangle _ (h.toFun z) _).trans
      (add_le_add (hC h hh) ((dist_comm _ _).trans_le (hC' h hh)))⟩
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, 0, fun h _ => by simp⟩
  exact huniv.symm.subset (mem_univ y)

include hmetric hdeck in
theorem evBounded (x : Mt) :
    Bornology.IsBounded {z : Z | ∃ h ∈ U.harmonicSections, h.toFun x = z} := by
  have hbase : Bornology.IsBounded
      {z : Z | ∃ h ∈ U.harmonicSections, h.toFun U.baseLift = z} := by
    choose C hC using fun γ : FundamentalGroup A.surface.carrier A.basepoint =>
      evGlobal_bound U hmetric hdeck (γ • (U.baseLift : Mt)) U.baseLift
    let c : NNReal := A.generators.sup fun γ => (C γ).toNNReal
    refine (A.proper c).subset ?_
    rintro z ⟨h, hh, rfl⟩
    simp only [mem_ofPred_eq, generatorDisplacement, NNReal.coe_le_coe]
    refine Finset.sup_mono_fun fun γ _ => ?_
    rw [← h.equivariant, ← NNReal.coe_le_coe, coe_nndist]
    exact (hC γ h hh).trans (Real.le_coe_toNNReal _)
  rw [Metric.isBounded_iff] at hbase ⊢
  obtain ⟨C, hC⟩ := hbase
  refine ⟨C, ?_⟩
  rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
  rw [evDist_const U hmetric hdeck hh hk x U.baseLift]
  exact hC ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩

end EvBounded

section EvGrowth
open Set Filter
open scoped ENNReal Topology

/-- Sublogarithmic growth only depends on the bounded distance class. -/
theorem evSublogarithmic_of_dist_le {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} (f h : DiskSection 1 I) {C : ℝ}
    (hC : ∀ x, dist (f.toFun x) (h.toFun x) ≤ C) (hh : h.HasSublogarithmicGrowth) :
    f.HasSublogarithmicGrowth := by
  obtain ⟨P, hP⟩ := hh
  refine ⟨P, ?_⟩
  unfold DiskSection.IsSublogarithmicAt at hP ⊢
  have hconst : (fun _ : diskHalfCylinder 1 => C) =o[comap (fun x : diskHalfCylinder 1 => x.1.re)
      atTop ⊓ 𝓟 (diskSector 1)] (fun x : diskHalfCylinder 1 => x.1.re) := by
    refine Asymptotics.isLittleO_const_left.2 (Or.inr ?_)
    exact tendsto_norm_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)
  refine (Asymptotics.isBigO_of_le _ fun x => ?_).trans_isLittleO (hconst.add hP)
  have h1 := dist_triangle (f.toFun x) (h.toFun x) P
  have h2 := hC x
  have h3 : 0 ≤ dist (f.toFun x) P := dist_nonneg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3]
  exact (h1.trans (by linarith)).trans (le_abs_self _)

end EvGrowth

section EvConvex
open Set Filter
open scoped ENNReal Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  (U : PuncturedSurfaceCover A Mt)
  (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
    ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
      let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
      inner ℝ v w = s * inner ℝ (D v) (D w))
  (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
    Isometry (fun x : Mt => γ • x))

include hmetric in
/-- A harmonic section at bounded distance from one of logarithmic energy growth has logarithmic
energy growth. -/
theorem evMem_of_dist_le {f h : PuncturedSurfaceSection U}
    (hf : IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ f.toFun) (hh : h ∈ U.harmonicSections) {C : ℝ}
    (hC : ∀ x, dist (f.toFun x) (h.toFun x) ≤ C) : f ∈ U.harmonicSections := by
  have hconf := evConformalOnPunctureDisks U hmetric
  refine ⟨hf, (f.hasLogarithmicEnergyGrowth_iff_hasSublogarithmicGrowth hconf hf).2 ?_⟩
  have h1 := (h.hasLogarithmicEnergyGrowth_iff_hasSublogarithmicGrowth hconf hh.1).1 hh.2
  exact fun j => evSublogarithmic_of_dist_le _ _ (fun x => hC (U.diskLift j x)) (h1 j)

include hmetric hdeck in
theorem evInterpolation_mem {h k : PuncturedSurfaceSection U} (hh : h ∈ U.harmonicSections)
    (hk : k ∈ U.harmonicSections) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h.geodesicInterpolation k hs ∈ U.harmonicSections := by
  obtain ⟨c, hm, g, hloc⟩ := evExists_baseStructure U hdeck
  have hharm := PuncturedSurfaceSection.isHarmonicSection_geodesicInterpolation h k hloc
    (evConformalOnPunctureDisks U hmetric) hh.1 hk.1 hh.2 hk.2 hs
  refine evMem_of_dist_le U hmetric hharm hh
    (C := dist (h.toFun U.baseLift) (k.toFun U.baseLift)) fun x => ?_
  have hgeo := isGeodesicSegment_catZeroGeodesic (h.toFun x) (k.toFun x)
  have h1 := hgeo.dist_eq s hs 0 ⟨le_rfl, zero_le_one⟩
  rw [hgeo.source, sub_zero, abs_of_nonneg hs.1,
    evDist_const U hmetric hdeck hh hk x U.baseLift] at h1
  exact h1.le.trans (mul_le_of_le_one_left dist_nonneg hs.2)

include hmetric hdeck in
theorem evConvex (x : Mt) :
    Metric.IsGeodesicallyConvex {z : Z | ∃ h ∈ U.harmonicSections, h.toFun x = z} := by
  rintro γ _ _ hγ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩ t ht
  exact ⟨_, evInterpolation_mem U hmetric hdeck hh hk ht, (hγ.eq_catZeroGeodesic ht).symm⟩

end EvConvex

section EvHalfPlane
open Set Filter
open scoped ENNReal Topology

/-- The open right half plane. -/
def evHalf : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | 0 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩

/-- The Cayley parametrization of the disk of radius `r` about `c` by the right half plane. -/
def evCayley (c : ℂ) (r : ℝ) (z : ℂ) : ℂ := c + r * ((z - 1) / (z + 1))

/-- The retraction of the plane onto the closed right half plane. -/
def evClip (z : ℂ) : ℂ := ⟨max 0 z.re, z.im⟩

theorem evClip_continuous : Continuous evClip := by
  have h : evClip = fun z : ℂ => ((max 0 z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [evClip]
  rw [h]
  fun_prop

theorem evClip_re (z : ℂ) : 0 ≤ (evClip z).re := le_max_left _ _

theorem evClip_eq {z : ℂ} (hz : 0 < z.re) : evClip z = z := by
  apply Complex.ext <;> simp [evClip, hz.le]

theorem evAdd_one_ne {z : ℂ} (hz : 0 ≤ z.re) : z + 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp at h1
  linarith

theorem evCayley_mem (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 ≤ z.re) :
    evCayley c r z ∈ Metric.closedBall c r := by
  have h1 : z + 1 ≠ 0 := evAdd_one_ne hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h2 : ‖z - 1‖ ≤ ‖z + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have h3 : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ h2 (norm_nonneg _)
  calc ‖evCayley c r z - c‖ = r * ‖(z - 1) / (z + 1)‖ := by
        rw [evCayley, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr]
    _ ≤ r := mul_le_of_le_one_right hr.le h3

theorem evCayley_one (c : ℂ) (r : ℝ) : evCayley c r 1 = c := by simp [evCayley]

theorem evCayley_hasDerivAt (c : ℂ) (r : ℝ) {z : ℂ} (hz : z + 1 ≠ 0) :
    HasDerivAt (evCayley c r) (r * (2 / (z + 1) ^ 2)) z := by
  have h1 : HasDerivAt (fun w : ℂ => (w - 1) / (w + 1))
      ((1 * (z + 1) - (z - 1) * 1) / (z + 1) ^ 2) z :=
    ((hasDerivAt_id z).sub_const 1).div ((hasDerivAt_id z).add_const 1) hz
  have h2 := (h1.const_mul (r : ℂ)).const_add c
  have h3 : (r : ℂ) * (2 / (z + 1) ^ 2) =
      r * ((1 * (z + 1) - (z - 1) * 1) / (z + 1) ^ 2) := by
    congr 2; ring
  rw [h3]
  exact h2

theorem evCayley_injOn (c : ℂ) {r : ℝ} (hr : 0 < r) : InjOn (evCayley c r) {z | 0 ≤ z.re} := by
  intro z hz w hw h
  have hz1 := evAdd_one_ne hz
  have hw1 := evAdd_one_ne hw
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : (z - 1) / (z + 1) = (w - 1) / (w + 1) := by
    have h2 := add_left_cancel h
    exact mul_left_cancel₀ hr' h2
  rw [div_eq_div_iff hz1 hw1] at h1
  linear_combination (1 / 2 : ℂ) * h1

theorem evCayley_continuousOn (c : ℂ) (r : ℝ) : ContinuousOn (evCayley c r) {z | 0 ≤ z.re} :=
  fun _ hz => (evCayley_hasDerivAt c r (evAdd_one_ne hz)).continuousAt.continuousWithinAt

theorem evCayley_localDiffeo (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (evCayley c r) z := by
  have hz1 := evAdd_one_ne hz.le
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha : (r : ℂ) * (2 / (z + 1) ^ 2) ≠ 0 := by
    refine mul_ne_zero hr' (div_ne_zero two_ne_zero (pow_ne_zero _ hz1))
  have hC : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (evCayley c r) z := by
    refine TauCeti.isLocalDiffeomorphAt_of_fderiv_eq (t := {z : ℂ | 0 < z.re})
      (e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ ha)) ?_ evHalf.isOpen hz le_rfl ?_
    · refine DifferentiableOn.contDiffOn (fun w hw => ?_) evHalf.isOpen
      exact (evCayley_hasDerivAt c r
        (evAdd_one_ne (le_of_lt hw))).differentiableAt.differentiableWithinAt
    · rw [(evCayley_hasDerivAt c r hz1).hasFDerivAt.fderiv]
      ext
      simp
  exact hC.restrictScalars ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]

/-- Every point of the cover is the centre of a conformal parametrization by a half plane which
extends continuously to the whole plane. -/
theorem evExists_halfPlaneChart (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w)) (x₀ : Mt) :
    ∃ Φ Ψ : ℂ → Mt, LgConformalOn Φ evHalf ∧ Φ 1 = x₀ ∧ Continuous Ψ ∧ ∀ z ∈ evHalf, Ψ z = Φ z := by
  have hC1 : IsManifold 𝓘(ℂ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
  have hR1 : IsManifold 𝓘(ℝ, ℂ) 1 M := IsManifold.restrictScalars ℝ hC1
  let p : Mt → M := fun y => (U.projection y : M)
  let κ : OpenPartialHomeomorph M ℂ := chartAt ℂ (p x₀)
  let e : OpenPartialHomeomorph Mt ℂ := (U.localDiffeo x₀).toOpenPartialHomeomorph ≫ₕ κ
  have hes : ∀ y ∈ e.source, y ∈ (U.localDiffeo x₀).source ∧ p y ∈ κ.source ∧ e y = κ (p y) := by
    intro y hy
    have h1 : y ∈ (U.localDiffeo x₀).source := by
      have h0 : y ∈ (U.localDiffeo x₀).toOpenPartialHomeomorph.source := hy.1
      rwa [PartialDiffeomorph.toOpenPartialHomeomorph_source] at h0
    have h2 : (U.localDiffeo x₀) y = p y := U.localDiffeo_eq x₀ h1
    refine ⟨h1, ?_, ?_⟩
    · have h3 : (U.localDiffeo x₀) y ∈ κ.source := hy.2
      rwa [h2] at h3
    · change κ ((U.localDiffeo x₀) y) = κ (p y)
      rw [h2]
  have hx₀ : x₀ ∈ e.source := by
    refine ⟨?_, ?_⟩
    · change x₀ ∈ (U.localDiffeo x₀).toOpenPartialHomeomorph.source
      rw [PartialDiffeomorph.toOpenPartialHomeomorph_source]; exact U.mem_localDiffeo_source x₀
    · change (U.localDiffeo x₀) x₀ ∈ κ.source
      rw [U.localDiffeo_eq x₀ (U.mem_localDiffeo_source x₀)]
      exact mem_chart_source ℂ _
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (e.map_source hx₀))
  set c := e x₀ with hc
  have hmem : ∀ z : ℂ, 0 ≤ z.re → evCayley c r z ∈ e.target := fun z hz =>
    hrsub (evCayley_mem c hr hz)
  have hκp : ∀ z : ℂ, 0 ≤ z.re → κ (p (e.symm (evCayley c r z))) = evCayley c r z := by
    intro z hz
    rw [← (hes _ (e.map_target (hmem z hz))).2.2, e.right_inv (hmem z hz)]
  have hcont : ContinuousOn (e.symm ∘ evCayley c r) {z : ℂ | 0 ≤ z.re} :=
    e.symm.continuousOn.comp (evCayley_continuousOn c r) fun z hz => hmem z hz
  have hcontAt : ∀ z : ℂ, 0 < z.re → ContinuousAt (e.symm ∘ evCayley c r) z := fun z hz =>
    hcont.continuousAt (mem_of_superset (evHalf.isOpen.mem_nhds hz)
      fun w (hw : 0 < w.re) => hw.le)
  have hkloc : ∀ y ∈ e.source, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => κ (p y)) y := by
    intro y hy
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 p y :=
      ((U.projection_localBiholomorph y).restrictScalars ℝ).of_le le_top
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (extChartAt 𝓘(ℝ, ℂ) (p x₀)) (p y) :=
      TauCeti.isLocalDiffeomorphAt_extChartAt (by rw [extChartAt_source]; exact (hes y hy).2.1)
        (by
          rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) (p x₀)).interior_eq]
          exact (extChartAt 𝓘(ℝ, ℂ) (p x₀)).map_source
            (by rw [extChartAt_source]; exact (hes y hy).2.1))
    exact h1.comp (hg := h2)
  have hloc : ∀ z ∈ evHalf, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
      (e.symm ∘ evCayley c r) z := by
    intro z hz
    have hz' : 0 < z.re := hz
    have hyz : e.symm (evCayley c r z) ∈ e.source := e.map_target (hmem z hz'.le)
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
        ((fun y => κ (p y)) ∘ (e.symm ∘ evCayley c r)) z :=
      lgLocalDiffeo_congr (evCayley_localDiffeo c hr hz')
        (eventually_of_mem (evHalf.isOpen.mem_nhds hz) fun w (hw : 0 < w.re) => hκp w hw.le)
    exact h2.of_comp_left (hkloc _ hyz) (hcontAt z hz')
  refine ⟨e.symm ∘ evCayley c r, e.symm ∘ evCayley c r ∘ evClip, ⟨?_, hloc, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    have hz' : 0 ≤ z.re := le_of_lt hz
    have hw' : 0 ≤ w.re := le_of_lt hw
    refine evCayley_injOn c hr hz' hw' ?_
    rw [← hκp z hz', ← hκp w hw']
    exact congrArg (fun y => κ (p y)) hzw
  · have key : ∀ z ∈ evHalf, ∃ lam : ℝ, 0 < lam ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
        (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z w) : ℝ) = lam * inner ℝ v w := by
      intro z hz
      have hz' : 0 < z.re := hz
      have hyz : e.symm (evCayley c r z) ∈ e.source := e.map_target (hmem z hz'.le)
      obtain ⟨hG1, hG2⟩ := evBiholChart_deriv (isKSBiholChart_chartAt (p x₀)) (hes _ hyz).2.1
      obtain ⟨cy, hcy, hcyD⟩ := evConformal_coordinate U hmetric _ hG1 hG2
      set a : ℂ := r * (2 / (z + 1) ^ 2) with ha
      have ha0 : a ≠ 0 := by
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        exact mul_ne_zero hr' (div_ne_zero two_ne_zero (pow_ne_zero _ (evAdd_one_ne hz'.le)))
      have hchain : ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
          evD (fun y => κ (p y)) (e.symm (evCayley c r z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z v) = a * (show ℂ from v) := by
        intro v
        have h1 := mfderiv_comp z (I' := 𝓘(ℝ, ℂ))
          ((hkloc _ hyz).contMDiffAt.mdifferentiableAt one_ne_zero)
          ((hloc z hz).contMDiffAt.mdifferentiableAt one_ne_zero)
        have h2 : ((fun y => κ (p y)) ∘ (e.symm ∘ evCayley c r)) =ᶠ[𝓝 z] evCayley c r :=
          eventually_of_mem (evHalf.isOpen.mem_nhds hz) fun w (hw : 0 < w.re) => hκp w hw.le
        have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (evCayley c r) z _ :=
          ((evCayley_hasDerivAt c r (evAdd_one_ne hz'.le)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
        rw [h2.mfderiv_eq, h3.mfderiv] at h1
        have h4 := DFunLike.congr_fun h1 v
        refine h4.symm.trans ?_
        change (show ℂ from v) * a = _
        exact mul_comm _ _
      refine ⟨‖a‖ ^ 2 / cy, by positivity, fun v w => ?_⟩
      have h5 := hcyD (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z w)
      rw [hchain, hchain, evInner_mul] at h5
      have h6 : ‖a‖ ^ 2 * inner ℝ v w = cy *
          inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm ∘ evCayley c r) z w) := h5
      rw [div_mul_eq_mul_div, eq_div_iff hcy.ne', mul_comm _ cy]
      exact h6.symm
    choose! lam hlam using key
    exact ⟨lam, hlam⟩
  · change e.symm (evCayley c r 1) = x₀
    rw [evCayley_one, hc, e.left_inv hx₀]
  · refine continuousOn_univ.1 ?_
    exact hcont.comp evClip_continuous.continuousOn fun z _ => evClip_re z
  · intro z hz
    change e.symm (evCayley c r (evClip z)) = e.symm (evCayley c r z)
    rw [evClip_eq hz]

end EvHalfPlane

section EvLimit
open Set Filter
open scoped ENNReal Topology

variable {X : Type*} [EMetricSpace X] [ChartedSpace ℂ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) X] [IsManifold 𝓘(ℝ, ℂ) 1 X]
  [IsContinuousRiemannianBundle ℂ (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

/-- A map which is harmonic in half plane coordinates is harmonic near the centre. -/
theorem evHarmonic_transfer {Φ Ψ : ℂ → X} (h : LgConformalOn Φ evHalf) (hΨ : Continuous Ψ)
    (hΨΦ : ∀ z ∈ evHalf, Ψ z = Φ z) {u : X → Z}
    (hF : IsKSHarmonicOn 𝓘(ℝ, ℂ) (evHalf : Set ℂ) (u ∘ Ψ))
    (hfin : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set X) u) :
    ∃ B : Set X, IsOpen B ∧ Φ 1 ∈ B ∧ IsCompact (closure B) ∧ closure B ⊆ univ ∧
      ∀ (w : X → Z) (hw : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set X) w),
        (∃ K : Set X, IsCompact K ∧ K ⊆ B ∧ Set.EqOn w u Kᶜ) →
          ksEnergy 𝓘(ℝ, ℂ) hfin B ≤ ksEnergy 𝓘(ℝ, ℂ) hw B := by
  classical
  obtain ⟨-, hFfin, hFmin⟩ := hF
  have h1 : (1 : ℂ) ∈ (evHalf : Set ℂ) := by
    change (0 : ℝ) < (1 : ℂ).re
    simp
  obtain ⟨B, hBo, h1B, hBc, hBS, hmin⟩ := hFmin 1 h1
  have hBS' : B ⊆ evHalf := subset_closure.trans hBS
  have hSo : IsOpen (Φ '' (evHalf : Set ℂ)) := h.isOpen_image evHalf.isOpen subset_rfl
  have hcl : closure (Φ '' B) ⊆ Ψ '' closure B := by
    refine closure_minimal ?_ (hBc.image hΨ).isClosed
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, subset_closure hz, hΨΦ z (hBS' hz)⟩
  refine ⟨Φ '' B, h.isOpen_image hBo hBS', ⟨1, h1B, rfl⟩,
    (hBc.image hΨ).of_isClosed_subset isClosed_closure hcl, subset_univ _, ?_⟩
  rintro w hw ⟨K, hK, hKB, hKeq⟩
  -- the competitor in the half plane
  let W : ℂ → Z := fun z => if z ∈ evHalf then w (Φ z) else u (Ψ z)
  have hWΦ : ∀ z ∈ evHalf, W z = w (Φ z) := fun z hz => ite_eq_left hz
  have hW : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (evHalf : Set ℂ) W :=
    h.pull hWΦ (HasLocallyFiniteKSEnergy.restrict 𝓘(ℝ, ℂ) hw hSo (subset_univ _))
  have hKmem : ∀ z ∈ evHalf, Φ z ∈ K → z ∈ B := by
    intro z hz hzK
    obtain ⟨b, hb, hbz⟩ := hKB hzK
    rwa [← h.inj (hBS' hb) hz hbz]
  have hle := hmin W hW ⟨closure B ∩ Ψ ⁻¹' K, hBc.inter_right (hK.isClosed.preimage hΨ), ?_, ?_⟩
  · obtain ⟨hg1, he1⟩ := h.push (u := u ∘ Ψ) (g := u) (fun z hz => congrArg u (hΨΦ z hz)) hFfin
    obtain ⟨hg2, he2⟩ := h.push hWΦ hW
    rw [he1 B hBS', he2 B hBS',
      lgEnergy_congr_open hfin hSo (subset_univ _) hg1 (fun _ _ => rfl) (image_mono hBS'),
      lgEnergy_congr_open hw hSo (subset_univ _) hg2 (fun _ _ => rfl) (image_mono hBS')] at hle
    exact hle
  · rintro z ⟨hz, hzK⟩
    refine hKmem z (hBS hz) ?_
    rw [← hΨΦ z (hBS hz)]
    exact hzK
  · intro z hz
    by_cases hzS : z ∈ evHalf
    · rw [hWΦ z hzS, Function.comp_apply, hΨΦ z hzS]
      refine hKeq fun hzK => hz ⟨subset_closure (hKmem z hzS hzK), ?_⟩
      rw [mem_preimage, hΨΦ z hzS]
      exact hzK
    · exact ite_eq_right hzS

/-- **Uniform limits of harmonic maps are harmonic** on a surface covered by conformal half plane
charts. -/
theorem evHarmonic_limit
    (hpar : ∀ x₀ : X, ∃ Φ Ψ : ℂ → X, LgConformalOn Φ evHalf ∧ Φ 1 = x₀ ∧ Continuous Ψ ∧
      ∀ z ∈ evHalf, Ψ z = Φ z)
    {f : ℕ → X → Z} {u : X → Z} (hf : ∀ j, IsKSHarmonicOn 𝓘(ℝ, ℂ) univ (f j))
    (hu : Continuous u) (hconv : TendstoUniformly f u atTop) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) univ u := by
  choose Φ Ψ hΦ hΦ1 hΨ hΨΦ using hpar
  have hF : ∀ x, IsKSHarmonicOn 𝓘(ℝ, ℂ) (evHalf : Set ℂ) (u ∘ Ψ x) := by
    intro x
    have hfj : ∀ j, IsKSHarmonicOn 𝓘(ℝ, ℂ) (evHalf : Set ℂ) (f j ∘ Ψ x) := fun j =>
      (hΦ x).harmonic (hf j) ((hf j).1.comp (hΨ x)) fun z hz => congrArg (f j) (hΨΦ x z hz)
    have h := diskExhaustion_harmonicLimit (family := fun T => f ⌊T⌋₊ ∘ Ψ x)
      (hu.comp (hΨ x)) (fun T _ => diskExhaustion_harmonicRestrict (hfj _)
        (isOpen_Ioo.preimage Complex.continuous_re) fun z hz => hz.1) (fun B => ?_)
    · exact h
    · intro V hV
      filter_upwards [tendsto_nat_floor_atTop.eventually (hconv V hV)] with T hT z _
      exact hT (Ψ x z)
  have h1 : (1 : ℂ) ∈ (evHalf : Set ℂ) := by
    change (0 : ℝ) < (1 : ℂ).re
    simp
  have hcov : (univ : Set X) = ⋃ x : X, Φ x '' (evHalf : Set ℂ) := by
    symm
    rw [eq_univ_iff_forall]
    exact fun x => mem_iUnion.2 ⟨x, 1, h1, hΦ1 x⟩
  have hfin : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set X) u :=
    hasLocallyFiniteKSEnergy_of_openCover 𝓘(ℝ, ℂ) (fun x : X => Φ x '' (evHalf : Set ℂ))
      (fun x => (hΦ x).isOpen_image evHalf.isOpen subset_rfl) hcov fun x =>
      ((hΦ x).push (u := u ∘ Ψ x) (g := u) (fun z hz => congrArg u (hΨΦ x z hz))
        (hF x).2.choose).choose
  refine ⟨hu, hfin, fun x _ => ?_⟩
  have h := evHarmonic_transfer (hΦ x) (hΨ x) (hΨΦ x) (hF x) hfin
  rwa [hΦ1 x] at h

end EvLimit

section EvClosed
open Set Filter
open scoped ENNReal Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  (U : PuncturedSurfaceCover A Mt)
  (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
    ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
      let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
      inner ℝ v w = s * inner ℝ (D v) (D w))
  (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
    Isometry (fun x : Mt => γ • x))

include hmetric hdeck in
/-- The evaluation image is closed. -/
theorem evClosed (x : Mt) :
    IsClosed {z : Z | ∃ h ∈ U.harmonicSections, h.toFun x = z} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨a, ha, haz⟩ := mem_closure_iff_seq_limit.1 hz
  choose h hh hha using ha
  have hdist : ∀ i j y, dist ((h i).toFun y) ((h j).toFun y) = dist (a i) (a j) := fun i j y => by
    rw [← hha i, ← hha j]
    exact evDist_const U hmetric hdeck (hh i) (hh j) y x
  have hcau : ∀ y, ∃ b, Tendsto (fun j => (h j).toFun y) atTop (𝓝 b) := by
    intro y
    refine cauchySeq_tendsto_of_complete ?_
    have hc := haz.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun i hi j hj => by rw [hdist]; exact hN i hi j hj⟩
  choose u hu using hcau
  have hdu : ∀ j y, dist ((h j).toFun y) (u y) = dist (a j) z := fun j y =>
    tendsto_nhds_unique (((tendsto_const_nhds (x := (h j).toFun y)).dist (hu y)).congr
      fun i => hdist j i y) (tendsto_const_nhds.dist haz)
  have hunif : TendstoUniformly (fun j => (h j).toFun) u atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 : Tendsto (fun j => dist (a j) z) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 haz
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with j hj y
    rw [dist_comm, hdu]
    exact hj
  have hucont : Continuous u :=
    hunif.continuous (Eventually.of_forall fun j => (hh j).1.1).frequently
  have hequiv : ∀ γ y, u (γ • y) = A.rho γ (u y) := fun γ y =>
    tendsto_nhds_unique (hu (γ • y)) ((((A.rho γ).continuous.tendsto (u y)).comp (hu y)).congr
      fun j => ((h j).equivariant γ y).symm)
  have hharm : IsKSHarmonicOn 𝓘(ℝ, ℂ) univ u :=
    evHarmonic_limit (evExists_halfPlaneChart U hmetric) (fun j => (hh j).1) hucont hunif
  let f : PuncturedSurfaceSection U := ⟨u, hequiv, hharm.2.choose⟩
  refine ⟨f, evMem_of_dist_le U hmetric hharm (hh 0) (C := dist (a 0) z) fun y => ?_, ?_⟩
  · rw [dist_comm]
    exact (hdu 0 y).le
  · exact tendsto_nhds_unique (hu x) (haz.congr fun j => (hha j).symm)

end EvClosed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  (U : PuncturedSurfaceCover A Mt)

/-- Evaluation written in the coordinate of a chosen lift of the base point. -/
def PuncturedSurfaceCover.harmonicEvaluationAtLift {p : A.surface.carrier}
    (e : U.projection ⁻¹' {p}) (h : ↥U.harmonicSections) : Z :=
  h.val.toFun e.val

theorem PuncturedSurfaceCover.harmonicEvaluation_compatible (p : A.surface.carrier)
    (h : ↥U.harmonicSections) :
    ∀ (γ : FundamentalGroup A.surface.carrier A.basepoint) (x y : U.projection ⁻¹' {p}),
      y.val = γ • x.val →
      U.harmonicEvaluationAtLift y h =
        A.deckRepresentation U.quotientCover U.baseLift γ (U.harmonicEvaluationAtLift x h) := by
  intro γ x y hxy
  have h1 := (PuncturedSurfaceCover.harmonicSections_harmonic_equivariant h.property).2 γ x.val
  rw [← hxy] at h1
  exact h1

/-- Evaluation in the flat-bundle fiber. -/
def PuncturedSurfaceCover.harmonicEvaluation (p : A.surface.carrier)
    (h : ↥U.harmonicSections) : U.Fiber p :=
  ⟨fun e => U.harmonicEvaluationAtLift e h, U.harmonicEvaluation_compatible p h⟩

/-- The metric on the fiber, transferred from the target in a lift coordinate. -/
@[instance_reducible] noncomputable def PuncturedSurfaceCover.fiberMetric {p : A.surface.carrier}
    (e : U.projection ⁻¹' {p}) : MetricSpace (U.Fiber p) :=
  MetricSpace.induced (U.fiberEquiv e) (U.fiberEquiv e).injective inferInstance

-- The upstairs metric represents a lifted metric in the surface's conformal class.
variable (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
    ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
      let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
      inner ℝ v w = s * inner ℝ (D v) (D w))
  (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
    Isometry (fun x : Mt => γ • x))

include hmetric hdeck in
theorem PuncturedSurfaceCover.harmonicEvaluationAtLift_injective :
    Function.Injective (U.harmonicEvaluationAtLift U.baseLift) := by
  rintro ⟨h, hh⟩ ⟨k, hk⟩ hhk
  replace hhk : h.toFun U.baseLift = k.toFun U.baseLift := hhk
  have hfun : h.toFun = k.toFun := by
    funext x
    rw [← dist_eq_zero, evDist_const U hmetric hdeck hh hk x U.baseLift, hhk, dist_self]
  have hsec : h = k := by
    cases h
    cases k
    cases hfun
    rfl
  exact Subtype.ext hsec

/-- The evaluation metric, using the distinguished base lift to define it. -/
@[instance_reducible] noncomputable def PuncturedSurfaceCover.harmonicSectionMetric :
    MetricSpace (↥U.harmonicSections) :=
  MetricSpace.induced (U.harmonicEvaluationAtLift U.baseLift)
    (U.harmonicEvaluationAtLift_injective hmetric hdeck) inferInstance

/-- The distance can be computed at any base point and in any lift coordinate. -/
theorem PuncturedSurfaceCover.harmonicSectionMetric_dist {p : A.surface.carrier}
    (e : U.projection ⁻¹' {p}) (h k : ↥U.harmonicSections) :
    letI := U.harmonicSectionMetric hmetric hdeck
    dist h k = dist (U.harmonicEvaluationAtLift e h) (U.harmonicEvaluationAtLift e k) := by
  exact evDist_const U hmetric hdeck h.property k.property U.baseLift e.val

theorem PuncturedSurfaceCover.isometry_harmonicEvaluation {p : A.surface.carrier}
    (e : U.projection ⁻¹' {p}) :
    letI := U.harmonicSectionMetric hmetric hdeck
    letI := U.fiberMetric e
    Isometry (U.harmonicEvaluation p) := by
  let _ := U.harmonicSectionMetric hmetric hdeck
  let _ := U.fiberMetric e
  exact Isometry.of_dist_eq fun h k => (U.harmonicSectionMetric_dist hmetric hdeck e h k).symm

theorem PuncturedSurfaceCover.tendsto_harmonicSections_iff {ι : Type*}
    (l : Filter ι) (f : ι → ↥U.harmonicSections) (h : ↥U.harmonicSections) :
    letI := U.harmonicSectionMetric hmetric hdeck
    Filter.Tendsto f l (𝓝 h) ↔
      TendstoLocallyUniformly (fun i => (f i).val.toFun) h.val.toFun l := by
  let _ := U.harmonicSectionMetric hmetric hdeck
  have hd : ∀ i (x : Mt), dist ((f i).val.toFun x) (h.val.toFun x) = dist (f i) h := fun i x =>
    evDist_const U hmetric hdeck (f i).property h.property x U.baseLift
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro hlim
    refine TendstoUniformly.tendstoLocallyUniformly ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi x
    rw [dist_comm, hd]
    exact hi
  · intro hlim
    have h1 := tendsto_iff_dist_tendsto_zero.1 
      ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (Set.mem_univ (U.baseLift : Mt)))
    exact h1.congr fun i => hd i _

variable [Nonempty Z]

/- The evaluation image, in the identification of the fiber with `Z` at `e`. -/
include hmetric hdeck in
theorem PuncturedSurfaceCover.harmonicEvaluation_range {p : A.surface.carrier}
    (e : U.projection ⁻¹' {p}) :
    let C := Set.range (U.harmonicEvaluationAtLift e)
    C.Nonempty ∧ Bornology.IsBounded C ∧ IsClosed C ∧ Metric.IsGeodesicallyConvex C := by
  have hC : Set.range (U.harmonicEvaluationAtLift e) =
      {z : Z | ∃ h ∈ U.harmonicSections, h.toFun e.val = z} := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.val, h.property, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  intro C
  have hCeq : C = {z : Z | ∃ h ∈ U.harmonicSections, h.toFun e.val = z} := hC
  rw [hCeq]
  refine ⟨?_, evBounded U hmetric hdeck e.val, evClosed U hmetric hdeck e.val,
    evConvex U hmetric hdeck e.val⟩
  obtain ⟨u, hu, hlog⟩ := exists_harmonicSection_curve (U := U) hmetric hdeck
  exact ⟨u.toFun e.val, u, ⟨hu, hlog⟩, rfl⟩

theorem PuncturedSurfaceCover.harmonicSections_bounded_complete_catZero :
    letI := U.harmonicSectionMetric hmetric hdeck
    Bornology.IsBounded (Set.univ : Set (↥U.harmonicSections)) ∧
      CompleteSpace (↥U.harmonicSections) ∧ IsCATZeroSpace (↥U.harmonicSections) := by
  let _ := U.harmonicSectionMetric hmetric hdeck
  have hiso : Isometry (U.harmonicEvaluationAtLift U.baseLift) :=
    Isometry.of_dist_eq fun h k => rfl
  obtain ⟨-, hbdd, hclosed, hconv⟩ := U.harmonicEvaluation_range hmetric hdeck U.baseLift
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff] at hbdd ⊢
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun h _ k _ => hC ⟨h, rfl⟩ ⟨k, rfl⟩⟩
  · rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
    exact hclosed.isComplete
  · have hgeo : IsGeodesicSpace (↥U.harmonicSections) := by
      refine ⟨fun h k => ?_⟩
      have hseg := isGeodesicSegment_catZeroGeodesic (U.harmonicEvaluationAtLift U.baseLift h)
        (U.harmonicEvaluationAtLift U.baseLift k)
      have hmem : ∀ t : ℝ, ∃ g : ↥U.harmonicSections, U.harmonicEvaluationAtLift U.baseLift g =
          catZeroGeodesic (U.harmonicEvaluationAtLift U.baseLift h)
            (U.harmonicEvaluationAtLift U.baseLift k) (Set.projIcc (0 : ℝ) 1 zero_le_one t) :=
        fun t => hconv hseg ⟨h, rfl⟩ ⟨k, rfl⟩ _ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
      choose g hg using hmem
      refine ⟨g, hiso.injective ?_, hiso.injective ?_, fun s hs t ht => ?_⟩
      · rw [hg, Set.projIcc_left]
        exact hseg.source
      · rw [hg, Set.projIcc_right]
        exact hseg.target
      · rw [← hiso.dist_eq, hg, hg, Set.projIcc_of_mem zero_le_one hs,
          Set.projIcc_of_mem zero_le_one ht, hseg.dist_eq s hs t ht, hiso.dist_eq]
    exact IsCATZeroSpace.of_isometry hiso