-- lemma_prose_083b0547b6: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_083b0547b6_0c101c72) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold Topology

/-- The ultrafilter limit of the squared distances to a family, whenever the
pushforward filter converges. -/
noncomputable def ultrafilterSquaredDistance {ι X : Type*} [MetricSpace X]
    (𝒰 : Ultrafilter ι) (f : ι → X) (z : X) : ℝ :=
  Filter.lim (Filter.map (fun i => dist z (f i) ^ 2) (𝒰 : Filter ι))

/-- A real family with values in a compact interval converges along an ultrafilter
to the limit of its pushforward. -/
theorem ufMinimizer_tendsto_lim_of_mem_Icc {ι : Type*} (𝒰 : Ultrafilter ι) (g : ι → ℝ)
    (a b : ℝ) (hg : ∀ i, g i ∈ Set.Icc a b) :
    Filter.Tendsto g (𝒰 : Filter ι) (𝓝 (Filter.lim (Filter.map g (𝒰 : Filter ι)))) := by
  obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    (Ultrafilter.map g 𝒰) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.Eventually.of_forall hg))
  rw [Ultrafilter.coe_map] at hc
  exact le_nhds_lim ⟨c, hc⟩

/-- For a family with bounded range, the squared distances converge along the
ultrafilter to `ultrafilterSquaredDistance`. -/
theorem ufMinimizer_tendsto {ι X : Type*} [MetricSpace X] (𝒰 : Ultrafilter ι) (f : ι → X)
    (hf : Bornology.IsBounded (Set.range f)) (z : X) :
    Filter.Tendsto (fun i => dist z (f i) ^ 2) (𝒰 : Filter ι)
      (𝓝 (ultrafilterSquaredDistance 𝒰 f z)) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall z).1 hf
  refine ufMinimizer_tendsto_lim_of_mem_Icc 𝒰 _ 0 (r ^ 2) (fun i => ⟨sq_nonneg _, ?_⟩)
  have h1 : dist (f i) z ≤ r := hr (Set.mem_range_self i)
  rw [dist_comm] at h1
  exact pow_le_pow_left₀ dist_nonneg h1 2

/-- A continuous nonnegative function on a complete metric space satisfying a
uniform midpoint (strong convexity) inequality has a unique minimizer. -/
theorem ufMinimizer_exists_unique_min {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (Φ : X → ℝ) (hΦc : Continuous Φ) (hΦb : ∀ x, 0 ≤ Φ x)
    (hmid : ∀ x y, ∃ m, Φ m ≤ (Φ x + Φ y) / 2 - dist x y ^ 2 / 4) :
    ∃ x₀, (∀ y, Φ x₀ ≤ Φ y) ∧ ∀ x, (∀ y, Φ x ≤ Φ y) → x = x₀ := by
  set m := ⨅ x, Φ x with hm_def
  have hbdd : BddBelow (Set.range Φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hΦb x⟩
  have hm_le : ∀ x, m ≤ Φ x := fun x => ciInf_le hbdd x
  have hchoose : ∀ n : ℕ, ∃ x, Φ x < m + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right m (by positivity))
  choose u hu using hchoose
  have hkey : ∀ x y, dist x y ^ 2 ≤ 2 * (Φ x - m) + 2 * (Φ y - m) := by
    intro x y
    obtain ⟨p, hp⟩ := hmid x y
    have := hm_le p
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun j hj k hk => ?_⟩
    have hN1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hj' : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hj 1)
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hk 1)
    have h1 := hkey (u j) (u k)
    have h2 := hu j
    have h3 := hu k
    have hNε : 4 / ((N:ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ hN1]
      have h4 : 4 / ε ^ 2 < (N:ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h4
      linarith
    have hd2 : dist (u j) (u k) ^ 2 < ε ^ 2 := by
      have h5 : 4 / ((N:ℝ) + 1) = 2 * (1 / ((N:ℝ)+1)) + 2 * (1 / ((N:ℝ)+1)) := by ring
      linarith
    have h6 := dist_nonneg (x := u j) (y := u k)
    nlinarith
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim1 : Filter.Tendsto (fun n => Φ (u n)) Filter.atTop (𝓝 (Φ x₀)) :=
    (hΦc.tendsto x₀).comp hx₀
  have hlim2 : Filter.Tendsto (fun n => Φ (u n)) Filter.atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => hm_le (u n)) (fun n => (hu n).le)
    simpa using (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hx₀m : Φ x₀ = m := tendsto_nhds_unique hlim1 hlim2
  refine ⟨x₀, fun y => hx₀m ▸ hm_le y, fun x hx => ?_⟩
  have h1 := hkey x x₀
  have h2 := hx x₀
  rw [hx₀m] at h1 h2
  have h3 : dist x x₀ ^ 2 ≤ 0 := by linarith [hm_le x]
  have h4 : dist x x₀ = 0 := by nlinarith [dist_nonneg (x := x) (y := x₀)]
  exact dist_eq_zero.1 h4

/-- In a complete CAT(0) space, the squared-distance ultralimit of a bounded family
converges everywhere and has a unique minimizer. -/
theorem ufMinimizer_main {ι H : Type*} [MetricSpace H] [CompleteSpace H] [IsCATZeroSpace H]
    (𝒰 : Ultrafilter ι) (f : ι → H) (hf : Bornology.IsBounded (Set.range f)) :
    (∀ h, Filter.Tendsto (fun i => dist h (f i) ^ 2) (𝒰 : Filter ι)
      (𝓝 (ultrafilterSquaredDistance 𝒰 f h))) ∧
    ∃ hstar : H, (∀ h, ultrafilterSquaredDistance 𝒰 f hstar ≤ ultrafilterSquaredDistance 𝒰 f h) ∧
      (∀ h, (∀ k, ultrafilterSquaredDistance 𝒰 f h ≤ ultrafilterSquaredDistance 𝒰 f k) →
        h = hstar) := by
  set F := ultrafilterSquaredDistance 𝒰 f with hF
  have hT : ∀ h, Filter.Tendsto (fun i => dist h (f i) ^ 2) (𝒰 : Filter ι) (𝓝 (F h)) :=
    fun h => ufMinimizer_tendsto 𝒰 f hf h
  refine ⟨hT, ?_⟩
  have : Nonempty ι := Filter.nonempty_of_neBot (𝒰 : Filter ι)
  have : Nonempty H := ⟨f (Classical.arbitrary ι)⟩
  have hF0 : ∀ h, 0 ≤ F h := fun h => ge_of_tendsto' (hT h) (fun i => sq_nonneg _)
  have hTs : ∀ h, Filter.Tendsto (fun i => dist h (f i)) (𝒰 : Filter ι)
      (𝓝 (Real.sqrt (F h))) := by
    intro h
    have := (Real.continuous_sqrt.tendsto (F h)).comp (hT h)
    refine this.congr (fun i => ?_)
    simp [Function.comp, Real.sqrt_sq dist_nonneg]
  have hLip : LipschitzWith 1 (fun h => Real.sqrt (F h)) := by
    refine LipschitzWith.of_le_add (fun h h' => ?_)
    exact le_of_tendsto_of_tendsto' (hTs h) ((hTs h').add_const (dist h h')) (fun i => by
      have := dist_triangle h h' (f i)
      linarith)
  have hFc : Continuous F := by
    have : F = fun h => Real.sqrt (F h) ^ 2 := funext (fun h => (Real.sq_sqrt (hF0 h)).symm)
    rw [this]
    exact hLip.continuous.pow 2
  have hmid : ∀ x y, ∃ m, F m ≤ (F x + F y) / 2 - dist x y ^ 2 / 4 := by
    intro x y
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    have ht : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hx : dist x (γ (1/2)) = dist x y / 2 := by rw [hγ.dist_source_apply ht]; ring
    have hy : dist (γ (1/2)) y = dist x y / 2 := by rw [hγ.dist_apply_target ht]; ring
    refine ⟨γ (1/2), ?_⟩
    refine le_of_tendsto_of_tendsto' (hT _) ((((hT x).add (hT y)).div_const 2).sub_const _)
      (fun i => ?_)
    have := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx hy (f i)
    rw [dist_comm (f i) (γ (1/2)), dist_comm (f i) x, dist_comm (f i) y] at this
    exact this
  obtain ⟨x₀, h1, h2⟩ := ufMinimizer_exists_unique_min F hFc hF0 hmid
  exact ⟨x₀, h1, h2⟩

/-- Transfer of the minimizer through an isometric evaluation whose image, in an
isometric coordinate `φ` into a complete CAT(0) space, is closed and geodesically
convex: nearest-point projection onto the image decreases the ultralimit. -/
theorem ufMinimizer_fiber {ι H Y Z : Type*} [MetricSpace H] [MetricSpace Y] [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z]
    (𝒰 : Ultrafilter ι) (f : ι → H) (hf : Bornology.IsBounded (Set.range f))
    (ev : H → Y) (hev : Isometry ev) (φ : Y → Z) (hφ : Isometry φ)
    (hK : IsClosed (Set.range (φ ∘ ev)))
    (hKc : Metric.IsGeodesicallyConvex (Set.range (φ ∘ ev)))
    (hstar : H)
    (hmin : ∀ h, ultrafilterSquaredDistance 𝒰 f hstar ≤ ultrafilterSquaredDistance 𝒰 f h)
    (huniq : ∀ h, (∀ k, ultrafilterSquaredDistance 𝒰 f h ≤ ultrafilterSquaredDistance 𝒰 f k) →
      h = hstar) :
    let G := ultrafilterSquaredDistance 𝒰 (ev ∘ f)
    (∀ z, Filter.Tendsto (fun i => dist z (ev (f i)) ^ 2) (𝒰 : Filter ι) (𝓝 (G z))) ∧
    (∀ z, G (ev hstar) ≤ G z) ∧
    (∀ z, (∀ w, G z ≤ G w) → z = ev hstar) := by
  intro G
  set F := ultrafilterSquaredDistance 𝒰 f with hF
  have : Nonempty ι := Filter.nonempty_of_neBot (𝒰 : Filter ι)
  have hbG : Bornology.IsBounded (Set.range (ev ∘ f)) := by
    rw [Set.range_comp]
    exact hev.lipschitzWith.isBounded_image hf
  have hTG : ∀ z, Filter.Tendsto (fun i => dist z (ev (f i)) ^ 2) (𝒰 : Filter ι)
      (𝓝 (G z)) :=
    fun z => ufMinimizer_tendsto 𝒰 (ev ∘ f) hbG z
  have hTF : ∀ h, Filter.Tendsto (fun i => dist h (f i) ^ 2) (𝒰 : Filter ι) (𝓝 (F h)) :=
    fun h => ufMinimizer_tendsto 𝒰 f hf h
  have hGF : ∀ h, G (ev h) = F h := by
    intro h
    have := hTG (ev h)
    simp only [hev.dist_eq] at this
    exact tendsto_nhds_unique this (hTF h)
  have hKne : (Set.range (φ ∘ ev)).Nonempty :=
    ⟨_, Set.mem_range_self (f (Classical.arbitrary ι))⟩
  have hKcomp : IsComplete (Set.range (φ ∘ ev)) := hK.isComplete
  have hproj : ∀ z, ∃ h, dist z (ev h) ^ 2 + F h ≤ G z := by
    intro z
    obtain ⟨h, hh⟩ := Metric.catZeroProj_mem hKne hKcomp hKc (φ z)
    refine ⟨h, ?_⟩
    refine le_of_tendsto_of_tendsto' ((hTF h).const_add _) (hTG z) (fun i => ?_)
    have := Metric.dist_catZeroProj_sq_add_dist_sq_le hKne hKcomp hKc (φ z)
      (Set.mem_range_self (f i))
    rw [← hh] at this
    simp only [Function.comp_apply, hφ.dist_eq, hev.dist_eq] at this
    exact this
  refine ⟨hTG, ?_, ?_⟩
  · intro z
    obtain ⟨h, hh⟩ := hproj z
    rw [hGF]
    have := hmin h
    nlinarith [sq_nonneg (dist z (ev h))]
  · intro z hz
    obtain ⟨h, hh⟩ := hproj z
    have h1 : G z ≤ G (ev h) := hz (ev h)
    rw [hGF] at h1
    have h2 : dist z (ev h) ^ 2 ≤ 0 := by linarith
    have h3 : dist z (ev h) = 0 := by nlinarith [dist_nonneg (x := z) (y := ev h)]
    have hzeq : z = ev h := dist_eq_zero.1 h3
    have hhmin : ∀ k, F h ≤ F k := by
      intro k
      have := hz (ev k)
      rw [hzeq, hGF, hGF] at this
      exact this
    rw [hzeq, huniq h hhmin]

/-- The squared-distance ultralimit has a unique minimizer on the space of
harmonic sections. Its evaluation minimizes the corresponding ultralimit
uniquely on the entire fiber, not only on the evaluation image. -/
theorem curveHarmonic_ultrafilter_minimizer
    {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    {R : Type*} [TopologicalSpace R] [T2Space R] [CompactSpace R]
    [ConnectedSpace R] [ChartedSpace ℂ R] [IsManifold (𝓘(ℂ, ℂ)) ⊤ R]
    {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {C : Set M} {b : M} {B : SmoothQuasiProjectiveStructure E M}
    {ρ : FundamentalGroup M b →* (Z ≃ᵢ Z)}
    {A : PuncturedSurfaceRepresentation R Z n}
    {Rt : Type*} [EMetricSpace Rt] [SimplyConnectedSpace Rt] [ChartedSpace ℂ Rt]
    [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Rt]
    [IsManifold (𝓘(ℝ, ℂ)) 1 Rt] [MeasurableSpace Rt] [BorelSpace Rt]
    [SecondCountableTopology Rt]
    [RiemannianBundle (fun x : Rt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : Rt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsRiemannianManifold (𝓘(ℝ, ℂ)) Rt]
    (D : CurveHarmonicModel B C ρ A) (U : PuncturedSurfaceCover A Rt)
    (hmetric : ∀ x : Rt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let L := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Rt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : R) (U.projection y : R)) x
        inner ℝ v w = s * inner ℝ (L v) (L w))
    (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
      Isometry (fun x : Rt => γ • x))
    {ι : Type*} (𝒰 : Ultrafilter ι) (f : ι → CurveHarmonicSections D U) :
    letI := curveHarmonicSectionMetric D U hmetric hdeck
    let F := ultrafilterSquaredDistance 𝒰 f
    (∀ h, Filter.Tendsto (fun i => dist h (f i) ^ 2) (𝒰 : Filter ι) (𝓝 (F h))) ∧
    ∃ hstar : CurveHarmonicSections D U,
      (∀ h, F hstar ≤ F h) ∧
      (∀ h, (∀ k, F h ≤ F k) → h = hstar) ∧
      ∀ (x : C) (e : U.projection ⁻¹' {D.identify.symm x}),
        letI := U.fiberMetric e
        let ev := curveHarmonicEvaluation D U x
        let G := ultrafilterSquaredDistance 𝒰 (ev ∘ f)
        (∀ z, Filter.Tendsto (fun i => dist z (ev (f i)) ^ 2) (𝒰 : Filter ι) (𝓝 (G z))) ∧
        (∀ z, G (ev hstar) ≤ G z) ∧
        (∀ z, (∀ w, G z ≤ G w) → z = ev hstar) := by
  intro F
  letI inst : MetricSpace (CurveHarmonicSections D U) :=
    curveHarmonicSectionMetric D U hmetric hdeck
  have hne : Nonempty ι := Filter.nonempty_of_neBot (𝒰 : Filter ι)
  have hZ : Nonempty Z := ⟨(f (Classical.arbitrary ι)).val.toFun U.baseLift.val⟩
  have hax := curveHarmonicSections_nonempty_bounded_complete_catZero D U hmetric hdeck
  have hbdd : Bornology.IsBounded (Set.univ : Set (CurveHarmonicSections D U)) := hax.2.1
  have hcomp : CompleteSpace (CurveHarmonicSections D U) := hax.2.2.1
  have hcat : IsCATZeroSpace (CurveHarmonicSections D U) := hax.2.2.2
  have hfb : Bornology.IsBounded (Set.range f) := hbdd.subset (Set.subset_univ _)
  obtain ⟨hT, hstar, hmin, huniq⟩ := ufMinimizer_main 𝒰 f hfb
  refine ⟨hT, hstar, hmin, huniq, ?_⟩
  intro x e ev G
  letI inst' : MetricSpace (U.Fiber (D.identify.symm x)) := U.fiberMetric e
  have hax2 := curveHarmonicEvaluation_isometry_closed_convex D U hmetric hdeck x e
  have hev : Isometry ev := hax2.1
  have hK : IsClosed (Set.range (U.fiberEquiv e ∘ ev)) := hax2.2.1
  have hKc : Metric.IsGeodesicallyConvex (Set.range (U.fiberEquiv e ∘ ev)) := hax2.2.2
  have hφ : Isometry (U.fiberEquiv e) := Isometry.of_dist_eq (fun _ _ => rfl)
  exact ufMinimizer_fiber 𝒰 f hfb ev hev (U.fiberEquiv e) hφ hK hKc hstar hmin huniq