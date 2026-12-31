-- lemma_compatible_family: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_compatible_family_2e8dd8ff) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti WeilPetersson UniformSpace MulOpposite
open scoped Manifold Bundle

attribute [local instance] wpCompletion_isCATZeroSpace

/-- If two families agree eventually along an ultrafilter after isometric identification of
their ambient spaces with `Z` and an isometry `φ` of `Z`, then `φ` carries the minimizer of the
second limit of squared distances to the unique minimizer of the first. -/
theorem ultrafilterMinimizer_transport {ι Z F₁ F₂ : Type*} [MetricSpace Z] [MetricSpace F₁]
    [MetricSpace F₂] (𝒰 : Ultrafilter ι) (e₁ : F₁ ≃ Z) (he₁ : Isometry e₁) (e₂ : F₂ ≃ Z)
    (he₂ : Isometry e₂) (φ : Z ≃ᵢ Z) (u₁ : ι → F₁) (u₂ : ι → F₂)
    (hu : ∀ᶠ i in (𝒰 : Filter ι), e₁ (u₁ i) = φ (e₂ (u₂ i)))
    (G₁ : F₁ → ℝ) (G₂ : F₂ → ℝ)
    (ht₁ : ∀ z, Filter.Tendsto (fun i => dist z (u₁ i) ^ 2) (𝒰 : Filter ι) (nhds (G₁ z)))
    (ht₂ : ∀ z, Filter.Tendsto (fun i => dist z (u₂ i) ^ 2) (𝒰 : Filter ι) (nhds (G₂ z)))
    (m₁ : F₁) (m₂ : F₂) (huniq : ∀ z, (∀ w, G₁ z ≤ G₁ w) → z = m₁)
    (hmin : ∀ z, G₂ m₂ ≤ G₂ z) :
    e₁ m₁ = φ (e₂ m₂) := by
  have hG : ∀ w : F₂, G₁ (e₁.symm (φ (e₂ w))) = G₂ w := by
    intro w
    refine tendsto_nhds_unique (ht₁ _) ((ht₂ w).congr' ?_)
    filter_upwards [hu] with i hi
    rw [← he₁.dist_eq, e₁.apply_symm_apply, hi, φ.isometry.dist_eq, he₂.dist_eq]
  have key : e₁.symm (φ (e₂ m₂)) = m₁ := by
    refine huniq _ fun w => ?_
    have hw : e₁.symm (φ (e₂ (e₂.symm (φ.symm (e₁ w))))) = w := by simp
    rw [hG, ← hw, hG]
    exact hmin _
  rw [← key, e₁.apply_symm_apply]

section
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    {b : M} {g : ℕ} [Fact (2 ≤ g)] {r : FundamentalGroup M b →* MappingClassGroup g}
    {R W : CurveIndex Q → Type*} {n : CurveIndex Q → ℕ}
    [(c : CurveIndex Q) → TopologicalSpace (R c)] [(c : CurveIndex Q) → T2Space (R c)]
    [(c : CurveIndex Q) → CompactSpace (R c)] [(c : CurveIndex Q) → ConnectedSpace (R c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (R c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℂ, ℂ)) ⊤ (R c)]
    [(c : CurveIndex Q) → EMetricSpace (W c)] [(c : CurveIndex Q) → SimplyConnectedSpace (W c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (W c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℝ, ℂ)) 1 (W c)]
    [(c : CurveIndex Q) → MeasurableSpace (W c)] [(c : CurveIndex Q) → BorelSpace (W c)]
    [(c : CurveIndex Q) → SecondCountableTopology (W c)]
    [(c : CurveIndex Q) → RiemannianBundle (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsContinuousRiemannianBundle ℂ
      (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsRiemannianManifold (𝓘(ℝ, ℂ)) (W c)]
    {A : (c : CurveIndex Q) → PuncturedSurfaceRepresentation (R c)
      (Completion (TeichmullerSpace g)) (n c)}
    [(c : CurveIndex Q) → MulAction (FundamentalGroup (A c).surface.carrier (A c).basepoint) (W c)]
    (D : (c : CurveIndex Q) → CurveHarmonicModel Q c.val ((mcgCompletionAction g).comp r) (A c))
    (U : (c : CurveIndex Q) → PuncturedSurfaceCover (A c) (W c))
    {V : Type*} [TopologicalSpace V] {q : V → M}
    [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
    {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
    [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
    (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
    [PrincipalBundle (FundamentalGroup M b) P]
    (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V)
    (heP : ∀ a, q (eP a) = a.proj)
    (L : (c : CurveIndex Q) → ContinuousMap (W c) V)
    (hL : ∀ c z, q (L c z) = ((D c).identify ((U c).projection z) : M))

/-- The ambient value of a curve section is the class of its lift coordinate in a frame which
does not depend on the section. -/
theorem curveAmbientHarmonicValue_exists_frame (c : CurveIndex Q) (x : c.val)
    (z : (U c).projection ⁻¹' {(D c).identify.symm x}) :
    let ρ := (mcgCompletionAction g).comp r
    letI := pullbackCoverRepresentationAction ρ
    letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
      ⟨continuous_prod_of_discrete_left.mpr (fun γ => (ρ γ).isometry.continuous)⟩
    ∃ p : P x.val, ∀ h : CurveHarmonicSections (D c) (U c),
      curveAmbientHarmonicValue D U hneP eP heP L hL c h x z =
        AssociatedBundle.mk (FundamentalGroup M b) p
          ((U c).fiberEquiv z (curveHarmonicEvaluation (D c) (U c) x h)) := by
  intro ρ
  letI := pullbackCoverRepresentationAction ρ
  letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
    ⟨continuous_prod_of_discrete_left.mpr (fun γ => (ρ γ).isometry.continuous)⟩
  letI := hneP
  exact ⟨_, fun h => AssociatedBundle.pullbackEquiv_mk (G := FundamentalGroup M b) (P := P)
    (F := Completion (TeichmullerSpace g)) (subvarietyInclusion c.val) x _ _⟩

end

/-- The ultrafilter-selected harmonic sections agree in the ambient fiber at every
point of intersection of two curves in the family. -/
theorem curveUltrafilterSection_compatible
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    {b : M} {g : ℕ} [Fact (2 ≤ g)] {r : FundamentalGroup M b →* MappingClassGroup g}
    {R W : CurveIndex Q → Type*} {n : CurveIndex Q → ℕ}
    [(c : CurveIndex Q) → TopologicalSpace (R c)] [(c : CurveIndex Q) → T2Space (R c)]
    [(c : CurveIndex Q) → CompactSpace (R c)] [(c : CurveIndex Q) → ConnectedSpace (R c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (R c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℂ, ℂ)) ⊤ (R c)]
    [(c : CurveIndex Q) → EMetricSpace (W c)] [(c : CurveIndex Q) → SimplyConnectedSpace (W c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (W c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℝ, ℂ)) 1 (W c)]
    [(c : CurveIndex Q) → MeasurableSpace (W c)] [(c : CurveIndex Q) → BorelSpace (W c)]
    [(c : CurveIndex Q) → SecondCountableTopology (W c)]
    [(c : CurveIndex Q) → RiemannianBundle (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsContinuousRiemannianBundle ℂ
      (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsRiemannianManifold (𝓘(ℝ, ℂ)) (W c)]
    {A : (c : CurveIndex Q) → PuncturedSurfaceRepresentation (R c)
      (Completion (TeichmullerSpace g)) (n c)}
    [(c : CurveIndex Q) → MulAction (FundamentalGroup (A c).surface.carrier (A c).basepoint) (W c)]
    (D : (c : CurveIndex Q) → CurveHarmonicModel Q c.val ((mcgCompletionAction g).comp r) (A c))
    (U : (c : CurveIndex Q) → PuncturedSurfaceCover (A c) (W c))
    (hmetric : ∀ (c : CurveIndex Q) (x : W c), ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let d := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : W c => extChartAt (𝓘(ℂ, ℂ)) ((U c).projection x : R c)
            ((U c).projection y : R c)) x
        inner ℝ v w = s * inner ℝ (d v) (d w))
    (hdeck : ∀ (c : CurveIndex Q)
      (γ : FundamentalGroup (A c).surface.carrier (A c).basepoint),
      Isometry (fun x : W c => γ • x))
    {V : Type*} [TopologicalSpace V] {q : V → M}
    [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
    {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
    [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
    (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
    [PrincipalBundle (FundamentalGroup M b) P]
    (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V)
    (heP : ∀ a, q (eP a) = a.proj)
    (L : (c : CurveIndex Q) → ContinuousMap (W c) V)
    (hL : ∀ c z, q (L c z) = ((D c).identify ((U c).projection z) : M))
    [SimplyConnectedSpace V] [MulAction (FundamentalGroup M b) V]
    (hq : IsQuotientCoveringMap q (FundamentalGroup M b)) (v : q ⁻¹' {b})
    (hend : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
    (haP : ∀ x (a : P x) (γ : FundamentalGroup M b),
      eP ⟨x, op γ • a⟩ = γ⁻¹ • eP ⟨x, a⟩)
    (Λ : Finset (FundamentalGroup M b)) (hΛ : Subgroup.closure (Λ : Set (FundamentalGroup M b)) = ⊤)
    (hproper : IsProperNPCRepresentation ((mcgCompletionAction g).comp r) Λ hΛ)
    (hbase : ∀ c, L c (U c).baseLift.val =
      (hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (D c).basePath.symm) v : V))
    (c d : CurveIndex Q) (x : M) (hc : x ∈ c.val) (hd : x ∈ d.val)
    (zc : (U c).projection ⁻¹' {(D c).identify.symm ⟨x, hc⟩})
    (zd : (U d).projection ⁻¹' {(D d).identify.symm ⟨x, hd⟩}) :
    let h := curveUltrafilterSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase
    curveAmbientHarmonicValue D U hneP eP heP L hL c (h c) ⟨x, hc⟩ zc =
      curveAmbientHarmonicValue D U hneP eP heP L hL d (h d) ⟨x, hd⟩ zd := by
  intro h
  let ρ := (mcgCompletionAction g).comp r
  letI := pullbackCoverRepresentationAction ρ
  letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
    ⟨continuous_prod_of_discrete_left.mpr (fun γ => (ρ γ).isometry.continuous)⟩
  obtain ⟨pc, hpc⟩ := curveAmbientHarmonicValue_exists_frame D U hneP eP heP L hL c ⟨x, hc⟩ zc
  obtain ⟨pd, hpd⟩ := curveAmbientHarmonicValue_exists_frame D U hneP eP heP L hL d ⟨x, hd⟩ zd
  let 𝒰 := curveFinsetUltrafilter (CurveIndex Q)
  let hs := fun (s : Finset (CurveIndex Q)) (c : CurveIndex Q) =>
    curveCompatibleFamily D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase s c
  -- the finite families agree at `x` as soon as they contain both curves
  have hev : ∀ᶠ s in (𝒰 : Filter (Finset (CurveIndex Q))),
      curveAmbientHarmonicValue D U hneP eP heP L hL c (hs s c) ⟨x, hc⟩ zc =
        curveAmbientHarmonicValue D U hneP eP heP L hL d (hs s d) ⟨x, hd⟩ zd := by
    classical
    filter_upwards [curveFinsetUltrafilter_tail (CurveIndex Q) {c, d}] with s hsub
    have hcs : c ∈ s := hsub (by simp)
    have hds : d ∈ s := hsub (by simp)
    have hc' : hs s c = (curveFinset_compatible D U hmetric hdeck hneP eP heP L hL hq v Λ hΛ s
        hend haP hproper hbase).val ⟨c, hcs⟩ := dite_eq_left hcs
    have hd' : hs s d = (curveFinset_compatible D U hmetric hdeck hneP eP heP L hL hq v Λ hΛ s
        hend haP hproper hbase).val ⟨d, hds⟩ := dite_eq_left hds
    rw [hc', hd']
    exact (curveFinset_compatible D U hmetric hdeck hneP eP heP L hL hq v Λ hΛ s
      hend haP hproper hbase).property ⟨c, hcs⟩ ⟨d, hds⟩ x hc hd zc zd
  -- the fiberwise minimizing properties of the two selected sections
  have Hc := (curveHarmonic_ultrafilter_minimizer (D c) (U c) (hmetric c) (hdeck c) 𝒰
    (fun s => hs s c)).2.choose_spec.2.2 ⟨x, hc⟩ zc
  have Hd := (curveHarmonic_ultrafilter_minimizer (D d) (U d) (hmetric d) (hdeck d) 𝒰
    (fun s => hs s d)).2.choose_spec.2.2 ⟨x, hd⟩ zd
  rw [hpc, hpd, AssociatedBundle.mk_eq_mk_iff]
  letI := (U c).fiberMetric zc
  letI := (U d).fiberMetric zd
  exact ultrafilterMinimizer_transport 𝒰 ((U c).fiberEquiv zc) (fun _ _ => rfl)
    ((U d).fiberEquiv zd) (fun _ _ => rfl)
    (ρ (PrincipalBundle.division (FundamentalGroup M b) pc pd))
    (fun s => curveHarmonicEvaluation (D c) (U c) ⟨x, hc⟩ (hs s c))
    (fun s => curveHarmonicEvaluation (D d) (U d) ⟨x, hd⟩ (hs s d))
    (hev.mono fun s hs' => by
      rw [hpc, hpd, AssociatedBundle.mk_eq_mk_iff] at hs'
      exact hs')
    _ _ Hc.1 Hd.1 _ _ Hc.2.2 Hd.2.1