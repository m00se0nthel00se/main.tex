-- definition_prose_8e73408c32: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_8e73408c32_5896b896) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti WeilPetersson UniformSpace MulOpposite Filter
open scoped Manifold Bundle Topology Classical

/-- The ultrafilter on finite subfamilies extending the inclusion-tail filter. -/
noncomputable def curveFinsetUltrafilter (ι : Type*) : Ultrafilter (Finset ι) :=
  Ultrafilter.of (atTop : Filter (Finset ι))

theorem curveFinsetUltrafilter_eq (ι : Type*) :
    curveFinsetUltrafilter ι = Ultrafilter.of (atTop : Filter (Finset ι)) := rfl

theorem curveFinsetUltrafilter_tail (ι : Type*) (s : Finset ι) :
    {t : Finset ι | s ⊆ t} ∈ (curveFinsetUltrafilter ι : Filter (Finset ι)) := by
  rw [curveFinsetUltrafilter_eq]
  exact Ultrafilter.of_le (atTop : Filter (Finset ι)) (eventually_ge_atTop s)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
  {b : M} {g : ℕ} [Fact (2 ≤ g)] {r : FundamentalGroup M b →* MappingClassGroup g}

attribute [local instance] wpCompletion_isCATZeroSpace
abbrev CurveIndex (Q : SmoothQuasiProjectiveStructure E M) :=
  {C : Set M // C ∈ piOneSurjectiveCurves Q}

variable {R W : CurveIndex Q → Type*} {n : CurveIndex Q → ℕ}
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

variable {V : Type*} [TopologicalSpace V] {q : V → M}
  [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
  {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
  [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
  (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
  [PrincipalBundle (FundamentalGroup M b) P]
  (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V)
  (heP : ∀ a, q (eP a) = a.proj)
  (L : (c : CurveIndex Q) → ContinuousMap (W c) V)
  (hL : ∀ c z, q (L c z) = ((D c).identify ((U c).projection z) : M))

/-- The curve-section evaluation transported to the ambient flat-bundle fiber. -/
noncomputable def curveAmbientHarmonicValue (c : CurveIndex Q)
    (h : CurveHarmonicSections (D c) (U c)) (x : c.val)
    (z : (U c).projection ⁻¹' {(D c).identify.symm x}) :
    let ρ := (mcgCompletionAction g).comp r
    letI := pullbackCoverRepresentationAction ρ
    letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
      ⟨continuous_prod_of_discrete_left.mpr (fun γ => (ρ γ).isometry.continuous)⟩
    AssociatedBundle (FundamentalGroup M b) P (Completion (TeichmullerSpace g)) x.val := by
  let ρ := (mcgCompletionAction g).comp r
  letI := pullbackCoverRepresentationAction ρ
  letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
    ⟨continuous_prod_of_discrete_left.mpr (fun γ => (ρ γ).isometry.continuous)⟩
  letI := hneP
  let frame := fun z : W c => pullbackCoverFrameMap
    (fun y : W c => ((D c).identify ((U c).projection y) : M))
    (Q := fun _ : W c => Unit) (G := Unit)
    (fun a => eP.symm (L c a.proj))
    (fun a => (heP (eP.symm (L c a.proj))).symm.trans (by simpa using hL c a.proj)) z ()
  let p : P (x : M) := (congrArg Subtype.val ((D c).identify.apply_symm_apply x ▸
    congrArg (D c).identify z.property)) ▸ frame z.val
  exact AssociatedBundle.pullbackEquiv (G := FundamentalGroup M b) (P := P)
    (F := Completion (TeichmullerSpace g)) (subvarietyInclusion c.val) x
    (AssociatedBundle.mk (FundamentalGroup M b)
      (P := (subvarietyInclusion c.val : c.val → M) *ᵖ P) p
      ((U c).fiberEquiv z (curveHarmonicEvaluation (D c) (U c) x h)))

variable [SimplyConnectedSpace V] [MulAction (FundamentalGroup M b) V]
  (hq : IsQuotientCoveringMap q (FundamentalGroup M b)) (v : q ⁻¹' {b})
  (hend : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
  (haP : ∀ x (a : P x) (γ : FundamentalGroup M b),
    eP ⟨x, op γ • a⟩ = γ⁻¹ • eP ⟨x, a⟩)
  (Λ : Finset (FundamentalGroup M b)) (hΛ : Subgroup.closure (Λ : Set (FundamentalGroup M b)) = ⊤)
  (hproper : IsProperNPCRepresentation ((mcgCompletionAction g).comp r) Λ hΛ)
  (hbase : ∀ c, L c (U c).baseLift.val =
    (hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (D c).basePath.symm) v : V))

include hmetric hdeck in
/-- The finite compatibility lemma reindexed along `s.equivFin`. -/
noncomputable def curveFinset_compatible (s : Finset (CurveIndex Q))
    (hend' : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
    (haP' : ∀ x (a : P x) (γ : FundamentalGroup M b),
      eP ⟨x, op γ • a⟩ = γ⁻¹ • eP ⟨x, a⟩)
    (hp : IsProperNPCRepresentation ((mcgCompletionAction g).comp r) Λ hΛ)
    (hb : ∀ c, L c (U c).baseLift.val =
      (hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (D c).basePath.symm) v : V)) :
    {hs : (c : ↥s) → CurveHarmonicSections (D c.val) (U c.val) //
      ∀ (c d : ↥s) (x : M) (hc : x ∈ c.val.val) (hd : x ∈ d.val.val)
        (zc : (U c.val).projection ⁻¹' {(D c.val).identify.symm ⟨x, hc⟩})
        (zd : (U d.val).projection ⁻¹' {(D d.val).identify.symm ⟨x, hd⟩}),
        curveAmbientHarmonicValue D U hneP eP heP L hL c.val (hs c) ⟨x, hc⟩ zc =
          curveAmbientHarmonicValue D U hneP eP heP L hL d.val (hs d) ⟨x, hd⟩ zd} := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let k : Fin s.card → CurveIndex Q := fun i => (e i).val
  have H := exists_compatible_curveHarmonicSections Q r hq v hend' hneP eP heP haP'
    Λ hΛ (fun i => (k i).val) (R := fun i => R (k i)) (W := fun i => W (k i))
    (n := fun i => n (k i)) hp (fun i => A (k i)) (fun i => D (k i)) (fun i => U (k i))
    (fun i => hmetric (k i)) (fun i => hdeck (k i)) (fun i => L (k i))
    (fun i => hL (k i)) (fun i => hb (k i))
  let hs := H.choose
  have hhs := H.choose_spec
  let T := Equiv.piCongrLeft (fun c : ↥s => CurveHarmonicSections (D c.val) (U c.val)) e
  refine ⟨T hs, ?_⟩
  intro c d
  obtain ⟨i, rfl⟩ := e.surjective c
  obtain ⟨j, rfl⟩ := e.surjective d
  intro x hc hd zc zd
  have ht (i : Fin s.card) : T hs (e i) = hs i := by
    exact (Equiv.piCongrLeft_symm_apply _ e (T hs) i).symm.trans
      (congrFun (T.symm_apply_apply hs) i)
  rw [ht i, ht j]
  exact hhs i j x hc hd zc zd

/-- Choose compatible sections on the finite subfamily and extend the choice arbitrarily. -/
noncomputable def curveCompatibleFamily (s : Finset (CurveIndex Q)) (c : CurveIndex Q) :
    CurveHarmonicSections (D c) (U c) :=
  haveI : Nonempty (Completion (TeichmullerSpace g)) :=
    ⟨Completion.coe' ((teichmuller_contractible g (Fact.out : 2 ≤ g)).some.symm 0)⟩
  if hc : c ∈ s then
    (curveFinset_compatible D U hmetric hdeck hneP eP heP L hL hq v Λ hΛ s
      hend haP hproper hbase).val ⟨c, hc⟩
  else
    Classical.choice (curveHarmonicSections_nonempty_bounded_complete_catZero
      (D c) (U c) (hmetric c) (hdeck c)).1

/-- The squared-distance objective for the chosen net of curve sections. -/
noncomputable def curveUltrafilterObjective (c : CurveIndex Q)
    (h : CurveHarmonicSections (D c) (U c)) : ℝ :=
  letI := curveHarmonicSectionMetric (D c) (U c) (hmetric c) (hdeck c)
  ultrafilterSquaredDistance (curveFinsetUltrafilter (CurveIndex Q))
    (fun s => curveCompatibleFamily D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase s c) h

theorem curveUltrafilterObjective_tendsto (c : CurveIndex Q)
    (h : CurveHarmonicSections (D c) (U c)) :
    letI := curveHarmonicSectionMetric (D c) (U c) (hmetric c) (hdeck c)
    Filter.Tendsto
      (fun s => dist h (curveCompatibleFamily D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase s c) ^ 2)
      (curveFinsetUltrafilter (CurveIndex Q) : Filter (Finset (CurveIndex Q)))
      (𝓝 (curveUltrafilterObjective D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase c h)) :=
  (curveHarmonic_ultrafilter_minimizer (D c) (U c) (hmetric c) (hdeck c)
    (curveFinsetUltrafilter (CurveIndex Q))
    (fun s => curveCompatibleFamily D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase s c)).1 h

/-- On each curve, minimize the ultrafilter limit of squared distances to the chosen sections. -/
noncomputable def curveUltrafilterSection (c : CurveIndex Q) :
    CurveHarmonicSections (D c) (U c) :=
  (curveHarmonic_ultrafilter_minimizer (D c) (U c) (hmetric c) (hdeck c)
    (curveFinsetUltrafilter (CurveIndex Q))
    (fun s => curveCompatibleFamily D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase s c)).2.choose

theorem curveUltrafilterSection_eq (c : CurveIndex Q) :
    curveUltrafilterSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase c =
      (curveHarmonic_ultrafilter_minimizer (D c) (U c) (hmetric c) (hdeck c)
        (curveFinsetUltrafilter (CurveIndex Q))
        (fun s => curveCompatibleFamily D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase s c)).2.choose := rfl