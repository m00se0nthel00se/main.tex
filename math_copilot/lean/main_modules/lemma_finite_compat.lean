-- lemma_finite_compat: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_finite_compat_e1b35970) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti WeilPetersson UniformSpace MulOpposite
open scoped Manifold Bundle

/-- A finite family of the π₁-surjective curves admits logarithmic-growth harmonic
sections agreeing in the ambient flat-bundle fibers. The curve lifts are based
using the base paths in their harmonic models. The covering comparisons and
section correspondence identify the restriction with the associated-bundle
pullback; the conclusion uses its fiber comparison. -/
theorem exists_compatible_curveHarmonicSections
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    [ConnectedSpace M] (Q : SmoothQuasiProjectiveStructure E M)
    {b : M} {g : ℕ} [Fact (2 ≤ g)] (r : FundamentalGroup M b →* MappingClassGroup g)
    {V : Type*} [TopologicalSpace V] [SimplyConnectedSpace V]
    [MulAction (FundamentalGroup M b) V] {q : V → M}
    (hq : IsQuotientCoveringMap q (FundamentalGroup M b)) (v : q ⁻¹' {b})
    (_hend : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
    [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
    {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
    [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
    (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
    [PrincipalBundle (FundamentalGroup M b) P]
    (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V)
    (heP : ∀ a, q (eP a) = a.proj)
    (_haP : ∀ x (a : P x) (γ : FundamentalGroup M b),
      eP ⟨x, op γ • a⟩ = γ⁻¹ • eP ⟨x, a⟩)
    (Λ : Finset (FundamentalGroup M b)) (hΛ : Subgroup.closure (Λ : Set (FundamentalGroup M b)) = ⊤)
    {m : ℕ} (C : Fin m → Set M)
    {R W : Fin m → Type*} {n : Fin m → ℕ}
    [(i : Fin m) → TopologicalSpace (R i)] [(i : Fin m) → T2Space (R i)]
    [(i : Fin m) → CompactSpace (R i)] [(i : Fin m) → ConnectedSpace (R i)]
    [(i : Fin m) → ChartedSpace ℂ (R i)] [(i : Fin m) → IsManifold (𝓘(ℂ, ℂ)) ⊤ (R i)]
    [(i : Fin m) → EMetricSpace (W i)] [(i : Fin m) → SimplyConnectedSpace (W i)]
    [(i : Fin m) → ChartedSpace ℂ (W i)] [(i : Fin m) → IsManifold (𝓘(ℝ, ℂ)) 1 (W i)]
    [(i : Fin m) → MeasurableSpace (W i)] [(i : Fin m) → BorelSpace (W i)]
    [(i : Fin m) → SecondCountableTopology (W i)]
    [(i : Fin m) → RiemannianBundle (fun x : W i => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(i : Fin m) → IsContinuousRiemannianBundle ℂ (fun x : W i => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(i : Fin m) → IsRiemannianManifold (𝓘(ℝ, ℂ)) (W i)] :
    let Z := Completion (TeichmullerSpace g)
    letI : IsCATZeroSpace Z := wpCompletion_isCATZeroSpace g
    let ρ := (mcgCompletionAction g).comp r
    letI : MulAction (FundamentalGroup M b) Z := pullbackCoverRepresentationAction ρ
    letI : ContinuousSMul (FundamentalGroup M b) Z :=
      ⟨continuous_prod_of_discrete_left.mpr (fun γ => (ρ γ).isometry.continuous)⟩
    IsProperNPCRepresentation ρ Λ hΛ →
    ∀ (A : (i : Fin m) → PuncturedSurfaceRepresentation (R i) Z (n i))
      [(i : Fin m) → MulAction (FundamentalGroup (A i).surface.carrier (A i).basepoint) (W i)]
      (D : (i : Fin m) → CurveHarmonicModel Q (C i) ρ (A i))
      (U : (i : Fin m) → PuncturedSurfaceCover (A i) (W i))
      (_hmetric : ∀ (i : Fin m) (x : W i), ∃ s : ℝ, 0 < s ∧
        ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
          let d := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
            (fun y : W i => extChartAt (𝓘(ℂ, ℂ)) ((U i).projection x : R i)
              ((U i).projection y : R i)) x
          inner ℝ v w = s * inner ℝ (d v) (d w))
      (_hdeck : ∀ (i : Fin m)
        (γ : FundamentalGroup (A i).surface.carrier (A i).basepoint),
        Isometry (fun x : W i => γ • x))
      (L : (i : Fin m) → ContinuousMap (W i) V)
      (hL : ∀ i z, q (L i z) = ((D i).identify ((U i).projection z) : M)),
      (∀ i, L i (U i).baseLift.val =
        (hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (D i).basePath.symm) v : V)) →
      let frame := fun i (z : W i) => pullbackCoverFrameMap
        (fun y : W i => ((D i).identify ((U i).projection y) : M))
        (Q := fun _ : W i => Unit) (G := Unit)
        (fun a => eP.symm (L i a.proj))
        (fun a => (heP (eP.symm (L i a.proj))).symm.trans (by simpa using hL i a.proj)) z ()
      let eval := fun i (h : CurveHarmonicSections (D i) (U i)) (x : C i)
          (z : (U i).projection ⁻¹' {(D i).identify.symm x}) =>
        let p : P (x : M) := (congrArg Subtype.val ((D i).identify.apply_symm_apply x ▸
          congrArg (D i).identify z.property)) ▸ frame i z.val
        AssociatedBundle.pullbackEquiv (G := FundamentalGroup M b) (P := P) (F := Z)
          (subvarietyInclusion (C i)) x
          (AssociatedBundle.mk (FundamentalGroup M b)
            (P := (subvarietyInclusion (C i) : C i → M) *ᵖ P) p
            ((U i).fiberEquiv z (curveHarmonicEvaluation (D i) (U i) x h)))
      ∃ h : (i : Fin m) → CurveHarmonicSections (D i) (U i),
        ∀ (i j : Fin m) (x : M) (hi : x ∈ C i) (hj : x ∈ C j)
          (zi : (U i).projection ⁻¹' {(D i).identify.symm ⟨x, hi⟩})
          (zj : (U j).projection ⁻¹' {(D j).identify.symm ⟨x, hj⟩}),
          eval i (h i) ⟨x, hi⟩ zi = eval j (h j) ⟨x, hj⟩ zj := by sorry