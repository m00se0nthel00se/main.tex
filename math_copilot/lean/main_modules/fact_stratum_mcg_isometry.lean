-- fact_stratum_mcg_isometry: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_stratum_mcg_isometry_aeb2cada) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson Manifold UpperHalfPlane

/-- The action on the WP completion restricted to a source stratum and its image stratum. -/
noncomputable def wpStratumMCGRestriction {g : ℕ} [Fact (2 ≤ g)]
    (γ : MappingClassGroup g) (σ : Multicurve g) : wpStratum σ → wpStratum (γ • σ) :=
  fun x => ⟨mcgCompletionAction g γ x.val, by
    rw [← wpStratum_image_mcgCompletionAction γ σ]
    exact ⟨x.val, x.property, rfl⟩⟩

/-- The marked-noded model in uniformized coordinates: the label specifies exactly
which curves are pinched, and the cusp factors record the marked normalization
with the preimages of the nodes removed. -/
noncomputable def WPMarkedNodedFiber {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) : Type :=
  open Classical in
  if h : σ = ∅ then TeichmullerSpace g else
    let D := wpNonemptyStratumKahlerData σ h
    (i : Fin D.numFactors) → WPPuncturedTeichmullerSpace (D.genus i) (D.punctures i)
      (D.cuspReference i)

/-- Interpret the marked normalization, with its pinching label, in the WP completion. -/
noncomputable def wpMarkedNodedToCompletion {g : ℕ} [Fact (2 ≤ g)]
    (p : Σ σ : Multicurve g, WPMarkedNodedFiber σ) :
    UniformSpace.Completion (TeichmullerSpace g) := by
  classical
  rcases p with ⟨σ, p⟩
  unfold WPMarkedNodedFiber at p
  split at p
  next h => exact UniformSpace.Completion.coe' p
  next h => exact ((wpNonemptyStratumKahlerData σ h).product.symm p).val

/-- The closed-surface WP completion is the space of marked noded surfaces. -/
theorem wpCompletion_markedNoded (g : ℕ) [Fact (2 ≤ g)] :
    Function.Bijective (wpMarkedNodedToCompletion (g := g)) ∧
      ∀ p, wpMarkedNodedToCompletion (g := g) p ∈ wpStratum p.1 := by
  sorry

/-- The homeomorphism underlying the extension of a mapping class to the completion. -/
noncomputable def wpCompletionMCGHomeomorph (g : ℕ) [Fact (2 ≤ g)] (γ : MappingClassGroup g) :
    UniformSpace.Completion (TeichmullerSpace g) ≃ₜ UniformSpace.Completion (TeichmullerSpace g) :=
  (mcgCompletionAction g γ).toHomeomorph

/-- In marked holonomy coordinates the extended homeomorphism precomposes the
noded marking with the inverse representative. Thus, testing the new marking
on a transported inclusion `ψ ∘ j` gives the old marked holonomy on `j`. -/
theorem wpCompletion_mcg_changeMarking {g : ℕ} [Fact (2 ≤ g)]
    (ψ : orientableAutSubgroup g) :
    let γ : MappingClassGroup g := QuotientGroup.mk ψ
    (∀ x : TeichmullerSpace g,
      wpCompletionMCGHomeomorph g γ (UniformSpace.Completion.coe' x) =
        UniformSpace.Completion.coe' (γ • x)) ∧
    ∀ {a b : ℕ} (x : UniformSpace.Completion (TeichmullerSpace g))
      (j : TauCeti.SurfaceGroup.Orientable a b →* TauCeti.SurfaceGroup.Orientable g 0)
      (T : MarkedBorderedSurface a b 0),
      IsWPStratumRestriction (wpCompletionMCGHomeomorph g γ x)
        (ψ.val.toMonoidHom.comp j) T ↔ IsWPStratumRestriction x j T := by
  sorry

/-- The change of marking by an oriented pure mapping class of a punctured
surface of positive complexity is biholomorphic and preserves the WP metric.
The orientation-compatible representative is tested on the cusp reference;
`actPureBorderedAut` precomposes the marking by the inverse automorphism. -/
theorem wpPunctured_mcg_changeMarking {a b : ℕ} (R : MarkedBorderedSurface a b 0)
    (hb : 0 < b) (hc : 3 < 3 * a + b) (P : WPPuncturedFactorMetric a b R)
    (ψ : pureBorderedAutSubgroup a b) (hψ : IsWPPuncturedMarking R (actPureBorderedAut ψ R)) :
    letI := P.charts
    let E := WPPuncturedModel a b
    let M := WPPuncturedTeichmullerSpace a b R
    let γ : BorderedMappingClassGroup a b := QuotientGroup.mk ψ
    ∃ e : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M M ⊤,
      (∀ x : M, (e x).val = γ • x.val) ∧
      MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) e ∧
      ∀ (x : M) (u v : E),
        let d := mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) e x
        P.metric.inner (e x) (d u) (d v) = P.metric.inner x u v := by
  sorry