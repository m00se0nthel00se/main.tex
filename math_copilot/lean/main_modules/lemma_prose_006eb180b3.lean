-- lemma_prose_006eb180b3: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_006eb180b3_2638f652) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti Bundle WeilPetersson
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise TauCeti.ComplexManifold

/-- Evaluation on real tangent vectors from the holomorphic/barred coefficients. -/
noncomputable def surfaceBochnerRealEval {k : ℕ} {V : Type*} [AddCommMonoid V]
    [Module ℂ V] (a : (Fin k → Sum (Fin 2) (Fin 2)) → V)
    (v : Fin k → (Fin 2 → ℂ)) : V :=
  ∑ t : Fin k → Sum (Fin 2) (Fin 2),
    (∏ j, match t j with | .inl l => v j l | .inr l => star (v j l)) • a t

/-- The coefficients of `bar∂u - ∂u`. -/
noncomputable def surfaceBochnerBeta {m : ℕ} (f : (Fin 2 → ℂ) → (Fin m → ℂ)) :
    SiuBochnerForm 2 m 1 :=
  fun z t => siuBochnerDifferential true f z t - siuBochnerDifferential false f z t

/-- The real differential precomposed with the source complex structure in a holomorphic chart. -/
noncomputable def surfaceBochnerTwistedDu {m : ℕ}
    (f : (Fin 2 → ℂ) → (Fin m → ℂ)) (z : Fin 2 → ℂ)
    (v : Fin 1 → (Fin 2 → ℂ)) : Fin m → ℂ :=
  fderiv ℝ f z (Complex.I • v 0)

theorem surfaceBochner_beta_eq_i_twistedDu {m : ℕ}
    (f : (Fin 2 → ℂ) → (Fin m → ℂ)) (z : Fin 2 → ℂ) (_hf : DifferentiableAt ℝ f z)
    (v : Fin 1 → (Fin 2 → ℂ)) :
    surfaceBochnerRealEval (surfaceBochnerBeta f z) v =
      Complex.I • surfaceBochnerTwistedDu f z v := by sorry

/-- The volume coefficient of the Bochner four-form. -/
def surfaceBochnerDensity (normSq Q : ℝ) : ℝ := 8 * normSq + 2 * Q

/-- The three-form in the modified Bochner identity, in chart coefficients. -/
noncomputable def surfaceBochnerXi {m : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin 2 → ℂ) → (Fin m → ℂ)) :=
  let α := siuBochnerDifferential false f
  siuBochnerPairing h f (siuBochnerExteriorCovariantPart true h f α)
    (surfaceBochnerBeta f)

/-- Wedge with a one-form written on real tangent slots. -/
noncomputable def surfaceBochnerWedge {k : ℕ} {V W : Type*} [AddCommGroup W]
    [Module ℝ W] (ψ : V → ℝ) (a : (Fin k → V) → W) (t : Fin (k + 1) → V) : W :=
  ∑ j : Fin (k + 1), ((-1 : ℝ) ^ j.val * ψ (t j)) • a (j.removeNth t)

/-- Squared form norm in a real orthonormal frame, using a squared fiber norm. -/
noncomputable def surfaceBochnerFormNormSq {k : ℕ} {V W : Type*}
    (r : Fin 4 → V) (q : W → ℝ) (a : (Fin k → V) → W) : ℝ :=
  (∑ t : Fin k → Fin 4, q (a (r ∘ t))) / (k.factorial : ℝ)

/-- Surface form of the modified Bochner identity for the lift of a smooth harmonic
section in an invariant WP stratum. Connection naturality, Hessian symmetry and metric
compatibility use `TauCeti.IsLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback`,
`TauCeti.Manifold.mapSecondFundamentalForm_symm` and
`CovariantDerivative.IsMetricCompatible.pullback`, respectively. -/
theorem harmonicSection_surface_modified_bochner
    {E X S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [RiemannianBundle (fun s : S => TangentSpace 𝓘(ℝ, E) s)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun s : S => TangentSpace 𝓘(ℝ, E) s)]
    {G : Type*} [Group G] [MulAction G X] {p : X → S}
    (_hp : IsQuotientCoveringMap p G) (_hpC : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
    (_hpR : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) p)
    (om : SmoothTwoForm 𝓘(ℝ, E) X)
    (_hom : IsSiuKahlerMetric (RiemannianBundle.g (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)) om)
    (_e : E ≃L[ℂ] (Fin 2 → ℂ))
    {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) (ρ : G →* MappingClassGroup g)
    (_hσ : ∀ γ : G, (mcgCompletionAction g (ρ γ)) '' wpStratum σ = wpStratum σ)
    (u : X → wpStratum σ)
    (_hequiv : ∀ γ x, (u (γ • x)).val = mcgCompletionAction g (ρ γ) (u x).val) :
    let K := wpStratumKahlerData σ
    let F := WPStratumModel K.1
    let Y := wpStratum σ
    letI := K.2.charts
    letI := K.2.properties.complexManifold
    letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y) := ⟨K.2.metric⟩
    letI := K.2.properties.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u →
    TauCeti.Manifold.IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, F) u →
    ∀ b : F ≃L[ℂ] (Fin K.1 → ℂ),
    ∃ (Xi : SmoothForm 𝓘(ℝ, E) S ℂ 3) (P : SmoothForm 𝓘(ℝ, E) S ℂ 4)
      (pden Hs : S → ℝ) (C : ℝ), 0 < C ∧ mextDeriv Xi.val = P.val ∧
    (∀ s, 8 * Hs s ≤ pden s) ∧
    ∀ (x : X) (a : E ≃L[ℂ] (Fin 2 → ℂ)),
      let z := a (extChartAt 𝓘(ℂ, E) x x)
      let f := siuBochnerMapCoords a b u x
      let h := siuMetricCoeffs K.2.metric b (u x)
      let g₀ := siuBochnerHermitian om a x z
      let H := siuBochnerExteriorCovariantPart false h f (siuBochnerDifferential true f)
      let H2 := ∑ j : Fin 2, ∑ k : Fin 2,
        siuBochnerFiberNormSq (h (f z)) (H z ![Sum.inl j, Sum.inr k])
      let Q := siuBochnerQ (d := 0) g₀ h f z
      let Xi₀ := surfaceBochnerXi h f
      let L := mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, E) (siuBochnerChartInv a x) z
      let dp := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) p x
      let β := surfaceBochnerRealEval (surfaceBochnerBeta f z)
      let r : Fin 4 → (Fin 2 → ℂ) := fun i =>
        Pi.single (⟨i.val / 2, by omega⟩ : Fin 2) (if i.val % 2 = 0 then 1 else Complex.I)
      (∀ t, Xi.val (p x) (fun j => dp (L (t j))) = surfaceBochnerRealEval (Xi₀ z) t) ∧
      (∀ t, P.val (p x) (fun j => dp (L (t j))) =
        (pden (p x) : ℂ) * surfaceBochnerRealEval (siuBochnerVolume g₀) t) ∧
      (∀ (γ : G) (a' : E ≃L[ℂ] (Fin 2 → ℂ)),
        let x' := γ • x
        let z' := a' (extChartAt 𝓘(ℂ, E) x' x')
        let f' := siuBochnerMapCoords a' b u x'
        let h' := siuMetricCoeffs K.2.metric b (u x')
        let H' := siuBochnerExteriorCovariantPart false h' f' (siuBochnerDifferential true f')
        let A : Y → Y := fun y => ⟨mcgCompletionAction g (ρ γ) y.val,
          by
            change mcgCompletionAction g (ρ γ) y.val ∈ wpStratum σ
            rw [← _hσ γ]
            exact ⟨y.val, y.property, rfl⟩⟩
        let D : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
          (fun w => a' (extChartAt 𝓘(ℂ, E) x' (γ • siuBochnerChartInv a x w))) z
        let T : (Fin K.1 → ℂ) →L[ℝ] (Fin K.1 → ℂ) := mfderiv 𝓘(ℝ, Fin K.1 → ℂ) 𝓘(ℝ, Fin K.1 → ℂ)
          (fun w => b (extChartAt 𝓘(ℂ, F) (u x') (A (siuBochnerChartInv b (u x) w)))) (f z)
        (∀ t, surfaceBochnerRealEval (surfaceBochnerBeta f' z') (fun j => D (t j)) = T (β t)) ∧
        (∀ t, surfaceBochnerRealEval (H' z') (fun j => D (t j)) =
          T (surfaceBochnerRealEval (H z) t))) ∧
      (g₀ = 1 → Hs (p x) = H2 ∧ pden (p x) = surfaceBochnerDensity H2 Q ∧
        ∀ ψ : TangentSpace 𝓘(ℝ, E) (p x) →L[ℝ] ℝ,
          let ψ₀ := fun v => ψ (dp (L v))
          let q := siuBochnerFiberNormSq (h (f z))
          let duJ := surfaceBochnerTwistedDu f z
          let bnorm := Real.sqrt (surfaceBochnerFormNormSq r q (surfaceBochnerWedge ψ₀ β))
          bnorm ≤ C * Real.sqrt (surfaceBochnerFormNormSq r q (surfaceBochnerWedge ψ₀ duJ)) ∧
          Real.sqrt (surfaceBochnerFormNormSq r (fun w : ℂ => ‖w‖ ^ 2)
            (surfaceBochnerWedge ψ₀ (surfaceBochnerRealEval (Xi₀ z)))) ≤
            C * Real.sqrt H2 * bnorm) := by sorry