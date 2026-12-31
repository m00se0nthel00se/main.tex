-- fact_ks_lines: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lines_b749bfcb) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory MeasureTheory.Measure TauCeti Filter Set
open scoped Manifold ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {f : M → Z}

/-- Local flow on a neighborhood of zero time over `U`; its time curves solve the vector field ODE. -/
def IsKSLocalFlow (V : (x : M) → TangentSpace I x) (D : Set (ℝ × M))
    (ψ : ℝ → M → M) : Prop :=
  IsOpen D ∧ ({0} : Set ℝ) ×ˢ U ⊆ D ∧
    (∀ x ∈ U, OrdConnected {t : ℝ | (t, x) ∈ D}) ∧
    ContinuousOn (fun p : ℝ × M => ψ p.1 p.2) D ∧
    (∀ x ∈ U, ψ 0 x = x) ∧
    (∀ x ∈ U, ∀ t : ℝ, (t, x) ∈ D → ψ t x ∈ U ∧
      HasMFDerivAt (modelWithCornersSelf ℝ ℝ) I (fun s => ψ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t x)))) ∧
    (∀ x ∈ U, ∀ s t : ℝ, (t, x) ∈ D → (s, ψ t x) ∈ D →
      (s + t, x) ∈ D → ψ s (ψ t x) = ψ (s + t) x)

/-- In a product chart, a single representative has locally AC coordinate slices
with the KS speed; a continuous map can itself be used as that representative. -/
theorem ks_absolutelyContinuous_coordinateLines (hf : HasLocallyFiniteKSEnergy I U f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [IsAddHaarMeasure (volume : Measure F)]
    (a : M) (A : (F × ℝ) ≃L[ℝ] E) (B : Set F) (J : Set ℝ)
    (hB : IsOpen B) (hJ : IsOpen J) (hJo : OrdConnected J)
    (hchart : A '' (B ×ˢ J) ⊆ interior (extChartAt I a).target ∩
      (extChartAt I a).symm ⁻¹' U) :
    ∃ f' : M → Z, f' =ᵐ[(riemannianVolume I M).restrict U] f ∧
      (ContinuousOn f U → f' = f) ∧
      ∀ᵐ y ∂volume.restrict B,
        let c : ℝ → Z := fun t => f' ((extChartAt I a).symm (A (y, t)))
        (∀ u v : ℝ, u ≤ v → Icc u v ⊆ J → ∃ m : ℝ → ℝ,
          IntegrableOn m (Icc u v) ∧ ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
            s ≤ t → dist (c s) (c t) ≤ ∫ r in Icc s t, m r) ∧
        (∀ᵐ t ∂volume.restrict J,
          let e := extChartAt I a
          let x := e.symm (A (y, t))
          let v := mfderiv (modelWithCornersSelf ℝ E) I e.symm (A (y, t)) (A (0, 1))
          Tendsto (fun h : ℝ => dist (c (t + h)) (c t) / |h|) (𝓝[≠] 0)
            (𝓝 (Real.sqrt (ksDirectionalEnergy ((ksPullbackTensor I hf).form x) v)))) := by
  sorry

/-- At each fixed flow time the increment is unchanged a.e. on the domain of
that time map when the representative is changed on a null set. -/
theorem ks_localFlow_increment_ae_eq
    (V : (x : M) → TangentSpace I x) (hV : IsLocallyLipschitzKSVectorField I U V)
    (D : Set (ℝ × M)) (ψ : ℝ → M → M) (hψ : IsKSLocalFlow I (U := U) V D ψ)
    {f' : M → Z} (hff' : f' =ᵐ[(riemannianVolume I M).restrict U] f) (t : ℝ) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      (t, x) ∈ D → dist (f' (ψ t x)) (f' x) = dist (f (ψ t x)) (f x) := by
  sorry

/-- The squared flow quotients converge weakly as measures, tested against
bounded continuous functions on each relatively compact open subset. -/
theorem ks_directionalSpeed_localFlow (hf : HasLocallyFiniteKSEnergy I U f)
    (V : (x : M) → TangentSpace I x) (hV : IsLocallyLipschitzKSVectorField I U V)
    (D : Set (ℝ × M)) (ψ : ℝ → M → M) (hψ : IsKSLocalFlow I (U := U) V D ψ) :
    ∀ (f' : M → Z), f' =ᵐ[(riemannianVolume I M).restrict U] f →
      ∀ (W : Set M), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        let μW := (riemannianVolume I M).comap (Subtype.val : W → M)
        let q := fun (t : ℝ) (x : W) => (dist (f' (ψ t x)) (f' x) / t) ^ 2
        let e := fun x : W => ksDirectionalEnergy ((ksPullbackTensor I hf).form x) (V x)
        Integrable e μW ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (q t) μW) ∧
        ∀ φ : BoundedContinuousFunction W ℝ,
          Tendsto (fun t : ℝ => ∫ x, φ x * q t x ∂μW) (𝓝[>] 0)
            (𝓝 (∫ x, φ x * e x ∂μW)) := by
  sorry

/-- Almost-everywhere bounds on flow increments pass to directional speeds. -/
theorem ks_directionalSpeed_le_of_localFlow_bound (hf : HasLocallyFiniteKSEnergy I U f)
    {g : M → Z} (hg : HasLocallyFiniteKSEnergy I U g)
    (V : (x : M) → TangentSpace I x) (hV : IsLocallyLipschitzKSVectorField I U V)
    (D : Set (ℝ × M)) (ψ : ℝ → M → M) (hψ : IsKSLocalFlow I (U := U) V D ψ)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      (t, x) ∈ D → dist (f (ψ t x)) (f x) ≤ dist (g (ψ t x)) (g x)) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      Real.sqrt (ksDirectionalEnergy ((ksPullbackTensor I hf).form x) (V x)) ≤
        Real.sqrt (ksDirectionalEnergy ((ksPullbackTensor I hg).form x) (V x)) := by
  sorry