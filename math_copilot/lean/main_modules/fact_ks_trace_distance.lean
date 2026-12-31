-- fact_ks_trace_distance: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_trace_distance_786c0e86) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {u v : M → Z} {w : M → ℝ}

/-- Global KS Sobolev membership. -/
structure HasFiniteKSEnergy (U : Set M) (f : M → Z) : Prop where
  localEnergy : HasLocallyFiniteKSEnergy I U f
  energy_lt_top : ksEnergy I localEnergy U < ⊤
  l2 : ∃ q : Z, (∫⁻ x in U, edist (f x) q ^ 2 ∂(riemannianVolume I M)) < ⊤

/-- The real KS Sobolev space with zero boundary trace. -/
def HasZeroKSTrace (hU : IsKSLipschitzDomain I U) (hUc : IsCompact (closure U))
    (w : M → ℝ) : Prop :=
  ∃ hw : HasFiniteKSEnergy I U w,
    ∀ᵐ x ∂ksBoundaryMeasure E U,
      ksTrace I hU hUc hw.localEnergy hw.energy_lt_top hw.l2 x = 0

/-- The positive part after subtracting a constant. -/
noncomputable def ksPositivePart {X : Type*} (w : X → ℝ) (c : ℝ) : X → ℝ :=
  fun x => max (w x - c) 0

/-- KS1, Corollary 1.6.3. -/
theorem ksTrace_dist (hU : IsKSLipschitzDomain I U) (hUc : IsCompact (closure U))
    (hu : HasFiniteKSEnergy I U u) (hv : HasFiniteKSEnergy I U v) :
    HasFiniteKSEnergy I U (fun x => dist (u x) (v x)) := by
  sorry

/-- KS1, Theorem 1.12.2. -/
theorem hasZeroKSTrace_dist (hU : IsKSLipschitzDomain I U) (hUc : IsCompact (closure U))
    (hu : HasFiniteKSEnergy I U u) (hv : HasFiniteKSEnergy I U v) :
    (ksTrace I hU hUc hu.localEnergy hu.energy_lt_top hu.l2 =
      ksTrace I hU hUc hv.localEnergy hv.energy_lt_top hv.l2) ↔
    HasZeroKSTrace I hU hUc (fun x => dist (u x) (v x)) := by
  sorry

/-- The square of the Riemannian dual norm of a covector. -/
noncomputable def ksCotangentNormSq {x : M} (A : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, (A (b i)) ^ 2

/-- A weak differential of a real Sobolev function, tested in extended charts,
with global Riemannian square integrability of the value and differential. -/
def IsRiemannianW12Differential (U : Set M) (w : M → ℝ)
    (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  MemLp w 2 ((riemannianVolume I M).restrict U) ∧
  MemLp (fun x => Real.sqrt (ksCotangentNormSq I (A x))) 2
    ((riemannianVolume I M).restrict U) ∧
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  ∀ (a : M) (V : TopologicalSpace.Opens E),
    (V : Set E) ⊆ interior ((extChartAt I a) '' (U ∩ (extChartAt I a).source)) →
    HasWeakFDerivOn Measure.addHaar V (fun y => w ((extChartAt I a).symm y))
      (fun y => (A ((extChartAt I a).symm y)).comp
        (mfderiv (modelWithCornersSelf ℝ E) I (extChartAt I a).symm y))

/-- Classical `W¹,²₀`: approximation by compactly supported test functions in
both the value and weak-differential norms. On a smooth manifold take `r = ∞`. -/
def IsRiemannianW120 (r : ℕ∞ω) (U : Set M) (w : M → ℝ) : Prop :=
  ∃ A : (x : M) → TangentSpace I x →L[ℝ] ℝ,
    IsRiemannianW12Differential I U w A ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : M → ℝ,
      ContMDiff I (modelWithCornersSelf ℝ ℝ) r φ ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      eLpNorm (w - φ) 2 ((riemannianVolume I M).restrict U) +
        eLpNorm (fun x =>
          let D : TangentSpace I x →L[ℝ] ℝ := mfderiv I (modelWithCornersSelf ℝ ℝ) φ x
          Real.sqrt (ksCotangentNormSq I (A x - D))) 2
          ((riemannianVolume I M).restrict U) < ε

theorem hasFiniteKSEnergy_real_iff (hU : IsKSLipschitzDomain I U)
    (hUc : IsCompact (closure U)) :
    HasFiniteKSEnergy I U w ↔
      ∃ A : (x : M) → TangentSpace I x →L[ℝ] ℝ,
        IsRiemannianW12Differential I U w A := by
  sorry

/-- With the normalization by directional squared difference quotients,
the dimensional constant is one. -/
theorem ksEnergyDensity_real (hU : IsKSLipschitzDomain I U)
    (hUc : IsCompact (closure U)) (hw : HasFiniteKSEnergy I U w)
    {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hA : IsRiemannianW12Differential I U w A) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      ksEnergyDensity I hw.localEnergy x = ksCotangentNormSq I (A x) := by
  sorry

/-- The classical boundary trace, expressed as the boundary `L²` limit of
restrictions of ambient `C¹` approximations in the Sobolev norm. -/
def IsRiemannianW12Trace (U : Set M) (w : M → ℝ) (t : frontier U → ℝ) : Prop :=
  MemLp t 2 (ksBoundaryMeasure E U) ∧
  ∃ A : (x : M) → TangentSpace I x →L[ℝ] ℝ,
    IsRiemannianW12Differential I U w A ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : M → ℝ,
      ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 φ ∧
      eLpNorm (w - φ) 2 ((riemannianVolume I M).restrict U) +
        eLpNorm (fun x =>
          let D : TangentSpace I x →L[ℝ] ℝ := mfderiv I (modelWithCornersSelf ℝ ℝ) φ x
          Real.sqrt (ksCotangentNormSq I (A x - D))) 2
          ((riemannianVolume I M).restrict U) < ε ∧
      eLpNorm (fun x : frontier U => t x - φ x.1) 2 (ksBoundaryMeasure E U) < ε

/-- Real-target trace identification. In downstream chart arguments the classical
kernel step is `TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero` at `p = 2`,
after identifying the classical Sobolev and boundary trace carriers in a chart
on a neighborhood of `closure U`. The kernel step is not a KS assumption. -/
theorem ksTrace_real_agrees_classical (hU : IsKSLipschitzDomain I U)
    (hUc : IsCompact (closure U)) (hw : HasFiniteKSEnergy I U w) :
    IsRiemannianW12Trace I U w
      (ksTrace I hU hUc hw.localEnergy hw.energy_lt_top hw.l2) := by
  sorry