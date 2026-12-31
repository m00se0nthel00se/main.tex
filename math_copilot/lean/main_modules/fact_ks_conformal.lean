-- fact_ks_conformal: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_conformal_b076a6b3) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory Set TauCeti

/-- The real two-dimensional KS energy is unchanged by multiplying the
Riemannian inner product by a positive conformal factor. -/
theorem ksEnergy_eq_of_conformal_change
    {E H M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [T : TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {U : Set M} {f : M → Z}
    (h₂ : Module.finrank ℝ E = 2)
    (g g' : RiemannianBundle (fun x : M => TangentSpace I x))
    (hg : letI := g; IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x))
    (hg' : letI := g'; IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x))
    (d d' : EMetricSpace M)
    (ht : T = d.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace)
    (ht' : T = d'.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace)
    (hd : letI := @EMetricSpace.replaceTopology M T d ht; letI := g; IsRiemannianManifold I M)
    (hd' : letI := @EMetricSpace.replaceTopology M T d' ht'; letI := g'; IsRiemannianManifold I M)
    (c : M → ℝ) (hc : ∀ x, 0 < c x)
    (hscale : ∀ (x : M) (v w : TangentSpace I x),
      (letI := g'; inner ℝ v w) = c x * (letI := g; inner ℝ v w))
    (hf : letI := @EMetricSpace.replaceTopology M T d ht
          letI := g; letI := hg; letI := hd
          HasLocallyFiniteKSEnergy I U f) :
    ∃ hf' : (letI := @EMetricSpace.replaceTopology M T d' ht'
             letI := g'; letI := hg'; letI := hd'
             HasLocallyFiniteKSEnergy I U f),
      ∀ V : Set M, V ⊆ U →
        (letI := @EMetricSpace.replaceTopology M T d ht
         letI := g; letI := hg; letI := hd
         ksEnergy I hf V) =
        (letI := @EMetricSpace.replaceTopology M T d' ht'
         letI := g'; letI := hg'; letI := hd'
         ksEnergy I hf' V) := by sorry

/-- The inverse log-polar coordinate map, with log-radius `t = -log |z|`. -/
noncomputable def ksLogPolarPoint (t θ : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) + (θ : ℂ) * Complex.I)

/-- In log-polar coordinates the Euclidean metric is `e^(-2t) (dt² + dθ²)`. -/
theorem ksLogPolarPoint_pullback_inner (t θ : ℝ) (v w : ℝ × ℝ) :
    let D := mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ ℂ)
      (fun p : ℝ × ℝ => ksLogPolarPoint p.1 p.2) (t, θ)
    inner ℝ (D v) (D w) = Real.exp (-2 * t) * (v.1 * w.1 + v.2 * w.2) := by sorry

/-- The two summands are the squared metric derivatives in logarithmic radius
and angle. The omitted angular seam has measure zero. -/
theorem ksEnergy_annulus_eq_logPolar {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : ℂ → Z} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : HasLocallyFiniteKSEnergy (modelWithCornersSelf ℝ ℂ) (complexAnnulus r R) f) :
    ksEnergy (modelWithCornersSelf ℝ ℂ) hf (complexAnnulus r R) =
      ∫⁻ t in Ioo (-Real.log R) (-Real.log r), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
        let z := ksLogPolarPoint t θ
        let p := (ksPullbackTensor (modelWithCornersSelf ℝ ℂ) hf).form z
        ENNReal.ofReal (ksDirectionalEnergy p (-z) + ksDirectionalEnergy p (Complex.I * z)) := by sorry

/-- Local KS energy minimization is conformally invariant in real dimension two. -/
theorem isKSHarmonicOn_iff_of_conformal_change
    {E H M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [T : TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {U : Set M} {f : M → Z}
    (h₂ : Module.finrank ℝ E = 2)
    (g g' : RiemannianBundle (fun x : M => TangentSpace I x))
    (hg : letI := g; IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x))
    (hg' : letI := g'; IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x))
    (d d' : EMetricSpace M)
    (ht : T = d.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace)
    (ht' : T = d'.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace)
    (hd : letI := @EMetricSpace.replaceTopology M T d ht; letI := g; IsRiemannianManifold I M)
    (hd' : letI := @EMetricSpace.replaceTopology M T d' ht'; letI := g'; IsRiemannianManifold I M)
    (c : M → ℝ) (hc : ∀ x, 0 < c x)
    (hscale : ∀ (x : M) (v w : TangentSpace I x),
      (letI := g'; inner ℝ v w) = c x * (letI := g; inner ℝ v w))
    (hf : letI := @EMetricSpace.replaceTopology M T d ht
          letI := g; letI := hg; letI := hd
          HasLocallyFiniteKSEnergy I U f) :
    (letI := @EMetricSpace.replaceTopology M T d ht
     letI := g; letI := hg; letI := hd
     IsKSHarmonicOn I U f) ↔
    (letI := @EMetricSpace.replaceTopology M T d' ht'
     letI := g'; letI := hg'; letI := hd'
     IsKSHarmonicOn I U f) := by sorry