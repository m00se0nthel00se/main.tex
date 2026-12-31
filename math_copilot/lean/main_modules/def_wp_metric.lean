-- def_wp_metric: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold UpperHalfPlane MeasureTheory Filter
open scoped Manifold Bundle MatrixGroups Topology ContDiff

/-- The real model of the same complex atlas. -/
abbrev teichmullerRealModel (g : ℕ) := modelWithCornersSelf ℝ (TeichmullerComplexModel g)

noncomputable instance instWPChartedSpace (g : ℕ) [h : Fact (2 ≤ g)] :
    ChartedSpace (TeichmullerComplexModel g) (WeilPetersson.TeichmullerSpace g) :=
  teichmullerChartedSpace g h.out

instance teichmullerRealIsManifold (g : ℕ) [h : Fact (2 ≤ g)] :
    IsManifold (teichmullerRealModel g) ⊤ (WeilPetersson.TeichmullerSpace g) :=
  IsManifold.restrictScalars ℝ (teichmullerIsManifold g h.out)

/-- Holomorphic sections of `K_X²`, written as coefficients on the uniformizing half-plane. -/
def IsWPHolomorphicQuadraticDifferential {g : ℕ} (S : WeilPetersson.MarkedClosedSurface g)
    (q : ℍ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q ∧ Fuchsian.IsAutomorphicQuadDiff4 S.group q

/-- The complex cotangent fiber, in the trivialization of the tangent fiber at its base point. -/
abbrev WPCotangent {g : ℕ} [Fact (2 ≤ g)] (X : WeilPetersson.TeichmullerSpace g) :=
  TangentSpace 𝓘(ℂ, TeichmullerComplexModel g) X →L[ℂ] ℂ

/-- A tangent velocity represented by the Beltrami deformation with coefficient `t μ`.
The comparison maps from the reference uniformization to the deformed ones respect the markings. -/
def IsWPBeltramiVelocity {g : ℕ} [Fact (2 ≤ g)] (S : WeilPetersson.MarkedClosedSurface g)
    (μ : ℍ → ℂ) (v : TangentSpace (teichmullerRealModel g) (WeilPetersson.mkTeichmuller S)) : Prop :=
  ∃ (s : ℝ → WeilPetersson.MarkedClosedSurface g) (f : ℝ → ℍ ≃ₜ ℍ),
    s 0 = S ∧
    (let c := fun t => WeilPetersson.mkTeichmuller (s t)
     MDifferentiableAt 𝓘(ℝ, ℝ) (teichmullerRealModel g) c 0 ∧
       mfderiv 𝓘(ℝ, ℝ) (teichmullerRealModel g) c 0 1 = v) ∧
    ∀ᶠ t : ℝ in 𝓝 0,
      (∀ a : TauCeti.SurfaceGroup.Orientable g 0, ∀ z : ℍ,
        f t ((S.marking a : PSL(2, ℝ)) • z) = ((s t).marking a : PSL(2, ℝ)) • f t z) ∧
      ∃ (F : ℂ → ℂ) (K : ℝ),
        Complex.IsQuasiconformalHomeomorphOn K F {z | 0 < z.im} {z | 0 < z.im} ∧
        (∀ z : ℍ, F (z : ℂ) = (f t z : ℂ)) ∧
        (∀ᵐ z : ℍ ∂(volume : Measure ℍ), Complex.beltramiCoeff F (z : ℂ) = (t : ℂ) * μ z)

/-- The WP cometric on the Teichmüller space of a closed oriented surface of genus `g ≥ 2`
is Wolpert's pairing: integrate `φ * conj ψ / ρ⁴` against `dA = ρ² dx dy`, where
`ds² = ρ² |dz|²` is the hyperbolic metric. The library pairing uses `ρ = 1 / im z`
and hyperbolic area on a fundamental domain. The real part of a complex covector is its
corresponding real covector, so applying the inverse real metric to these real parts
specifies the dual metric without a choice of basis. -/
structure WeilPeterssonMetricData (g : ℕ) [Fact (2 ≤ g)] where
  metric : Bundle.ContMDiffRiemannianMetric (teichmullerRealModel g) ∞ (TeichmullerComplexModel g)
    (fun x : WeilPetersson.TeichmullerSpace g => TangentSpace (teichmullerRealModel g) x)
  hermitian : ∀ (x : WeilPetersson.TeichmullerSpace g) (v w : TeichmullerComplexModel g),
    metric.inner x (Complex.I • v) (Complex.I • w) = metric.inner x v w
  cotangentCoefficients : ∀ S : WeilPetersson.MarkedClosedSurface g,
    LinearMap (RingHom.id ℂ) (WPCotangent (WeilPetersson.mkTeichmuller S)) (ℍ → ℂ)
  cotangentCoefficients_injective : ∀ S, Function.Injective (cotangentCoefficients S)
  cotangentCoefficients_range : ∀ S,
    Set.range (cotangentCoefficients S) = {q | IsWPHolomorphicQuadraticDifferential S q}
  harmonicVelocity : ∀ (S : WeilPetersson.MarkedClosedSurface g)
    (v : TangentSpace (teichmullerRealModel g) (WeilPetersson.mkTeichmuller S)),
    ∃ q : ℍ → ℂ, IsWPHolomorphicQuadraticDifferential S q ∧
      IsWPBeltramiVelocity S (Fuchsian.harmonicBeltrami q) v
  cotangentCoefficients_duality : ∀ (S : WeilPetersson.MarkedClosedSurface g)
    (D : Set ℍ), IsFundamentalDomain S.group D (volume : Measure ℍ) →
    ∀ (q : ℍ → ℂ), IsWPHolomorphicQuadraticDifferential S q →
    ∀ v, IsWPBeltramiVelocity S (Fuchsian.harmonicBeltrami q) v →
    ∀ a : WPCotangent (WeilPetersson.mkTeichmuller S),
      a v = Fuchsian.kodairaSerrePairing D (Fuchsian.harmonicBeltrami q) (cotangentCoefficients S a)
  dualMetric : ∀ (S : WeilPetersson.MarkedClosedSurface g)
    (D : Set ℍ), IsFundamentalDomain S.group D (volume : Measure ℍ) →
    ∀ (a b : WPCotangent (WeilPetersson.mkTeichmuller S))
      (v w : TangentSpace (teichmullerRealModel g) (WeilPetersson.mkTeichmuller S)),
      (∀ u, metric.inner (WeilPetersson.mkTeichmuller S) v u = (a u).re) →
      (∀ u, metric.inner (WeilPetersson.mkTeichmuller S) w u = (b u).re) →
      metric.inner (WeilPetersson.mkTeichmuller S) v w =
        (Fuchsian.weilPeterssonPairing D (cotangentCoefficients S a) (cotangentCoefficients S b)).re

noncomputable def weilPeterssonMetricData (g : ℕ) [Fact (2 ≤ g)] : WeilPeterssonMetricData g := sorry

noncomputable instance instWPRiemannianBundle (g : ℕ) [Fact (2 ≤ g)] :
    Bundle.RiemannianBundle
      (fun x : WeilPetersson.TeichmullerSpace g => TangentSpace (teichmullerRealModel g) x) :=
  ⟨(weilPeterssonMetricData g).metric.toRiemannianMetric⟩

instance instWPIsContMDiffRiemannianBundle (g : ℕ) [Fact (2 ≤ g)] :
    IsContMDiffRiemannianBundle (teichmullerRealModel g) ∞ (TeichmullerComplexModel g)
      (fun x : WeilPetersson.TeichmullerSpace g => TangentSpace (teichmullerRealModel g) x) :=
  ⟨(weilPeterssonMetricData g).metric.inner, (weilPeterssonMetricData g).metric.contMDiff,
    fun _ _ _ => rfl⟩

instance instWPIsContinuousRiemannianBundle (g : ℕ) [Fact (2 ≤ g)] :
    IsContinuousRiemannianBundle (TeichmullerComplexModel g)
      (fun x : WeilPetersson.TeichmullerSpace g => TangentSpace (teichmullerRealModel g) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := teichmullerRealModel g)
    (n := ∞)

theorem wp_t3Space (g : ℕ) [Fact (2 ≤ g)] : T3Space (WeilPetersson.TeichmullerSpace g) := by
  obtain ⟨e⟩ := teichmuller_contractible g (Fact.out : 2 ≤ g)
  exact e.symm.t3Space

theorem wp_preconnectedSpace (g : ℕ) [Fact (2 ≤ g)] :
    PreconnectedSpace (WeilPetersson.TeichmullerSpace g) := by
  obtain ⟨e⟩ := teichmuller_contractible g (Fact.out : 2 ≤ g)
  exact (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace

/-- The WP distance on the original Teichmüller type, with its original topology by construction. -/
noncomputable instance instWPMetricSpace (g : ℕ) [Fact (2 ≤ g)] :
    MetricSpace (WeilPetersson.TeichmullerSpace g) :=
  letI := wp_t3Space g
  letI := wp_preconnectedSpace g
  TauCeti.MetricSpace.ofRiemannianMetric (teichmullerRealModel g) (WeilPetersson.TeichmullerSpace g)

instance instWPIsRiemannianManifold (g : ℕ) [Fact (2 ≤ g)] :
    IsRiemannianManifold (teichmullerRealModel g) (WeilPetersson.TeichmullerSpace g) := by
  letI := wp_t3Space g
  letI := wp_preconnectedSpace g
  letI := TauCeti.MetricSpace.ofRiemannianMetric (teichmullerRealModel g) (WeilPetersson.TeichmullerSpace g)
  exact (inferInstance : IsRiemannianManifold (teichmullerRealModel g) (WeilPetersson.TeichmullerSpace g))

/-- The installed extended distance is the Riemannian path-length distance. -/
theorem wp_edist_eq_riemannianEDist {g : ℕ} [Fact (2 ≤ g)]
    (x y : WeilPetersson.TeichmullerSpace g) :
    edist x y = Manifold.riemannianEDist (teichmullerRealModel g) x y :=
  (instWPIsRiemannianManifold g).out x y