-- lemma_transverse_disk: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_transverse_disk_e8dadd70) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti WeilPetersson TopologicalSpace
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold
attribute [local instance] IsometryEquiv.instMulAction

abbrev transverseUnitDisk : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Log-polar cover of the punctured unit disk, with positive angular deck shift. -/
noncomputable def transverseDiskLogProjection (w : diskHalfCylinder 1) : LocalMonodromyDisc 1 :=
  ⟨ksLogPolarPoint w.1.re w.1.im, by
    constructor
    · rw [Metric.mem_ball, dist_zero_right, ksLogPolarPoint, Complex.norm_exp]
      have hw : 0 < w.1.re := by simpa [diskHalfCylinder, diskLogRadius] using w.2
      rw [show (-(w.1.re : ℂ) + (w.1.im : ℂ) * Complex.I).re = -w.1.re by simp]
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show -w.1.re < 0 from neg_neg_of_pos hw)
    · exact Complex.exp_ne_zero _⟩

/-- The lift-coordinate evaluation of the pullback of the flat section. The
associated-bundle interpretation is via `AssociatedBundle.pullbackHomeomorph`
and `AssociatedBundle.sectionEquiv`; their apply/mk formulas give `u (L w)`.
The connected covering comparison via `MulActionHom.orbitRelQuotientPullbackHomeomorph`
and `Quotient.instConnectedSpace` is not applicable to the full pulled-back
cover in general: the punctured disk need not surject on the surface fundamental group. -/
noncomputable def transverseDiskPullbackSection {X G Z : Type*} [Group G] [MulAction G X]
    [MetricSpace Z] {ρ : G →* (Z ≃ᵢ Z)} (u : FlatBundleSection ρ X)
    (L : diskHalfCylinder 1 → X) (m : G)
    (hL : ∀ w, L (diskAngularShift 1 w) = m • L w) : DiskSection 1 (ρ m) where
  toFun w := u (L w)
  equivariant w := by rw [hL]; exact u.map_smul' m (L w)

/-- A disk meeting the divisor transversely at a smooth point has bounded,
nonnegative annular energy excess above its positive-meridian model.

For the Dirichlet and subharmonic-distance arguments, harmonicity of the given
slice and the nearby holomorphic slices is KS harmonicity into the completion
(`DiskSection.IsInteriorHarmonic`), not an extra hypothesis. Pluriharmonicity
first gives zero tension into the smooth stratum. Locally a small closed source
disk maps into a small closed convex normal ball of that stratum. Apply
`smooth_harmonic_minimizes_ksEnergy_in_normalBall` there. By stratum convexity
and distance agreement the ball is convex in the completion with the same
metric. Project ambient competitors using `Metric.catZeroProj`:
`Metric.catZeroProj_mem` lands in the ball, `Metric.catZeroProj_eq_self`
preserves the prescribed trace, and `Metric.lipschitzWith_one_catZeroProj`
ensures that energy does not increase. Constant slices minimize directly. -/
theorem transverse_disk_energy_excess {E S : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S] [ConnectedSpace S]
    (_hSurface : Module.finrank ℂ E = 2)
    {Q : SmoothQuasiProjectiveStructure E S} {C : QPCompactification Q}
    {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
    (K : C.PoincareKahler P)
    {X G : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [IsManifold 𝓘(ℝ, E) 1 X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [Group G] [MulAction G X]
    {proj : X → S} (hproj : IsQuotientCoveringMap proj G)
    (_hhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ proj)
    (_hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {g : ℕ} [Fact (2 ≤ g)] (ρ : G →* MappingClassGroup g)
    {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : letI := wpCompletion_isCATZeroSpace g
      IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hgen)
    (k : FlatBundleSection ((mcgCompletionAction g).comp ρ) X)
    (hk : PrototypeLocallyLipschitz E proj
      (k : X → UniformSpace.Completion (TeichmullerSpace g)))
    (u : FlatBundleSection ((mcgCompletionAction g).comp ρ) X)
    (hu : letI := wpCompletion_isCATZeroSpace g
      IsHarmonicSection 𝓘(ℝ, E) u)
    (_hbound : letI := wpCompletion_isCATZeroSpace g
      HasSurfacePrototypeEnergyBound (N := N) hproj hF
        (fun γ => mcgCompletionAction_isSemisimple (ρ γ)) k hk u hu)
    (_hpluri : ∃ (σ : Multicurve g) (hσ : Set.range u.lift ⊆ wpStratum σ),
      let A := wpStratumKahlerData σ
      let T := WPStratumModel A.1
      let Y := wpStratum σ
      letI := A.2.charts
      letI := A.2.properties.complexManifold
      letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, T) y) := ⟨A.2.metric⟩
      letI := A.2.properties.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
      IsKahlerPluriharmonicMap (E := E) (F := T) (fun x : X => (⟨u.lift x, hσ ⟨x, rfl⟩⟩ : Y)))
    (f : transverseUnitDisk → C.analyticSpace)
    (_hf : letI := N.ambientCharts
      MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (ℂ × ℂ)) f)
    (f₀ : C(LocalMonodromyDisc 1, S))
    (_hf₀ : ∀ z : LocalMonodromyDisc 1, C.inclusion (f₀ z) = f ⟨z.1, z.2.1⟩)
    (_htransverse : letI := N.ambientCharts
      let o : transverseUnitDisk := ⟨0, Metric.mem_ball_self zero_lt_one⟩
      ∃ χ : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ),
        f o ∈ χ.source ∧ χ (f o) = 0 ∧
        MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) χ χ.source ∧
        MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) χ.symm χ.target ∧
        (∀ x ∈ χ.source, x ∈ C.boundary ↔ (χ x).2 = 0) ∧
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : transverseUnitDisk => (χ (f z)).2) o ≠ 0)
    (L : C(diskHalfCylinder 1, X))
    (_hLproj : ∀ w, proj (L w) = f₀ (transverseDiskLogProjection w))
    (m : G) (hL : ∀ w, L (diskAngularShift 1 w) = m • L w) :
    letI := wpCompletion_isCATZeroSpace g
    let I := mcgCompletionAction g (ρ m)
    let v := transverseDiskPullbackSection u L m hL
    ∃ hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) v.ambient,
      ∀ R : ℝ, 0 < R → R < 1 → ∃ A : ℝ, ∀ r : ℝ, 0 < r → r < R →
        let e := ksEnergy 𝓘(ℝ, ℂ) hv (diskAnnulusRect r R)
        let excess := e.toReal - circleEnergy I * Real.log (R / r)
        e < ⊤ ∧ 0 ≤ excess ∧ excess ≤ A := by
  sorry