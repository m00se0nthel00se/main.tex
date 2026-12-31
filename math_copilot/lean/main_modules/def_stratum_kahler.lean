-- def_stratum_kahler: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_stratum_kahler_1608427c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson Manifold TauCeti Filter UpperHalfPlane MeasureTheory
open scoped Manifold Bundle ContDiff TauCeti.ComplexManifold Topology MatrixGroups BigOperators

/-- The unpinched points are exactly the image of the WP completion embedding. -/
theorem wpStratum_empty_eq_range (g : ℕ) [Fact (2 ≤ g)] :
    wpStratum (∅ : Multicurve g) = Set.range
      (UniformSpace.Completion.coe' : TeichmullerSpace g → UniformSpace.Completion (TeichmullerSpace g)) :=
  (wpStratumData g).empty_eq_range

theorem wpCompletion_coe_mem_emptyStratum (g : ℕ) [Fact (2 ≤ g)] (x : TeichmullerSpace g) :
    UniformSpace.Completion.coe' x ∈ wpStratum (∅ : Multicurve g) := by
  rw [wpStratum_empty_eq_range]; exact ⟨x, rfl⟩

/-- The completion embedding with codomain restricted to the empty stratum. -/
noncomputable def wpEmptyStratumInclusion (g : ℕ) [Fact (2 ≤ g)]
    (x : TeichmullerSpace g) : wpStratum (∅ : Multicurve g) :=
  ⟨UniformSpace.Completion.coe' x, wpCompletion_coe_mem_emptyStratum g x⟩

theorem wpEmptyStratumInclusion_isometry (g : ℕ) [Fact (2 ≤ g)] :
    Isometry (wpEmptyStratumInclusion g) := fun x y => UniformSpace.Completion.coe_isometry x y

theorem wpEmptyStratumInclusion_surjective (g : ℕ) [Fact (2 ≤ g)] :
    Function.Surjective (wpEmptyStratumInclusion g) := by
  intro x
  obtain ⟨y, hy⟩ := (Set.ext_iff.mp (wpStratum_empty_eq_range g) x.val).mp x.property
  exact ⟨y, Subtype.ext hy⟩

noncomputable def wpEmptyStratumHomeomorph (g : ℕ) [Fact (2 ≤ g)] :
    TeichmullerSpace g ≃ₜ wpStratum (∅ : Multicurve g) :=
  (IsometryEquiv.mk (Equiv.ofBijective (wpEmptyStratumInclusion g)
    ⟨(wpEmptyStratumInclusion_isometry g).injective, wpEmptyStratumInclusion_surjective g⟩)
    (wpEmptyStratumInclusion_isometry g)).toHomeomorph

abbrev WPStratumModel (n : ℕ) := EuclideanSpace ℂ (Fin n)

abbrev WPStratumMetric {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) (n : ℕ)
    [ChartedSpace (WPStratumModel n) (wpStratum σ)] :=
  Bundle.RiemannianMetric (fun x : wpStratum σ => TangentSpace 𝓘(ℝ, WPStratumModel n) x)

/-- The Kähler conditions on a stratum, for the given atlas and tensor. -/
structure WPStratumKahlerProperties {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) (n : ℕ)
    [ChartedSpace (WPStratumModel n) (wpStratum σ)] (metric : WPStratumMetric σ n) where
  complexManifold : IsManifold 𝓘(ℂ, WPStratumModel n) ⊤ (wpStratum σ)
  smooth : letI := IsManifold.restrictScalars ℝ complexManifold
    letI : Bundle.RiemannianBundle (fun x : wpStratum σ => TangentSpace 𝓘(ℝ, WPStratumModel n) x) := ⟨metric⟩
    IsContMDiffRiemannianBundle 𝓘(ℝ, WPStratumModel n) ⊤ (WPStratumModel n)
      (fun x : wpStratum σ => TangentSpace 𝓘(ℝ, WPStratumModel n) x)
  form : letI := complexManifold
    SmoothTwoForm 𝓘(ℝ, WPStratumModel n) (wpStratum σ)
  isKahler : letI := complexManifold
    form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold (WPStratumModel n) (wpStratum σ))
  metric_eq : letI := complexManifold
    ∀ (x : wpStratum σ) (v w : WPStratumModel n),
      metric.inner x v w = form.val x ![v, Complex.I • w]

/-- The atlas and Kähler metric on the metric subtype of a WP stratum. -/
structure WPStratumKahlerData {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) (n : ℕ) where
  charts : ChartedSpace (WPStratumModel n) (wpStratum σ)
  metric : letI := charts; WPStratumMetric σ n
  properties : letI := charts; WPStratumKahlerProperties σ n metric

/-- The Bers atlas transported along the completion embedding. -/
@[instance_reducible] noncomputable def wpEmptyStratumCharts (g : ℕ) [Fact (2 ≤ g)] :
    ChartedSpace (TeichmullerComplexModel g) (wpStratum (∅ : Multicurve g)) where
  atlas := (fun c => (wpEmptyStratumHomeomorph g).symm.transOpenPartialHomeomorph c) ''
    atlas (TeichmullerComplexModel g) (TeichmullerSpace g)
  chartAt x := (wpEmptyStratumHomeomorph g).symm.transOpenPartialHomeomorph
    (chartAt (TeichmullerComplexModel g) ((wpEmptyStratumHomeomorph g).symm x))
  mem_chart_source x := by rw [Homeomorph.transOpenPartialHomeomorph_source]; exact mem_chart_source _ _
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ _, rfl⟩

theorem wpEmptyStratumIsManifold (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    IsManifold 𝓘(ℂ, TeichmullerComplexModel g) ⊤ (wpStratum (∅ : Multicurve g)) := sorry

theorem wpEmptyStratumMetric_contMDiff (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
    let E := TeichmullerComplexModel g
    let I := teichmullerRealModel g
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : wpStratum (∅ : Multicurve g) =>
        @Bundle.TotalSpace.mk' _ (fun y : wpStratum (∅ : Multicurve g) =>
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (E →L[ℝ] E →L[ℝ] ℝ) x
          ((weilPeterssonMetricData g).metric.inner ((wpEmptyStratumHomeomorph g).symm x))) := sorry

theorem wpEmptyStratumInverse_contMDiff (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    ContMDiff (teichmullerRealModel g) (teichmullerRealModel g) (∞ + 1)
      (wpEmptyStratumHomeomorph g).symm := sorry

theorem wpEmptyStratumInverse_mfderiv_injective (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    ∀ x, Function.Injective
      (mfderiv (teichmullerRealModel g) (teichmullerRealModel g) (wpEmptyStratumHomeomorph g).symm x) := sorry

/-- Pull back the original smooth WP metric along the inverse of the completion
embedding onto its range, in the transported Bers atlas. -/
noncomputable def wpEmptyStratumSmoothMetric (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
    Bundle.ContMDiffRiemannianMetric (teichmullerRealModel g) ∞ (TeichmullerComplexModel g)
      (fun x : wpStratum (∅ : Multicurve g) => TangentSpace (teichmullerRealModel g) x) :=
  letI := wpEmptyStratumCharts g
  letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
  (weilPeterssonMetricData g).metric.pullback (wpEmptyStratumHomeomorph g).symm
    (wpEmptyStratumInverse_contMDiff g) (wpEmptyStratumInverse_mfderiv_injective g)

/-- The underlying Riemannian metric of the transported smooth WP metric. -/
noncomputable def wpEmptyStratumMetric (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    WPStratumMetric (∅ : Multicurve g) (3 * g - 3) :=
  letI := wpEmptyStratumCharts g
  letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
  (wpEmptyStratumSmoothMetric g).toRiemannianMetric

/-- The fundamental two-form of the original smooth WP tensor in the Bers atlas.
The sign convention is `ω(v, Jw) = g(v, w)`. -/
noncomputable def wpFundamentalFormData (g : ℕ) [Fact (2 ≤ g)] :
    Subtype (fun (form : SmoothTwoForm (teichmullerRealModel g) (TeichmullerSpace g)) =>
      ∀ (x : TeichmullerSpace g) (v w : TeichmullerComplexModel g),
        form.val x ![v, w] = (weilPeterssonMetricData g).metric.inner x (Complex.I • v) w) := sorry

noncomputable def wpFundamentalForm (g : ℕ) [Fact (2 ≤ g)] :
    SmoothTwoForm (teichmullerRealModel g) (TeichmullerSpace g) :=
  (wpFundamentalFormData g).val

/-- Closedness of the classical WP fundamental form on Teichmüller space. -/
theorem wpFundamentalForm_isClosed (g : ℕ) [Fact (2 ≤ g)] :
    (wpFundamentalForm g).IsClosed := sorry

theorem wpEmptyStratumInverse_contMDiff_complex (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    ContMDiff 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, TeichmullerComplexModel g) ⊤
      (wpEmptyStratumHomeomorph g).symm := sorry

theorem wpEmptyStratumInclusion_contMDiff_complex (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    ContMDiff 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, TeichmullerComplexModel g) ⊤
      (wpEmptyStratumHomeomorph g) := sorry

/-- The inverse of the completion embedding is biholomorphic in the transported Bers atlas. -/
noncomputable def wpEmptyStratumInverseBiholomorph (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    Diffeomorph 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, TeichmullerComplexModel g)
      (wpStratum (∅ : Multicurve g)) (TeichmullerSpace g) ⊤ :=
  letI := wpEmptyStratumCharts g
  ⟨(wpEmptyStratumHomeomorph g).symm.toEquiv,
    wpEmptyStratumInverse_contMDiff_complex g, wpEmptyStratumInclusion_contMDiff_complex g⟩

theorem wpEmptyStratumInverse_isLocalDiffeomorph (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    IsLocalDiffeomorph (teichmullerRealModel g) (teichmullerRealModel g) ∞
      (wpEmptyStratumHomeomorph g).symm := by
  letI := wpEmptyStratumCharts g
  let e := wpEmptyStratumInverseBiholomorph g
  let d : Diffeomorph (teichmullerRealModel g) (teichmullerRealModel g)
      (wpStratum (∅ : Multicurve g)) (TeichmullerSpace g) ∞ :=
    ⟨e.toEquiv, (e.contMDiff.restrictScalars ℝ).of_le le_top,
      (e.symm.contMDiff.restrictScalars ℝ).of_le le_top⟩
  exact d.isLocalDiffeomorph

theorem wpEmptyStratumInverse_mfderiv_complexLinear (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    ∀ (x : wpStratum (∅ : Multicurve g)) (v : TeichmullerComplexModel g),
      let d := mfderiv (teichmullerRealModel g) (teichmullerRealModel g)
        (wpEmptyStratumHomeomorph g).symm x
      let D : TeichmullerComplexModel g → TeichmullerComplexModel g := fun u => d u
      D (Complex.I • v) = Complex.I • D v := sorry

/-- Transport the original WP fundamental form by the same inverse used for the metric. -/
noncomputable def wpEmptyStratumKahlerForm (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
    SmoothTwoForm (teichmullerRealModel g) (wpStratum (∅ : Multicurve g)) :=
  letI := wpEmptyStratumCharts g
  letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
  SmoothForm.mpullback (wpEmptyStratumHomeomorph g).symm
    (wpEmptyStratumInverse_isLocalDiffeomorph g).contMDiff (wpFundamentalForm g)

/-- The fundamental tensor identity follows from the two pullback formulas and
complex linearity of the real differential of the inverse. -/
theorem wpEmptyStratumKahlerForm_metric_eq (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    letI := wpEmptyStratumIsManifold g
    ∀ (x : wpStratum (∅ : Multicurve g)) (v w : TeichmullerComplexModel g),
      (wpEmptyStratumMetric g).inner x v w = (wpEmptyStratumKahlerForm g).val x ![v, Complex.I • w] := sorry

/-- Complex linearity of the inverse differential and the pullback metric give
invariance under `J` and positivity on complex lines. -/
theorem wpEmptyStratumKahlerForm_compatible (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    letI := wpEmptyStratumIsManifold g
    (wpEmptyStratumKahlerForm g).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold (TeichmullerComplexModel g)
        (wpStratum (∅ : Multicurve g))) := sorry

theorem wpEmptyStratumMetric_isContMDiffRiemannianBundle (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
    letI : Bundle.RiemannianBundle (fun x : wpStratum (∅ : Multicurve g) =>
      TangentSpace (teichmullerRealModel g) x) := ⟨wpEmptyStratumMetric g⟩
    IsContMDiffRiemannianBundle (teichmullerRealModel g) ⊤ (TeichmullerComplexModel g)
      (fun x : wpStratum (∅ : Multicurve g) => TangentSpace (teichmullerRealModel g) x) := sorry

noncomputable def wpEmptyStratumKahlerProperties (g : ℕ) [Fact (2 ≤ g)] :
    letI := wpEmptyStratumCharts g
    WPStratumKahlerProperties (∅ : Multicurve g) (3 * g - 3) (wpEmptyStratumMetric g) := by
  letI := wpEmptyStratumCharts g
  letI := wpEmptyStratumIsManifold g
  letI := IsManifold.restrictScalars ℝ (wpEmptyStratumIsManifold g)
  exact {
    complexManifold := wpEmptyStratumIsManifold g
    smooth := wpEmptyStratumMetric_isContMDiffRiemannianBundle g
    form := wpEmptyStratumKahlerForm g
    isKahler := SmoothTwoForm.isKahler_ofComplexManifold_iff.mpr
      ⟨((wpEmptyStratumInverse_isLocalDiffeomorph g).isClosed_mpullback_iff
        (wpEmptyStratumHomeomorph g).symm.surjective).mpr (wpFundamentalForm_isClosed g),
        wpEmptyStratumKahlerForm_compatible g⟩
    metric_eq := wpEmptyStratumKahlerForm_metric_eq g }

noncomputable def wpEmptyStratumKahlerData (g : ℕ) [Fact (2 ≤ g)] :
    WPStratumKahlerData (∅ : Multicurve g) (3 * g - 3) :=
  ⟨wpEmptyStratumCharts g, wpEmptyStratumMetric g, wpEmptyStratumKahlerProperties g⟩

/-- The complement of the geodesic representatives of the label in a marked closed surface. -/
def wpStratumCutSurface {g : ℕ} (S : MarkedClosedSurface g) (σ : Multicurve g) :
    Set (QuotientSurface S.group) :=
  {z | ¬ ∃ (a : Curve g), a ∈ σ.val ∧
    ∃ r : {r : TauCeti.SurfaceGroup.Orientable g 0 // IsEssentialElement r},
      Quotient.mk (unorientedConjSetoid g 0) r = a.val.toEssentialCurve ∧
      z ∈ QuotientSurface.mk S.group '' pslAxis (S.marking r.val : PSL(2, ℝ))}

/-- Markings in the oriented Teichmüller component of the reference cusp surface. -/
def IsWPPuncturedMarking {a b : ℕ} (R S : MarkedBorderedSurface a b 0) : Prop :=
  ∃ e : ℍ ≃ₜ ℍ, IsOrientationPreservingHomeomorph e ∧
    ∀ γ : TauCeti.SurfaceGroup.Orientable a b, ∀ z : ℍ,
      e ((R.marking γ : PSL(2, ℝ)) • z) = (S.marking γ : PSL(2, ℝ)) • e z

abbrev WPPuncturedTeichmullerSpace (a b : ℕ) (R : MarkedBorderedSurface a b 0) :=
  {X : BorderedTeichmullerSpace a b 0 // ∃ S : MarkedBorderedSurface a b 0,
    IsWPPuncturedMarking R S ∧ Quotient.mk (borderedTeichmullerSetoid a b 0) S = X}

/-- The point of the oriented cusp factor represented by a compatible marking. -/
def mkWPPuncturedTeichmuller {a b : ℕ} (R S : MarkedBorderedSurface a b 0)
    (h : IsWPPuncturedMarking R S) : WPPuncturedTeichmullerSpace a b R :=
  ⟨Quotient.mk (borderedTeichmullerSetoid a b 0) S, ⟨S, h, rfl⟩⟩

abbrev WPPuncturedModel (a b : ℕ) := WPStratumModel (fnDim a b)

/-- Bounded hyperbolic holomorphic quadratic differentials on the conjugate of a cusp factor. -/
def IsWPPuncturedBersDifferential {a b : ℕ} (S : MarkedBorderedSurface a b 0)
    (q : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ q teichmullerBersLower ∧
  (∀ z ∉ teichmullerBersLower, q z = 0) ∧
  (∃ C : ℝ, ∀ z ∈ teichmullerBersLower, ‖q z‖ * z.im ^ 2 ≤ C) ∧
  ∀ (γ : S.group) (z : ℂ), z ∈ teichmullerBersLower →
    let m := teichmullerBersLowerAction (γ : PSL(2, ℝ))
    q (m z) * deriv m z ^ 2 = q z

/-- The simultaneous-uniformization Schwarzian with the conjugate base factor fixed. -/
def IsWPPuncturedBersSchwarzian {a b : ℕ} (S T : MarkedBorderedSurface a b 0)
    (q : ℂ → ℂ) : Prop :=
  ∃ f : ℂ ≃ₜ ℂ, ∃ h : ℂ → ℂ,
    Complex.IsQuasiconformalHomeomorph f ∧ DifferentiableOn ℂ f teichmullerBersLower ∧
    DifferentiableOn ℂ h {z | 0 < z.im} ∧ Set.InjOn h {z | 0 < z.im} ∧
    h '' {z | 0 < z.im} = f '' {z | 0 < z.im} ∧
    (∀ a : TauCeti.SurfaceGroup.Orientable a b, ∃ A : SL(2, ℂ),
      let denom := fun w : ℂ => A.val 1 0 * w + A.val 1 1
      let mob := fun w : ℂ => (A.val 0 0 * w + A.val 0 1) / denom w
      (∀ z : ℍ, denom (f (star (↑z : ℂ))) ≠ 0 ∧
        f (star (↑((S.marking a : PSL(2, ℝ)) • z) : ℂ)) = mob (f (star (↑z : ℂ)))) ∧
      (∀ z : ℍ, denom (h (↑z : ℂ)) ≠ 0 ∧
        h (↑((T.marking a : PSL(2, ℝ)) • z) : ℂ) = mob (h (↑z : ℂ)))) ∧
    ∀ z ∈ teichmullerBersLower, q z = PaperLib.Complex.schwarzian f z

/-- A real tangent velocity in punctured Teichmüller space represented by a Beltrami deformation. -/
def IsWPPuncturedBeltramiVelocity {a b : ℕ} {R : MarkedBorderedSurface a b 0}
    [ChartedSpace (WPPuncturedModel a b) (WPPuncturedTeichmullerSpace a b R)]
    (S : MarkedBorderedSurface a b 0) (μ : ℍ → ℂ) (v : WPPuncturedModel a b) : Prop :=
  ∃ (s : ℝ → MarkedBorderedSurface a b 0) (f : ℝ → ℍ ≃ₜ ℍ)
    (hs : ∀ t, IsWPPuncturedMarking R (s t)),
    s 0 = S ∧
    (let c : ℝ → WPPuncturedTeichmullerSpace a b R := fun t => mkWPPuncturedTeichmuller R (s t) (hs t)
     MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, WPPuncturedModel a b) c 0 ∧
       mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WPPuncturedModel a b) c 0 1 = v) ∧
    ∀ᶠ t : ℝ in 𝓝 0,
      (∀ γ : TauCeti.SurfaceGroup.Orientable a b, ∀ z : ℍ,
        f t ((S.marking γ : PSL(2, ℝ)) • z) = ((s t).marking γ : PSL(2, ℝ)) • f t z) ∧
      ∃ (F : ℂ → ℂ) (K : ℝ),
        Complex.IsQuasiconformalHomeomorphOn K F {z | 0 < z.im} {z | 0 < z.im} ∧
        (∀ z : ℍ, F (z : ℂ) = (f t z : ℂ)) ∧
        (∀ᵐ z : ℍ ∂(volume : Measure ℍ), Complex.beltramiCoeff F (z : ℂ) = (t : ℂ) * μ z)

/-- The standard Bers atlas and WP pairing of a punctured factor, tested on the
harmonic representatives of tangent velocities of marked finite-area surfaces. -/
structure WPPuncturedFactorMetric (a b : ℕ) (R : MarkedBorderedSurface a b 0) where
  charts : ChartedSpace (WPPuncturedModel a b) (WPPuncturedTeichmullerSpace a b R)
  complexManifold : letI := charts
    IsManifold 𝓘(ℂ, WPPuncturedModel a b) ⊤ (WPPuncturedTeichmullerSpace a b R)
  metric : letI := charts
    Bundle.RiemannianMetric (fun x : WPPuncturedTeichmullerSpace a b R => TangentSpace 𝓘(ℝ, WPPuncturedModel a b) x)
  metric_smooth : letI := charts
    let E := WPPuncturedModel a b
    let I := 𝓘(ℝ, E)
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : WPPuncturedTeichmullerSpace a b R =>
        @Bundle.TotalSpace.mk' _ (fun y : WPPuncturedTeichmullerSpace a b R =>
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (E →L[ℝ] E →L[ℝ] ℝ) x (metric.inner x))
  bersAtlas :
    ∃ c : OpenPartialHomeomorph (WPPuncturedTeichmullerSpace a b R) (WPPuncturedModel a b),
    c ∈ charts.atlas ∧ c.source = Set.univ ∧
    ∃ L : LinearMap (RingHom.id ℂ) (WPPuncturedModel a b) (ℂ → ℂ),
    Function.Injective L ∧ Set.range L = {q | IsWPPuncturedBersDifferential R q} ∧
    ∀ (T : MarkedBorderedSurface a b 0) (hT : IsWPPuncturedMarking R T),
      IsWPPuncturedBersSchwarzian R T (L (c (mkWPPuncturedTeichmuller R T hT)))
  pointFactor : fnDim a b = 0 → Nonempty (WPPuncturedTeichmullerSpace a b R ≃ₜ PUnit.{1})
  harmonic : letI := charts
    ∀ (S : MarkedBorderedSurface a b 0) (_ : IsWPPuncturedMarking R S) (v : WPPuncturedModel a b), ∃ q : ℍ → ℂ,
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q ∧ Fuchsian.IsAutomorphicQuadDiff4 S.group q ∧
      IsWPPuncturedBeltramiVelocity (R := R) S (Fuchsian.harmonicBeltrami q) v
  pairing : letI := charts
    ∀ (S : MarkedBorderedSurface a b 0) (hS : IsWPPuncturedMarking R S)
      (D : Set ℍ), IsFundamentalDomain S.group D (volume : Measure ℍ) →
    ∀ (q r : ℍ → ℂ) (v w : WPPuncturedModel a b),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q → Fuchsian.IsAutomorphicQuadDiff4 S.group q →
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) r → Fuchsian.IsAutomorphicQuadDiff4 S.group r →
      IsWPPuncturedBeltramiVelocity (R := R) S (Fuchsian.harmonicBeltrami q) v →
      IsWPPuncturedBeltramiVelocity (R := R) S (Fuchsian.harmonicBeltrami r) w →
      metric.inner (mkWPPuncturedTeichmuller R S hS) v w =
        (Fuchsian.weilPeterssonPairing D q r).re

/-- A smooth tangent metric, retaining the atlas and real model so that binary
products can use the library product model verbatim. -/
structure WPSmoothTangentMetric (M : Type) [TopologicalSpace M] where
  E : Type
  normed : NormedAddCommGroup E
  space : letI := normed; NormedSpace ℝ E
  H : Type
  topo : TopologicalSpace H
  model : letI := normed; letI := space; letI := topo; ModelWithCorners ℝ E H
  charts : letI := topo; ChartedSpace H M
  manifold : letI := normed; letI := space; letI := topo; letI := charts
    IsManifold model 1 M
  metric : letI := normed; letI := space; letI := topo; letI := charts
    Bundle.ContMDiffRiemannianMetric model ∞ E (fun x : M => TangentSpace model x)

noncomputable def WPPuncturedFactorMetric.smoothMetric {a b : ℕ} {R : MarkedBorderedSurface a b 0}
    (P : WPPuncturedFactorMetric a b R) : WPSmoothTangentMetric (WPPuncturedTeichmullerSpace a b R) := by
  letI := P.charts
  letI := IsManifold.restrictScalars ℝ P.complexManifold
  exact { E := WPPuncturedModel a b
          normed := inferInstance
          space := inferInstance
          H := WPPuncturedModel a b
          topo := inferInstance
          model := 𝓘(ℝ, WPPuncturedModel a b)
          charts := P.charts
          manifold := inferInstance
          metric := { inner := P.metric.inner
                      symm := P.metric.symm
                      pos := P.metric.pos
                      isVonNBounded := P.metric.isVonNBounded
                      contMDiff := P.metric_smooth } }

noncomputable def WPSmoothTangentMetric.prod {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (P : WPSmoothTangentMetric M) (Q : WPSmoothTangentMetric N) : WPSmoothTangentMetric (M × N) := by
  letI := P.normed; letI := P.space; letI := P.topo; letI := P.charts; letI := P.manifold
  letI := Q.normed; letI := Q.space; letI := Q.topo; letI := Q.charts; letI := Q.manifold
  exact { E := P.E × Q.E
          normed := inferInstance
          space := inferInstance
          H := P.H × Q.H
          topo := inferInstance
          model := P.model.prod Q.model
          charts := @prodChartedSpace P.H P.topo M _ P.charts Q.H Q.topo N _ Q.charts
          manifold := IsManifold.prod M N
          metric := P.metric.prodTangentSpace Q.metric }

set_option backward.isDefEq.respectTransparency false in
noncomputable def wpSmoothVectorSpaceMetric (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x) :=
  let G := riemannianMetricVectorSpace F
  { inner := G.inner
    symm := G.symm
    pos := G.pos
    isVonNBounded := G.isVonNBounded
    contMDiff := G.contMDiff.of_le le_top }

abbrev WPProductPoint := WPStratumModel 0

/-- The zero-dimensional unit of the iterated product. -/
noncomputable def wpProductPointMetric : WPSmoothTangentMetric WPProductPoint where
  E := WPProductPoint
  normed := inferInstance
  space := InnerProductSpace.toNormedSpace
  H := WPProductPoint
  topo := inferInstance
  model := 𝓘(ℝ, WPProductPoint)
  charts := inferInstance
  manifold := inferInstance
  metric := wpSmoothVectorSpaceMetric WPProductPoint

/-- The nested carrier of a finite product, with a point as the empty product. -/
def wpNestedProduct : (n : ℕ) → (Fin n → Type) → Type
  | 0, _ => WPProductPoint
  | n + 1, F => F 0 × wpNestedProduct n (fun i => F i.succ)

instance instWPNestedProductTopology : (n : ℕ) → (F : Fin n → Type) →
    [(i : Fin n) → TopologicalSpace (F i)] → TopologicalSpace (wpNestedProduct n F)
  | 0, _, _ => inferInstanceAs (TopologicalSpace WPProductPoint)
  | n + 1, F, t => @instTopologicalSpaceProd _ _ (t 0)
      (instWPNestedProductTopology n (fun i => F i.succ))

/-- Read a dependent tuple as the corresponding nested tuple. -/
noncomputable def wpNestTuple : (n : ℕ) → (F : Fin n → Type) →
    ((i : Fin n) → F i) → wpNestedProduct n F
  | 0, _, _ => (0 : WPProductPoint)
  | n + 1, F, x => (x 0, wpNestTuple n (fun i => F i.succ) (fun i => x i.succ))

/-- The finite product of the factor metrics, obtained by iterating the binary
smooth tangent-metric product. -/
noncomputable def wpNestedProductMetric : (n : ℕ) → (F : Fin n → Type) →
    [(i : Fin n) → TopologicalSpace (F i)] →
    ((i : Fin n) → WPSmoothTangentMetric (F i)) → WPSmoothTangentMetric (wpNestedProduct n F)
  | 0, _, _, _ => wpProductPointMetric
  | n + 1, F, t, P =>
    (P 0).prod (wpNestedProductMetric n (fun i => F i.succ) (fun i => P i.succ))

/-- The iterated smooth product of the standard punctured WP metrics. -/
noncomputable def wpPuncturedProductMetric {n : ℕ} {a b : Fin n → ℕ}
    {R : ∀ i, MarkedBorderedSurface (a i) (b i) 0}
    (P : ∀ i, WPPuncturedFactorMetric (a i) (b i) (R i)) :=
  wpNestedProductMetric n (fun i => WPPuncturedTeichmullerSpace (a i) (b i) (R i))
    (fun i => (P i).smoothMetric)

/-- Pull back the smooth product metric to the WP stratum in its product complex atlas. -/
noncomputable def wpStratumProductSmoothMetric {g n : ℕ} [Fact (2 ≤ g)] {σ : Multicurve g}
    [ChartedSpace (WPStratumModel n) (wpStratum σ)]
    (hm : IsManifold 𝓘(ℂ, WPStratumModel n) ⊤ (wpStratum σ))
    {M : Type} [TopologicalSpace M] (P : WPSmoothTangentMetric M) (f : wpStratum σ → M)
    (hf : letI := P.normed; letI := P.space; letI := P.topo; letI := P.charts
          ContMDiff 𝓘(ℝ, WPStratumModel n) P.model (∞ + 1) f)
    (hi : letI := P.normed; letI := P.space; letI := P.topo; letI := P.charts
          ∀ x, Function.Injective (mfderiv 𝓘(ℝ, WPStratumModel n) P.model f x)) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, WPStratumModel n) ∞ (WPStratumModel n)
      (fun x : wpStratum σ => TangentSpace 𝓘(ℝ, WPStratumModel n) x) :=
  letI := IsManifold.restrictScalars ℝ hm
  letI := P.normed; letI := P.space; letI := P.topo; letI := P.charts; letI := P.manifold
  P.metric.pullback f hf hi

/-- The marked embedding of a cusp factor's surface group into the closed
surface group, as the stabilizer of a lift of the corresponding cut component.
The equivariant parametrization of the lift respects the surface orientation. -/
noncomputable def IsWPMarkedCutComponent {g a b : ℕ} (S : MarkedClosedSurface g) (σ : Multicurve g)
    (c : ConnectedComponents (wpStratumCutSurface S σ)) (R : MarkedBorderedSurface a b 0)
    (j : TauCeti.SurfaceGroup.Orientable a b →* TauCeti.SurfaceGroup.Orientable g 0) : Prop := by
  classical
  let U := QuotientSurface.mk S.group ⁻¹' wpStratumCutSurface S σ
  exact Function.Injective j ∧ ∃ z₀ ∈ U,
    let V := connectedComponentIn U z₀
    ∃ e : ℍ ≃ₜ V,
      let f : ℍ → ℍ := fun z => (e z).val
      let F : ℂ → ℂ := fun z => if hz : 0 < z.im then (f ⟨z, hz⟩ : ℂ) else 0
      (QuotientSurface.mk S.group '' V =
        Subtype.val '' {y : wpStratumCutSurface S σ | ConnectedComponents.mk y = c}) ∧
      DifferentiableOn ℝ F upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, 0 < LinearMap.det (fderivWithin ℝ F upperHalfPlaneSet z).toLinearMap) ∧
      (∀ γ z, f ((R.marking γ : PSL(2, ℝ)) • z) = (S.marking (j γ) : PSL(2, ℝ)) • f z) ∧
      Set.range j = {γ | (fun z : ℍ => (S.marking γ : PSL(2, ℝ)) • z) '' V = V}

/-- The factor of a noded limit, in marked holonomy coordinates. A representative
of the punctured factor is the algebraic limit of the restricted holonomies of
interior points approaching the node, with conjugation allowed for normalization.
The closure is taken in the product with the pointwise representation topology. -/
def IsWPStratumRestriction {g a b : ℕ} [Fact (2 ≤ g)]
    (x : UniformSpace.Completion (TeichmullerSpace g))
    (j : TauCeti.SurfaceGroup.Orientable a b →* TauCeti.SurfaceGroup.Orientable g 0)
    (T : MarkedBorderedSurface a b 0) : Prop :=
  (x, fun γ => (T.marking γ : PSL(2, ℝ))) ∈ closure
    {p : UniformSpace.Completion (TeichmullerSpace g) ×
        (TauCeti.SurfaceGroup.Orientable a b → PSL(2, ℝ)) |
      ∃ (S : MarkedClosedSurface g) (A : PSL(2, ℝ)),
        p.1 = UniformSpace.Completion.coe' (mkTeichmuller S) ∧
        ∀ γ, p.2 γ = A * (S.marking (j γ) : PSL(2, ℝ)) * A⁻¹}

/-- Product description for a stratum with pinching. The factors are indexed by
components of the cut surface, and the tangent metric is the pullback of their
iterated smooth WP product. -/
structure WPStratumProductData {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) where
  dim : ℕ
  charts : ChartedSpace (WPStratumModel dim) (wpStratum σ)
  complexManifold : letI := charts; IsManifold 𝓘(ℂ, WPStratumModel dim) ⊤ (wpStratum σ)
  reference : MarkedClosedSurface g
  numFactors : ℕ
  component : Fin numFactors ≃ ConnectedComponents (wpStratumCutSurface reference σ)
  genus : Fin numFactors → ℕ
  punctures : Fin numFactors → ℕ
  cuspReference : ∀ i, MarkedBorderedSurface (genus i) (punctures i) 0
  factor : ∀ i, WPPuncturedFactorMetric (genus i) (punctures i) (cuspReference i)
  identifica : ∀ i, ∃ S : MarkedBorderedSurface (genus i) (punctures i) 0,
    Nonempty ({x : wpStratumCutSurface reference σ // ConnectedComponents.mk x = component i} ≃ₜ QuotientSurface S.group)
  inclusion : ∀ i, TauCeti.SurfaceGroup.Orientable (genus i) (punctures i) →*
    TauCeti.SurfaceGroup.Orientable g 0
  inclusion_spec : ∀ i,
    IsWPMarkedCutComponent reference σ (component i) (cuspReference i) (inclusion i)
  product : wpStratum σ ≃ₜ (∀ i : Fin numFactors,
    WPPuncturedTeichmullerSpace (genus i) (punctures i) (cuspReference i))
  product_spec : ∀ (x : wpStratum σ) (i : Fin numFactors)
    (T : MarkedBorderedSurface (genus i) (punctures i) 0)
    (hT : IsWPPuncturedMarking (cuspReference i) T),
    product x i = mkWPPuncturedTeichmuller (cuspReference i) T hT ↔
      IsWPStratumRestriction x.val (inclusion i) T
  holomorphic : letI := charts
    ∀ i, letI := (factor i).charts
    MDifferentiable 𝓘(ℂ, WPStratumModel dim) 𝓘(ℂ, WPPuncturedModel (genus i) (punctures i))
      (fun x => product x i)
  productBiholomorphic : letI := charts
    letI : ∀ i, ChartedSpace (WPPuncturedModel (genus i) (punctures i))
      (WPPuncturedTeichmullerSpace (genus i) (punctures i) (cuspReference i)) := fun i => (factor i).charts
    letI : ChartedSpace (∀ i, WPPuncturedModel (genus i) (punctures i))
      (∀ i, WPPuncturedTeichmullerSpace (genus i) (punctures i) (cuspReference i)) :=
      piChartedSpace (fun i => WPPuncturedModel (genus i) (punctures i))
        (fun i => WPPuncturedTeichmullerSpace (genus i) (punctures i) (cuspReference i))
    ∃ e : Diffeomorph 𝓘(ℂ, WPStratumModel dim)
      𝓘(ℂ, (∀ i, WPPuncturedModel (genus i) (punctures i))) (wpStratum σ)
        (∀ i, WPPuncturedTeichmullerSpace (genus i) (punctures i) (cuspReference i)) ⊤,
      e.toHomeomorph = product
  dimension : dim = ∑ i, fnDim (genus i) (punctures i)
  productContMDiff : letI := charts
    let P := wpPuncturedProductMetric factor
    letI := P.normed; letI := P.space; letI := P.topo; letI := P.charts
    ContMDiff 𝓘(ℝ, WPStratumModel dim) P.model (∞ + 1)
      (fun x => wpNestTuple numFactors _ (product x))
  productInjectiveDerivative : letI := charts
    let P := wpPuncturedProductMetric factor
    letI := P.normed; letI := P.space; letI := P.topo; letI := P.charts
    ∀ x, Function.Injective (mfderiv 𝓘(ℝ, WPStratumModel dim) P.model
      (fun y => wpNestTuple numFactors _ (product y)) x)
  properties : letI := charts
    WPStratumKahlerProperties σ dim
      (wpStratumProductSmoothMetric complexManifold (wpPuncturedProductMetric factor)
        (fun x => wpNestTuple numFactors _ (product x)) productContMDiff
        productInjectiveDerivative).toRiemannianMetric
  productMetric : letI := charts
    let metric := (wpStratumProductSmoothMetric complexManifold (wpPuncturedProductMetric factor)
        (fun x => wpNestTuple numFactors _ (product x)) productContMDiff
        productInjectiveDerivative).toRiemannianMetric
    ∀ (x : wpStratum σ) (v w : WPStratumModel dim),
      metric.inner x v w = ∑ i : Fin numFactors,
        letI := (factor i).charts
        let d := mfderiv 𝓘(ℝ, WPStratumModel dim) 𝓘(ℝ, WPPuncturedModel (genus i) (punctures i))
          (fun y => product y i) x
        (factor i).metric.inner (product x i) (d v) (d w)

noncomputable def WPStratumProductData.data {g : ℕ} [Fact (2 ≤ g)] {σ : Multicurve g}
    (P : WPStratumProductData σ) : WPStratumKahlerData σ P.dim :=
  letI : ChartedSpace (WPStratumModel P.dim) (wpStratum σ) := P.charts
  letI := IsManifold.restrictScalars ℝ P.complexManifold
  let G := wpStratumProductSmoothMetric (σ := σ) (n := P.dim) P.complexManifold
    (wpPuncturedProductMetric P.factor) (fun x => wpNestTuple P.numFactors _ (P.product x))
    P.productContMDiff P.productInjectiveDerivative
  let metric : WPStratumMetric σ P.dim := G.toRiemannianMetric
  ⟨P.charts, metric, P.properties⟩

noncomputable def wpNonemptyStratumKahlerData {g : ℕ} [Fact (2 ≤ g)]
    (σ : Multicurve g) (_h : σ ≠ ∅) : WPStratumProductData σ := sorry

/-- Kähler geometry on every stratum, with the empty-label geometry defined by
transport of the original Teichmüller atlas and smooth Weil–Petersson metric. -/
noncomputable def wpStratumKahlerData {g : ℕ} [Fact (2 ≤ g)]
    (σ : Multicurve g) : Σ n, WPStratumKahlerData σ n := by
  classical
  exact if h : σ = ∅ then h.symm ▸ ⟨3 * g - 3, wpEmptyStratumKahlerData g⟩
    else let P := wpNonemptyStratumKahlerData σ h; ⟨P.dim, P.data⟩