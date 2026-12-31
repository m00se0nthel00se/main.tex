-- fact_stratum_nonpositive: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_stratum_nonpositive_2622b5f4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti Manifold Bundle LieGroup
open scoped Manifold ContDiff Bundle BigOperators TauCeti.ComplexManifold

/-- Package the actual stratum tensor with its smoothness proof. -/
noncomputable def WPStratumKahlerData.smoothMetric {g d : ℕ} [Fact (2 ≤ g)]
    {σ : Multicurve g} (K : WPStratumKahlerData σ d) :
    letI := K.charts
    letI := IsManifold.restrictScalars ℝ K.properties.complexManifold
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, WPStratumModel d) ∞ (WPStratumModel d)
      (fun x : wpStratum σ => TangentSpace 𝓘(ℝ, WPStratumModel d) x) :=
  letI := K.charts
  letI := IsManifold.restrictScalars ℝ K.properties.complexManifold
  letI : Bundle.RiemannianBundle (fun x : wpStratum σ => TangentSpace 𝓘(ℝ, WPStratumModel d) x) := ⟨K.metric⟩
  letI := K.properties.smooth
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, WPStratumModel d)) (n := ⊤) (F := WPStratumModel d)).ofLE le_top

/-- The smooth Kähler data for a punctured factor, with its chosen WP atlas. -/
abbrev WPPuncturedFactorMetric.KahlerPair {h n : ℕ} {R : MarkedBorderedSurface h n 0}
    (F : WPPuncturedFactorMetric h n R) :=
  letI := F.charts
  letI := F.complexManifold
  PoincareKahlerPair (WPPuncturedModel h n) (WPPuncturedTeichmullerSpace h n R)

/-- The types of hyperbolic components have nonnegative complex dimension. -/
theorem wpPunctured_complexity_of_hyperbolic (h n : ℕ) (hh : 2 < 2 * h + n) :
    3 ≤ 3 * h + n ∧ (3 * h + n = 3 ↔ h = 0 ∧ n = 3) := by
  sorry

/-- The thrice-punctured sphere has a one-point Teichmüller space. -/
theorem wpPunctured_pairOfPants_unique (R : MarkedBorderedSurface 0 3 0) :
    Nonempty (Unique (WPPuncturedTeichmullerSpace 0 3 R)) := by
  sorry

/-- Schumacher's strong negativity theorem for positive-dimensional WP factors. -/
theorem wpPunctured_siuStronglyNegative (h n : ℕ) (hc : 3 < 3 * h + n)
    {R : MarkedBorderedSurface h n 0} (F : WPPuncturedFactorMetric h n R) :
    letI := F.charts
    letI := F.complexManifold
    ∀ (x : WPPuncturedTeichmullerSpace h n R)
      (e : WPPuncturedModel h n ≃L[ℂ] (Fin (fnDim h n) → ℂ)),
      IsSiuStronglyNegativeAt F.metric e x := by
  sorry

/-- In product holomorphic coordinates, the product metric has the factor
Hermitian matrices as diagonal blocks. The equivalence orders the coordinate blocks. -/
noncomputable def siuProductMetricCoeffs {m N : ℕ} {d : Fin m → ℕ}
    (b : Fin N ≃ (Σ i, Fin (d i)))
    (H : ∀ i, (Fin (d i) → ℂ) → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k => Matrix.blockDiagonal' (fun i => H i (fun a => z (b.symm ⟨i, a⟩))) (b j) (b k)

/-- Siu's product formula in the product of holomorphic coordinate charts. -/
theorem siuCurvatureValue_product {m N : ℕ} {d : Fin m → ℕ}
    {E M : Fin m → Type*} (add : ∀ i, NormedAddCommGroup (E i))
    (top : ∀ i, TopologicalSpace (M i)) :
    letI := add
    letI := top
    ∀ (scalar : ∀ i, NormedSpace ℂ (E i)) (charts : ∀ i, ChartedSpace (E i) (M i)),
    letI := scalar
    letI := charts
    ∀ (hE : ∀ i, FiniteDimensional ℂ (E i)) (hM : ∀ i, IsManifold 𝓘(ℂ, E i) ⊤ (M i)),
    letI := hE
    letI := hM
    ∀ (form : ∀ i, SmoothTwoForm 𝓘(ℝ, E i) (M i))
      (k : ∀ i, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E i) ∞ (E i)
        (fun y : M i => TangentSpace 𝓘(ℝ, E i) y)),
    (∀ i, (form i).IsKahler (SmoothAlmostComplexStructure.ofComplexManifold (E i) (M i))) →
    (∀ i (y : M i) (v w : E i), (k i).inner y v w = (form i).val y ![v, Complex.I • w]) →
    ∀ (x : ∀ i, M i) (e : ∀ i, E i ≃L[ℂ] (Fin (d i) → ℂ)) (b : Fin N ≃ (Σ i, Fin (d i))),
    let H := fun i => siuMetricCoeffs (k i).toRiemannianMetric (e i) (x i)
    let p := fun i => e i (extChartAt 𝓘(ℂ, E i) (x i) (x i))
    let z := fun j => p (b j).1 (b j).2
    let R := siuCurvatureCoeffs (siuProductMetricCoeffs b H) z
    let proj := fun (V : Fin N → ℂ) i (a : Fin (d i)) => V (b.symm ⟨i, a⟩)
    (∀ A B C D : Fin N → ℂ,
      siuCurvatureValue R (siuTestTensor A B C D) =
        ∑ i, siuCurvatureValue (siuKahlerCurvatureAt (k i).toRiemannianMetric (e i) (x i))
          (siuTestTensor (proj A i) (proj B i) (proj C i) (proj D i))) ∧
    ((∀ i, IsSiuStronglyNonpositiveAt (k i).toRiemannianMetric (e i) (x i)) →
      IsSiuStronglyNonpositive R) := by
  sorry

/-- In particular, products of standard punctured WP factors are strongly nonpositive. -/
theorem wpPuncturedProduct_siuStronglyNonpositive {m N : ℕ} (h n : Fin m → ℕ)
    (hh : ∀ i, 2 < 2 * h i + n i)
    {R : ∀ i, MarkedBorderedSurface (h i) (n i) 0}
    (F : ∀ i, WPPuncturedFactorMetric (h i) (n i) (R i)) :
    letI := fun i => (F i).charts
    letI := fun i => (F i).complexManifold
    ∀ (x : ∀ i, WPPuncturedTeichmullerSpace (h i) (n i) (R i))
      (e : ∀ i, WPPuncturedModel (h i) (n i) ≃L[ℂ] (Fin (fnDim (h i) (n i)) → ℂ))
      (b : Fin N ≃ (Σ i, Fin (fnDim (h i) (n i)))),
    let H := fun i => siuMetricCoeffs (F i).metric (e i) (x i)
    let p := fun i => e i (extChartAt 𝓘(ℂ, WPPuncturedModel (h i) (n i)) (x i) (x i))
    let z := fun j => p (b j).1 (b j).2
    IsSiuStronglyNonpositive (siuCurvatureCoeffs (siuProductMetricCoeffs b H) z) := by
  sorry