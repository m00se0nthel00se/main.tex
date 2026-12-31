-- fact_ks_slice_energy: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_slice_energy_6f173a18) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter Set
open scoped ENNReal Manifold BigOperators Topology

local instance ksSliceContinuousMetric {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsContinuousRiemannianBundle E (fun x : E => TangentSpace (𝓘(ℝ, E)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := 1)

/-- The polydisk in the Euclidean (square-sum norm) model of complex coordinate space. -/
def ksPolydisk {n : ℕ} (r : Fin n → ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ∀ j, x j ∈ Metric.ball (0 : ℂ) (r j)}

def ksComplementaryPolydisk {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    Set (EuclideanSpace ℂ {j : Fin n // j ≠ i}) :=
  {w | ∀ j : {j : Fin n // j ≠ i}, w j ∈ Metric.ball (0 : ℂ) (r j)}

/-- Insert the disk coordinate into the complementary coordinates. -/
def ksInsertDiskCoordinate {n : ℕ} (i : Fin n)
    (w : EuclideanSpace ℂ {j : Fin n // j ≠ i}) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => if h : j = i then z else w ⟨j, h⟩)

def ksDiskSlice {n : ℕ} {Z : Type*} (f : EuclideanSpace ℂ (Fin n) → Z)
    (i : Fin n) (w : EuclideanSpace ℂ {j : Fin n // j ≠ i}) : ℂ → Z :=
  fun z => f (ksInsertDiskCoordinate i w z)

/-- Sum of the squared KS speeds in the real and imaginary directions of coordinate `i`. -/
noncomputable def ksCoordinatePairDensity {n : ℕ} {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {r : Fin n → ℝ} {f : EuclideanSpace ℂ (Fin n) → Z}
    (hf : HasFiniteKSEnergy (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) (ksPolydisk r) f)
    (i : Fin n) (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  let p := (ksPullbackTensor (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) hf.localEnergy).form x
  ksDirectionalEnergy p (WithLp.toLp 2 (fun j : Fin n => if j = i then (1 : ℂ) else 0)) +
    ksDirectionalEnergy p (WithLp.toLp 2 (fun j : Fin n => if j = i then Complex.I else 0))

/-- Totalize the energy of a slice by zero off the set of finite-energy parameters. -/
noncomputable def ksDiskSliceEnergy {n : ℕ} {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (r : Fin n → ℝ) (f : EuclideanSpace ℂ (Fin n) → Z)
    (i : Fin n) (w : EuclideanSpace ℂ {j : Fin n // j ≠ i}) : ℝ≥0∞ := by
  classical
  exact if h : HasFiniteKSEnergy (𝓘(ℝ, ℂ)) (Metric.ball 0 (r i)) (ksDiskSlice f i w)
    then ksEnergy (𝓘(ℝ, ℂ)) h.localEnergy (Metric.ball 0 (r i)) else 0

/-- KS §1.9 on the polydisk: in either real direction of a complex coordinate,
a Sobolev representative is absolutely continuous on compact segments of almost
all parallel lines, with the stated squared metric speed. -/
theorem ks_polydisk_coordinateLines {n : ℕ} {Z F : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {r : Fin n → ℝ} {f : EuclideanSpace ℂ (Fin n) → Z}
    (hf : HasFiniteKSEnergy (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) (ksPolydisk r) f)
    (i : Fin n) (imaginary : Bool) (A : (F × ℝ) ≃L[ℝ] EuclideanSpace ℂ (Fin n))
    (hA : A (0, 1) = WithLp.toLp 2 (fun j : Fin n =>
      if j = i then (if imaginary then Complex.I else (1 : ℂ)) else 0)) :
    ∃ f' : EuclideanSpace ℂ (Fin n) → Z,
      f' =ᵐ[(riemannianVolume (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) _).restrict (ksPolydisk r)] f ∧
      (ContinuousOn f (ksPolydisk r) → f' = f) ∧
      ∀ᵐ w ∂(volume : Measure F),
        let J := {t : ℝ | A (w, t) ∈ ksPolydisk r}
        let c : ℝ → Z := fun t => f' (A (w, t))
        (∀ u v : ℝ, u ≤ v → Icc u v ⊆ J → ∃ m : ℝ → ℝ,
          IntegrableOn m (Icc u v) ∧ ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
            s ≤ t → dist (c s) (c t) ≤ ∫ q in Icc s t, m q) ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict J,
          ∃ speed : ℝ, Tendsto (fun h : ℝ => dist (c (t + h)) (c t) / |h|) (𝓝[≠] 0) (𝓝 speed) ∧
            speed ^ 2 = ksDirectionalEnergy
              ((ksPullbackTensor (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) hf.localEnergy).form (A (w, t)))
              (A (0, 1))) := by
  sorry

/-- KS Theorem 2.3.2 (2.3vi): the energy density is the sum of the squared
speeds in a Euclidean orthonormal frame. Finite energy of disk slices, their
coordinate-pair density identity, and the total-energy decomposition are
subsequent deductions, using `MeasureTheory.lintegral_prod` or
`MeasureTheory.integral_prod` for the product integration step. -/
theorem ks_polydisk_energyDensity_trace {n : ℕ} {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {r : Fin n → ℝ} {f : EuclideanSpace ℂ (Fin n) → Z}
    (hf : HasFiniteKSEnergy (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) (ksPolydisk r) f)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℂ (Fin n))) :
    ∀ᵐ x ∂(riemannianVolume (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) _).restrict (ksPolydisk r),
      ksEnergyDensity (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) hf.localEnergy x =
        ∑ k : ι, ksDirectionalEnergy
          ((ksPullbackTensor (𝓘(ℝ, EuclideanSpace ℂ (Fin n))) hf.localEnergy).form x) (b k) := by
  sorry