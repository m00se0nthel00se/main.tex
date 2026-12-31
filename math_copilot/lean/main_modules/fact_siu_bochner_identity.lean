-- fact_siu_bochner_identity: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_siu_bochner_identity_edac3dd3) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff BigOperators Matrix TauCeti.ComplexManifold
open Manifold TauCeti Bundle

/-- Inverse holomorphic chart in the specified model coordinates. -/
noncomputable def siuBochnerChartInv {n : ℕ} {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : M) (z : Fin n → ℂ) : M :=
  (extChartAt 𝓘(ℂ, E) x).symm (e.symm z)

/-- Real metric written as a Hermitian matrix, so ω has coefficients (i/2)g. -/
noncomputable def siuBochnerHermitian {n : ℕ} {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (om : SmoothTwoForm 𝓘(ℝ, E) M) (e : E ≃L[ℂ] (Fin n → ℂ)) (x : M)
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let L := mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) (siuBochnerChartInv e x) z
  let v := fun j : Fin n => L (Pi.single j 1)
  let q := om.val (siuBochnerChartInv e x z)
  fun j k => (q ![v j, Complex.I • v k] : ℂ) - Complex.I * (q ![v j, v k] : ℂ)

/-- Coefficients evaluated on tuples of holomorphic and antiholomorphic coordinate vectors. -/
abbrev SiuBochnerForm (n m p : ℕ) :=
  (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → Fin m → ℂ

/-- Select one bidegree of the differential, with `true` selecting the antiholomorphic part. -/
noncomputable def siuBochnerDifferential {n m : ℕ} (bar : Bool)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) : SiuBochnerForm n m 1 :=
  fun x t =>
    let D := pluriharmonicDifferential (fun j : Fin n => Pi.single j (1 : ℂ)) f x
    match t 0 with
    | .inl j => if bar then 0 else D (.inl j)
    | .inr j => if bar then D (.inr j) else 0

/-- Coefficient of e_b in the Chern (Kähler Levi-Civita) derivative ∇_(e_c)e_a. -/
noncomputable def siuBochnerChristoffel {m : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m → ℂ) (c a b : Fin m) : ℂ :=
  ∑ j, (h x)⁻¹ j b * pluriharmonicWirtinger (fun k : Fin m => Pi.single k (1 : ℂ))
    (fun z => h z a j) x (.inl c)

/-- Exterior covariant differentiation in the specified added type of slot. -/
noncomputable def siuBochnerExteriorCovariantPart {n m p : ℕ} (bar : Bool)
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) (a : SiuBochnerForm n m p) : SiuBochnerForm n m (p + 1) :=
  fun x t b =>
    let e := fun j : Fin n => Pi.single j (1 : ℂ)
    let Γ := pluriharmonicPullbackConnection e f (siuBochnerChristoffel h)
    ∑ i : Fin (p + 1), (-1 : ℂ) ^ i.val *
      (let D := pluriharmonicCovariantDerivative e Γ (fun y => a y (t ∘ i.succAbove)) x
       match t i with
       | .inl j => if bar then 0 else D (.inl j) b
       | .inr j => if bar then D (.inr j) b else 0)

/-- The action of the (1,1)-part of R = −∇². -/
noncomputable def siuBochnerMixedCurvature {n m p : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) (a : SiuBochnerForm n m p) :
    SiuBochnerForm n m (p + 2) :=
  fun x t b => -(siuBochnerExteriorCovariantPart false h f
      (siuBochnerExteriorCovariantPart true h f a) x t b +
    siuBochnerExteriorCovariantPart true h f
      (siuBochnerExteriorCovariantPart false h f a) x t b)

/-- Full curvature action with the convention R = −∇². -/
noncomputable def siuBochnerCurvature {n m p : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) (a : SiuBochnerForm n m p) :
    SiuBochnerForm n m (p + 2) :=
  fun x t b => siuBochnerMixedCurvature h f a x t b -
    (siuBochnerExteriorCovariantPart false h f
      (siuBochnerExteriorCovariantPart false h f a) x t b +
    siuBochnerExteriorCovariantPart true h f
      (siuBochnerExteriorCovariantPart true h f a) x t b)

/-- Scalar exterior differentiation in the specified added type of slot. -/
noncomputable def siuBochnerScalarExterior {n p : ℕ} (bar : Bool)
    (a : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ)
    (x : Fin n → ℂ) (t : Fin (p + 1) → Sum (Fin n) (Fin n)) : ℂ :=
  ∑ i : Fin (p + 1), (-1 : ℂ) ^ i.val *
    (let D := pluriharmonicWirtinger (fun j : Fin n => Pi.single j (1 : ℂ))
        (fun y => a y (t ∘ i.succAbove)) x
     match t i with
     | .inl j => if bar then 0 else D (.inl j)
     | .inr j => if bar then D (.inr j) else 0)

/-- Hermitian wedge pairing; conjugation interchanges the source direction types. -/
noncomputable def siuBochnerPairing {n m p q : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) (a : SiuBochnerForm n m p) (b : SiuBochnerForm n m q)
    (x : Fin n → ℂ) (t : Fin (p + q) → Sum (Fin n) (Fin n)) : ℂ :=
  pluriharmonicFormPairing (h (f x))
    (fun (v : (Fin p → Sum (Fin n) (Fin n)) → ℂ)
         (w : (Fin q → Sum (Fin n) (Fin n)) → ℂ) =>
      (∑ σ : Equiv.Perm (Fin (p + q)), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        v (fun j => t (σ (Fin.castAdd q j))) *
        star (w (fun j => (t (σ (Fin.natAdd p j))).swap))) /
        ((p.factorial : ℂ) * (q.factorial : ℂ)))
    (fun j s => a x s j) (fun j s => b x s j)

/-- Kähler two-form evaluated on complexified coordinate vectors. -/
noncomputable def siuBochnerOmega {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ)
    (a b : Sum (Fin n) (Fin n)) : ℂ :=
  match a, b with
  | .inl j, .inr k => (Complex.I / 2) * g j k
  | .inr k, .inl j => -((Complex.I / 2) * g j k)
  | _, _ => 0

/-- Wedge a scalar p-form with ω^r/r!, using their alternating evaluations. -/
noncomputable def siuBochnerWedgeKahler {n p r d : ℕ} (hd : p + 2 * r = d)
    (g : Matrix (Fin n) (Fin n) ℂ) (a : (Fin p → Sum (Fin n) (Fin n)) → ℂ)
    (t : Fin d → Sum (Fin n) (Fin n)) : ℂ :=
  (∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
    a (fun i => t (σ ⟨i.val, by have := i.isLt; omega⟩)) *
    ∏ k : Fin r, siuBochnerOmega g
      (t (σ ⟨p + 2 * k.val, by have := k.isLt; omega⟩))
      (t (σ ⟨p + 2 * k.val + 1, by have := k.isLt; omega⟩))) /
    ((p.factorial : ℂ) * (2 : ℂ) ^ r * (r.factorial : ℂ))

noncomputable def siuBochnerVolume {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin (2 * n) → Sum (Fin n) (Fin n)) : ℂ :=
  siuBochnerWedgeKahler (p := 0) (r := n) (by omega) g (fun _ => 1) t

/-- The negative quartic curvature form in Siu's contraction, before wedging with ω. -/
noncomputable def siuBochnerQuartic {n m : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) (x : Fin n → ℂ)
    (t : Fin 4 → Sum (Fin n) (Fin n)) : ℂ :=
  let α := siuBochnerDifferential false f
  let β := siuBochnerDifferential true f
  let R := siuCurvatureCoeffs h (f x)
  let S : ℂ := ∑ σ : Equiv.Perm (Fin 4), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
    (∑ i, ∑ j, ∑ l, ∑ k, R i j l k *
      α x (fun _ => t (σ 0)) l * star (α x (fun _ => (t (σ 1)).swap) k) *
      β x (fun _ => t (σ 2)) i * star (β x (fun _ => (t (σ 3)).swap) j))
  show ℂ from -S

/-- The real coefficient of the negative quartic wedge relative to ω^(d+2)/(d+2)!. -/
noncomputable def siuBochnerQ {d m : ℕ}
    (g : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin (d + 2) → ℂ) → (Fin m → ℂ)) (x : Fin (d + 2) → ℂ) : ℝ :=
  let t : Fin (2 * (d + 2)) → Sum (Fin (d + 2)) (Fin (d + 2)) := fun j =>
    let k : Fin (d + 2) := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then .inl k else .inr k
  (siuBochnerWedgeKahler (r := d) (by omega) g (siuBochnerQuartic h f x) t /
    siuBochnerVolume g t).re

noncomputable def siuBochnerTrace {n m : ℕ} (g : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → Fin n → Fin m → ℂ) : Fin m → ℂ :=
  fun b => ∑ j, ∑ k, g⁻¹ k j * a j k b

noncomputable def siuBochnerFiberNormSq {m : ℕ} (h : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℂ) : ℝ :=
  (∑ a, ∑ b, h a b * v a * star (v b)).re

noncomputable def siuBochnerMixedNormSq {n m : ℕ} (g : Matrix (Fin n) (Fin n) ℂ)
    (h : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → Fin n → Fin m → ℂ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, ∑ b, ∑ c,
    g⁻¹ j i * g⁻¹ k l * h b c * a i k b * star (a j l c)).re

/-- Alternating evaluation of an E'-valued (1,1)-form given its mixed coefficients. -/
noncomputable def siuBochnerMixedForm {n m : ℕ}
    (a : (Fin n → ℂ) → Fin n → Fin n → Fin m → ℂ) : SiuBochnerForm n m 2 :=
  fun z t => match t 0, t 1 with
    | .inl j, .inr k => a z j k
    | .inr k, .inl j => -a z j k
    | _, _ => 0

variable {E F M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  [IsManifold 𝓘(ℂ, F) ⊤ Y] {n m d : ℕ}

/-- The expression of the map in the holomorphic coordinate charts at x and u x. -/
noncomputable def siuBochnerMapCoords (e : E ≃L[ℂ] (Fin n → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (x : M) (z : Fin n → ℂ) : Fin m → ℂ :=
  b (extChartAt 𝓘(ℂ, F) (u x) (u (siuBochnerChartInv e x z)))

/-- Raw (2,2)-identity, with the mixed part of curvature. The full curvature gives the
same pairing, as evaluated on every tuple of complexified coordinate directions. -/
theorem siu_bochner_raw (om : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hω : om.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (_hη : η.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F Y))
    (_hn : 2 ≤ n) (e : E ≃L[ℂ] (Fin n → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (x : M) :
    let f := siuBochnerMapCoords e b u x
    let h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ :=
      fun y i j => siuBochnerHermitian η b (u x) y i j / 2
    let z := e (extChartAt 𝓘(ℂ, E) x x)
    let ψ := siuBochnerDifferential true f
    let A := siuBochnerExteriorCovariantPart false h f ψ
    ∀ t : Fin 4 → Sum (Fin n) (Fin n),
      -siuBochnerScalarExterior false
        (siuBochnerScalarExterior true (siuBochnerPairing h f ψ ψ)) z t =
      siuBochnerPairing h f A A z t +
        siuBochnerPairing h f ψ (siuBochnerMixedCurvature h f ψ) z t ∧
      siuBochnerPairing h f ψ (siuBochnerMixedCurvature h f ψ) z t =
        siuBochnerPairing h f ψ (siuBochnerCurvature h f ψ) z t := by
  sorry

/-- The contracted curvature term and the defining scalar-volume relation for Q. -/
theorem siu_bochner_curvature_contraction (om : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hω : om.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hY : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y) (_hη : IsSiuKahlerMetric hY η)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (x : M) :
    let f := siuBochnerMapCoords e b u x
    let h := siuMetricCoeffs hY b (u x)
    let z := e (extChartAt 𝓘(ℂ, E) x x)
    let g := siuBochnerHermitian om e x z
    let ψ := siuBochnerDifferential true f
    let Q := siuBochnerQ g h f z
    ∀ t : Fin (2 * (d + 2)) → Sum (Fin (d + 2)) (Fin (d + 2)),
      siuBochnerWedgeKahler (r := d) (by omega) g
        (siuBochnerPairing h f ψ (siuBochnerCurvature h f ψ) z) t =
        -(Q : ℂ) * siuBochnerVolume g t ∧
      (Q : ℂ) * siuBochnerVolume g t =
        siuBochnerWedgeKahler (r := d) (by omega) g (siuBochnerQuartic h f z) t := by
  sorry

/-- Norm normalization for the wedge pairing of E'-valued (1,1)-forms. -/
theorem siu_bochner_pairing_norm (om : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hω : om.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (_hη : η.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F Y))
    (hn : 2 ≤ n) (e : E ≃L[ℂ] (Fin n → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (x : M)
    (a : (Fin n → ℂ) → Fin n → Fin n → Fin m → ℂ) :
    let f := siuBochnerMapCoords e b u x
    let h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ :=
      fun y i j => siuBochnerHermitian η b (u x) y i j / 2
    let z := e (extChartAt 𝓘(ℂ, E) x x)
    let g := siuBochnerHermitian om e x z
    let φ := siuBochnerMixedForm a
    ∀ t : Fin (2 * n) → Sum (Fin n) (Fin n),
      -siuBochnerWedgeKahler (r := n - 2) (by omega) g (siuBochnerPairing h f φ φ z) t =
        4 * ((siuBochnerMixedNormSq g (h (f z)) (a z) -
          siuBochnerFiberNormSq (h (f z)) (siuBochnerTrace g (a z)) : ℝ) : ℂ) *
          siuBochnerVolume g t := by
  sorry

/-- The wedged identity for a harmonic map. The conjugate-map pairing is obtained
by conjugating the ∂u pairing (including the interchange of the source types). -/
theorem siu_bochner_identity
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : Y => TangentSpace 𝓘(ℝ, F) y)]
    (om : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hω : IsSiuKahlerMetric (RiemannianBundle.g (E := fun x : M => TangentSpace 𝓘(ℝ, E) x)) om)
    (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (_hη : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) η)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (_hh : TauCeti.Manifold.IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, F) u) (x : M) :
    let f := siuBochnerMapCoords e b u x
    let hY := RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)
    let h := siuMetricCoeffs hY b (u x)
    let z := e (extChartAt 𝓘(ℂ, E) x x)
    let g := siuBochnerHermitian om e x z
    let ψ := siuBochnerDifferential true f
    let α := siuBochnerDifferential false f
    let a := pluriharmonicMixedDerivative (fun j : Fin (d + 2) => Pi.single j (1 : ℂ))
      f (siuBochnerChristoffel h) z
    let Q := siuBochnerQ g h f z
    ∀ t : Fin (2 * (d + 2)) → Sum (Fin (d + 2)) (Fin (d + 2)),
      let W := fun p : (Fin 4 → Sum (Fin (d + 2)) (Fin (d + 2))) → ℂ =>
        siuBochnerWedgeKahler (r := d) (by omega) g p t
      let L := (4 * (siuBochnerMixedNormSq g (h (f z)) a : ℂ) + Q) * siuBochnerVolume g t
      W (siuBochnerScalarExterior false
        (siuBochnerScalarExterior true (siuBochnerPairing h f ψ ψ)) z) = L ∧
      L = W (siuBochnerScalarExterior false (siuBochnerScalarExterior true
        (fun y s => star (siuBochnerPairing h f α α y (fun j => (s j).swap)))) z) := by
  sorry