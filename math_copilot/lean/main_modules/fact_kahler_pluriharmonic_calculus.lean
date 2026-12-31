-- fact_kahler_pluriharmonic_calculus: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kahler_pluriharmonic_calculus_4f04a73a) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff BigOperators TauCeti TauCeti.ComplexManifold
open TauCeti TauCeti.Manifold Bundle TopologicalSpace

variable {m n k : ℕ}

/-- Holomorphic source and real target coordinates for the complexified pullback connection. -/
structure PullbackConnectionCoordinates (m n : ℕ) where
  map : (Fin m → ℂ) → (Fin n → ℝ)
  metric : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  point : Fin m → ℂ

abbrev PullbackFormCoeffs (m p : ℕ) (V : Type*) :=
  (Fin m → ℂ) → (Fin p → Fin m ⊕ Fin m) → V

/-- Levi-Civita Christoffel symbols in the real coordinate frame, output index last. -/
noncomputable def pullbackRealChristoffel (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) (a b d : Fin n) : ℝ :=
  let D := fun i j l => fderiv ℝ (fun w => g w j l) y (Pi.single i 1)
  (2 : ℝ)⁻¹ * ∑ l, ((g y)⁻¹) d l * (D a b l + D b a l - D l a b)

noncomputable def pullbackDirectionDerivative
    (f : (Fin m → ℂ) → (Fin n → ℂ)) (z : Fin m → ℂ) (t : Fin m ⊕ Fin m) : Fin n → ℂ :=
  fun d => pluriharmonicWirtinger (fun j : Fin m => Pi.single j (1 : ℂ)) (fun w => f w d) z t

/-- `some true` selects the holomorphic directions and `some false` the antiholomorphic ones. -/
def pullbackSelectDirection (part : Option Bool) (t : Fin m ⊕ Fin m) : Bool :=
  match part with
  | none => true
  | some hol => t.elim (fun _ => hol) (fun _ => !hol)

noncomputable def pullbackDifferential (c : PullbackConnectionCoordinates m n) (part : Option Bool) :
    PullbackFormCoeffs m 1 (Fin n → ℂ) :=
  fun z t => if pullbackSelectDirection part (t 0) then
    pullbackDirectionDerivative (fun w j => (c.map w j : ℂ)) z (t 0) else 0

/-- Exterior covariant derivative, using the signed omission formula and the
complex-linear extension of the real pullback connection. -/
noncomputable def pullbackCovExterior {p : ℕ} (c : PullbackConnectionCoordinates m n)
    (part : Option Bool) (a : PullbackFormCoeffs m p (Fin n → ℂ)) :
    PullbackFormCoeffs m (p+1) (Fin n → ℂ) :=
  fun z t => ∑ i : Fin (p+1),
    if pullbackSelectDirection part (t i) then
      let v := fun w => a w (i.removeNth t)
      let df := pullbackDirectionDerivative (fun w j => (c.map w j : ℂ)) z (t i)
      (-1 : ℂ) ^ i.val • (pullbackDirectionDerivative v z (t i) +
        fun d => ∑ j, ∑ l, df j * (pullbackRealChristoffel c.metric (c.map z) j l d : ℂ) * v z l)
    else 0

noncomputable def pullbackDc (c : PullbackConnectionCoordinates m n) :
    PullbackFormCoeffs m 1 (Fin n → ℂ) :=
  fun z a => Complex.I • (pullbackDifferential c (some false) z a -
    pullbackDifferential c (some true) z a)

noncomputable def pullbackDDc (c : PullbackConnectionCoordinates m n) :=
  pullbackCovExterior c none (pullbackDc c)

noncomputable def pullbackMixed (c : PullbackConnectionCoordinates m n) :=
  pullbackCovExterior c (some true) (pullbackDifferential c (some false))

noncomputable def pullbackFormEval {p : ℕ} (a : PullbackFormCoeffs m p (Fin n → ℂ))
    (z : Fin m → ℂ) (v : Fin p → (Fin m → ℂ)) : Fin n → ℂ :=
  ∑ t : Fin p → Fin m ⊕ Fin m,
    (∏ j, match t j with | .inl i => v j i | .inr i => star (v j i)) • a z t

noncomputable def pullbackWedgePowerEval (w : (Fin m → ℂ) → (Fin m → ℂ) → ℝ)
    (a : (Fin m → ℂ) → (Fin m → ℂ) → (Fin n → ℂ)) (v : Fin (2 * (k + 1)) → (Fin m → ℂ)) :
    Fin n → ℂ :=
  ((2 : ℂ) ^ (k + 1))⁻¹ • ∑ s : Equiv.Perm (Fin (2 * (k + 1))),
    ((((Equiv.Perm.sign s : ℤˣ) : ℤ) : ℂ) *
      ∏ j : Fin k, (w (v (s ⟨2 * j.val, by omega⟩)) (v (s ⟨2 * j.val + 1, by omega⟩)) : ℂ)) •
    a (v (s ⟨2 * k, by omega⟩)) (v (s ⟨2 * k + 1, by omega⟩))

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) (↑(⊤ : ℕ∞)) N]
  [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, F) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) (↑(⊤ : ℕ∞)) F (fun y : N => TangentSpace 𝓘(ℝ, F) y)]

/-- Coordinate germ of the map and of the target metric, using the inverse target
chart to transport the coordinate basis to each tangent fibre. -/
noncomputable def pullbackConnectionCoordinates (f : M → N) (x : M)
    (e : E ≃L[ℂ] (Fin m → ℂ)) (b : F ≃L[ℝ] (Fin n → ℝ)) :
    PullbackConnectionCoordinates m n where
  map z := b (extChartAt 𝓘(ℝ, F) (f x) (f ((extChartAt 𝓘(ℂ, E) x).symm (e.symm z))))
  metric y := Matrix.of fun j l =>
    let inv := fun w : Fin n → ℝ => (extChartAt 𝓘(ℝ, F) (f x)).symm (b.symm w)
    let L := mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) inv y
    (inferInstance : RiemannianBundle (fun p : N => TangentSpace 𝓘(ℝ, F) p)).g.inner
      (inv y) (L (Pi.single j 1)) (L (Pi.single l 1))
  point := e (extChartAt 𝓘(ℂ, E) x x)

noncomputable def kahlerChartTwoForm (form : SmoothTwoForm 𝓘(ℝ, E) M) (x : M)
    (e : E ≃L[ℂ] (Fin m → ℂ)) (u v : Fin m → ℂ) : ℝ :=
  let L := mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E)
    (fun z => (extChartAt 𝓘(ℂ, E) x).symm (e.symm z)) (e (extChartAt 𝓘(ℂ, E) x x))
  SmoothBundleForm.eval₂ form x (L u) (L v)

/-- The form induced by a tangent metric is evaluated with the complex structure in
its second slot to recover the tangent metric. -/
def KahlerFormInducesMetric [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (form : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∀ x u v, (inferInstance : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)).g.inner x u v =
    SmoothBundleForm.eval₂ form x u ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x v)

/-- Compatibility of a tangent metric with the complex atlas. -/
def PluriharmonicHermitianMetric [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] : Prop :=
  ∀ x u v, let J := (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
    let g := (inferInstance : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)).g
    g.inner x (J u) (J v) = g.inner x u v

/-- Loustau, Corollary 3.8, evaluated on arbitrary tuples in a holomorphic chart. -/
theorem kahler_harmonic_iff_ddc_wedge [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (form : SmoothTwoForm 𝓘(ℝ, E) M) (_hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (_hmetric : KahlerFormInducesMetric form)
    (f : M → N) (_hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) (↑(⊤ : ℕ∞)) f)
    (e : E ≃L[ℂ] (Fin (k + 1) → ℂ)) (b : F ≃L[ℝ] (Fin n → ℝ)) :
    IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, F) f ↔ ∀ x,
      let c := pullbackConnectionCoordinates f x e b
      ∀ v, pullbackWedgePowerEval (k := k) (kahlerChartTwoForm form x e)
        (fun u v => pullbackFormEval (pullbackDDc c) c.point ![u,v]) v = 0 := by sorry

/-- The type statement of Loustau, Proposition 3.11: the coefficients vanish
when both coordinate directions are holomorphic or both antiholomorphic. -/
theorem pullback_ddc_type_one_one (f : M → N)
    (_hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) (↑(⊤ : ℕ∞)) f)
    (x : M) (e : E ≃L[ℂ] (Fin m → ℂ)) (b : F ≃L[ℝ] (Fin n → ℝ)) :
    let c := pullbackConnectionCoordinates f x e b
    ∀ j l : Fin m,
      pullbackDDc c c.point ![Sum.inl j, Sum.inl l] = 0 ∧
      pullbackDDc c c.point ![Sum.inr j, Sum.inr l] = 0 := by sorry

/-- Loustau, Proposition 3.15(ii): the pluriharmonic equation implies harmonicity
for any compatible Kähler metric, also in complex dimension one. -/
theorem kahler_harmonic_of_pluriharmonic [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (form : SmoothTwoForm 𝓘(ℝ, E) M) (_hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (_hmetric : KahlerFormInducesMetric form)
    (f : M → N) (_hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) (↑(⊤ : ℕ∞)) f)
    (e : E ≃L[ℂ] (Fin m → ℂ)) (b : F ≃L[ℝ] (Fin n → ℝ))
    (_hzero : ∀ x, let c := pullbackConnectionCoordinates f x e b; pullbackMixed c c.point = 0) :
    IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, F) f := by sorry