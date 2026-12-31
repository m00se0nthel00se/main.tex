-- fact_subvariety_class: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_subvariety_class_97a4fe13) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory AlgebraicTopology TauCeti PaperLib.Geometry.Complex.Analytic MeasureTheory
open scoped Manifold ContDiff BigOperators Bundle TauCeti.ComplexManifold

/-- Singular homology with coefficients in the real line. -/
noncomputable abbrev realSingularHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℝ :=
  (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)

/-- The inclusion with the subspace topology. -/
def analyticSubvarietyInclusion {M : Type} [TopologicalSpace M] (V : Set M) :
    TopCat.of V ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Evaluation of the ordinary wedge power, without dividing by the factorial of the power. -/
noncomputable def analyticWedgePowerEval {T : Type*} (k : ℕ)
    (form : (Fin 2 → T) → ℝ) (v : Fin (2 * k) → T) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2 * k)), ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
    ∏ j : Fin k, form (fun a => v (σ ⟨2 * j.val + a.val, by omega⟩))) / (2 : ℝ)^k

/-- Integration on an embedded complex regular locus of dimension `k`. The de Rham
pairing is evaluated on a smooth singular lift of the ambient class. Integration is
against the induced metric using the complex orientation. -/
noncomputable def AnalyticRegularLocusIntegration
    {E F M R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [hM : IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace R] (j : R → M) (k : ℕ)
    (hd : Module.finrank ℂ F = k)
    (form : letI : NormedSpace ℝ E := NormedSpace.complexToReal
      TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (ambient : (realSingularHomology (2 * k)).obj (TopCat.of M)) : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.complexToReal
  letI : NormedSpace ℝ F := NormedSpace.complexToReal
  letI : IsManifold 𝓘(ℝ, E) ⊤ M := hM.restrictScalars ℝ
  let S := TauCeti.smoothSingularSubcomplex 𝓘(ℝ, E) M
  let C := S.toSSet.chainComplex (ModuleCat.of ℝ ℝ)
  ∃ csm : C.homology (2 * k),
    (SSet.homologyMap S.ι (ModuleCat.of ℝ ℝ) (2 * k)) csm = ambient ∧
    ∃ charts : ChartedSpace F R,
    ∃ hR : @IsManifold ℂ _ F _ _ F _ 𝓘(ℂ, F) ⊤ R _ charts,
    letI : ChartedSpace F R := charts
    letI : IsManifold 𝓘(ℂ, F) ⊤ R := hR
    letI : IsManifold 𝓘(ℝ, F) ⊤ R := hR.restrictScalars ℝ
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold F R
    let D := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j
    MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) j ∧ (∀ x, Function.Injective (D x)) ∧
    ∃ metric : Bundle.RiemannianBundle (fun x : R => TangentSpace 𝓘(ℝ, F) x),
    letI : Bundle.RiemannianBundle (fun x : R => TangentSpace 𝓘(ℝ, F) x) := metric
    ∃ hmetric : IsContinuousRiemannianBundle F (fun x : R => TangentSpace 𝓘(ℝ, F) x),
    letI : IsContinuousRiemannianBundle F (fun x : R => TangentSpace 𝓘(ℝ, F) x) := hmetric
    ∃ hL : LindelofSpace R,
    letI : LindelofSpace R := hL
    letI : MeasurableSpace R := borel R
    letI : BorelSpace R := ⟨rfl⟩
    let μ := TauCeti.riemannianVolume 𝓘(ℝ, F) R
    let o := Manifold.Orientation.reindex (finCongr (congrArg (2 * ·) hd))
      (TauCeti.complexManifoldOrientation F R)
    let vol := TauCeti.riemannianVolumeForm o
    let b := fun x : R => (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, F) x)).reindex
      (finCongr (o.fact_finrank_tangentSpace x).out)
    let coeff := fun (β : (x : M) → (Fin (2 * k) → TangentSpace 𝓘(ℝ, E) x) → ℝ) (x : R) =>
      β (j x) (fun a => D x (b x a)) / vol x (b x)
    (∀ x (v w : TangentSpace 𝓘(ℝ, F) x),
      metric.g.inner x v w = form.1 (j x) ![D x v, D x (J.toEndomorphism x w)]) ∧
    (∀ α : TauCeti.closedForms 𝓘(ℝ, E) M (2 * k),
      Integrable (coeff (fun x v => α.1.1 x v)) μ ∧
      (TauCeti.ChainComplex.kronecker ℝ C (ModuleCat.of ℝ ℝ) (2 * k)
        (TauCeti.deRhamCohomology.integration 𝓘(ℝ, E) M (2 * k)
          (TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) (2 * k) α))) csm =
        ∫ x, coeff (fun y v => α.1.1 y v) x ∂μ) ∧
    (let f := coeff (fun x => analyticWedgePowerEval k (form.1 x))
     Integrable f μ ∧
       (∫ x, f x ∂μ) = (k.factorial : ℝ) * (μ Set.univ).toReal ∧
       0 < ∫ x, f x ∂μ)

/-- The sup norm on the finite complex coordinate space used in analytic dimension. -/
local instance (priority := 10000) subvarietyCoordinateNormedGroup (k : ℕ) :
    NormedAddCommGroup (Fin k → ℂ) :=
  @Pi.normedAddCommGroup (Fin k) (fun _ => ℂ) (Fin.fintype k)
    (fun _ => Complex.instNormedAddCommGroup)

local instance (priority := 10000) subvarietyCoordinateComplexSpace (k : ℕ) :
    NormedSpace ℂ (Fin k → ℂ) := Pi.normedSpace

/-- Existence of a class on the subspace, with the regular-locus integration formula
and nonzero pushforward to the ambient manifold. -/
noncomputable def AnalyticSubvarietyFundamentalClass
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [hM : IsManifold 𝓘(ℂ, E) ⊤ M]
    (form : letI : NormedSpace ℝ E := NormedSpace.complexToReal
      TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (V : Set M) (k : ℕ) : Prop :=
    let H := realSingularHomology (2 * k)
    let i := analyticSubvarietyInclusion V
    ∃ c : H.obj (TopCat.of V),
      (∀ x : V, x.val ∈ analyticRegularLocus V e →
        Submodule.span ℝ {TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℝ ℝ) x (2 * k) c} = ⊤) ∧
      AnalyticRegularLocusIntegration (F := Fin k → ℂ)
        (R := ↥(analyticRegularLocus V e)) Subtype.val k
        ((Module.finrank_pi ℂ (ι := Fin k)).trans (Fintype.card_fin k)) form (H.map i c) ∧
      H.map i c ≠ 0

/-- The real fundamental class of a compact irreducible analytic subvariety in positive
 dimension, with the integration formula, Wirtinger positivity and nonzero ambient class. -/
theorem analytic_subvariety_fundamental_class
    {E M : Type} [gE : NormedAddCommGroup E] [sE : NormedSpace ℂ E] [dE : FiniteDimensional ℂ E]
    [tM : TopologicalSpace M] [cM : ChartedSpace E M] [T2Space M] [hM : IsManifold 𝓘(ℂ, E) ⊤ M]
    (form : letI : NormedSpace ℝ E := NormedSpace.complexToReal
      TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hform : letI : NormedSpace ℝ E := NormedSpace.complexToReal
      letI : IsManifold 𝓘(ℝ, E) ⊤ M := hM.restrictScalars ℝ
      TauCeti.SmoothTwoForm.IsKahler form
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (V : Set M) (hV : IsMComplexAnalyticSet E V) (hc : IsCompact V)
    (hirr : V ∈ (@analyticDimensionData E M gE sE dE tM cM hM V n e hV).comp)
    (k : ℕ) (hk : (@analyticDimensionData E M gE sE dE tM cM hM V n e hV).dim = k)
    (hkpos : 0 < k) :
    @AnalyticSubvarietyFundamentalClass E M gE sE tM cM hM form n e V k := by sorry