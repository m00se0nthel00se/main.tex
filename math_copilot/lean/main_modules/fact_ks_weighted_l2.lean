-- fact_ks_weighted_l2: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_weighted_l2_fd16e4dc) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory Filter TauCeti TauCeti.Manifold InnerProductSpace
open scoped Manifold ContDiff

variable {G Y Z : Type*} [Group G] [MulAction G Y]
  [MeasurableSpace Y] [MetricSpace Z]

/-- Representatives of sections in the weighted square-integrable component of `v`.
Equivariance is imposed on the cover, while measurability and integration are tested on `F`. -/
def WeightedL2SectionRep {F : Set Y} (ρ : G →* (Z ≃ᵢ Z)) (ν : Measure F)
    (w : F → ℝ) (v : Y → Z) :=
  {f : Y → Z // (∀ (γ : G) y, f (γ • y) = ρ γ (f y)) ∧
    StronglyMeasurable (fun y : F => f y) ∧
    Integrable (fun y : F => w y * dist (f y) (v y) ^ 2) ν}

/-- Almost-everywhere equality of section representatives on `F`. -/
def weightedL2SectionSetoid {F : Set Y} (ρ : G →* (Z ≃ᵢ Z)) (ν : Measure F)
    (w : F → ℝ) (v : Y → Z) : Setoid (WeightedL2SectionRep ρ ν w v) where
  r f g := (fun y : F => f.val y) =ᵐ[ν] (fun y : F => g.val y)
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- The space of weighted square-integrable sections relative to `v`, modulo a.e. equality. -/
def WeightedL2Section {F : Set Y} (ρ : G →* (Z ≃ᵢ Z)) (ν : Measure F)
    (w : F → ℝ) (v : Y → Z) := Quotient (weightedL2SectionSetoid ρ ν w v)

/-- Weighted distance before passing to section classes. -/
noncomputable def weightedL2SectionRepDist (ν : Measure Y) (w : Y → ℝ)
    (f g : Y → Z) : ℝ := Real.sqrt (∫ y, w y * dist (f y) (g y) ^ 2 ∂ν)

theorem weightedL2SectionRepDist_congr {ν : Measure Y} {w : Y → ℝ}
    {f f' g g' : Y → Z} (hf : f =ᵐ[ν] f') (hg : g =ᵐ[ν] g') :
    weightedL2SectionRepDist ν w f g = weightedL2SectionRepDist ν w f' g' := by
  unfold weightedL2SectionRepDist
  congr 1
  apply integral_congr_ae
  filter_upwards [hf, hg] with y hy hz
  rw [hy, hz]

/-- The square root of the weighted integral of squared distance on section classes. -/
noncomputable def weightedL2SectionDist {F : Set Y} {ρ : G →* (Z ≃ᵢ Z)} {ν : Measure F}
    {w : F → ℝ} {v : Y → Z} (f g : WeightedL2Section ρ ν w v) : ℝ :=
  Quotient.liftOn₂ f g
    (fun a b => weightedL2SectionRepDist ν w (fun y : F => a.val y) (fun y : F => b.val y))
    (fun _ _ _ _ ha hb => weightedL2SectionRepDist_congr ha hb)

/-- On a measurable fundamental domain, strongly measurable data have a unique
strongly measurable equivariant extension to the cover. The transversal condition
uses a domain with one representative per orbit, not just modulo null sets. -/
theorem weightedL2Section_equivariant_extension [Countable G] [MeasurableConstSMul G Y]
    (ρ : G →* (Z ≃ᵢ Z)) {F : Set Y} (_hFm : MeasurableSet F)
    (_htransversal : ∀ y : Y, ∃! q : G × F, q.1 • (q.2 : Y) = y)
    (f : F → Z) (_hf : StronglyMeasurable f) :
    ∃! g : Y → Z, (∀ (γ : G) y, g (γ • y) = ρ γ (g y)) ∧
      (∀ y : F, g y = f y) ∧ StronglyMeasurable g := by
  sorry

/-- Over a measurable fundamental domain for a countable deck group, the weighted
section distance defined using the induced Riemannian volume is a complete CAT(0) metric. -/
theorem weightedL2Section_complete_catZero [CompleteSpace Z]
    [IsCATZeroSpace Z] [Countable G] (ρ : G →* (Z ≃ᵢ Z))
    {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace Y] [SecondCountableTopology Y] [ChartedSpace H Y]
    [IsManifold I ⊤ Y] [BorelSpace Y]
    [Bundle.RiemannianBundle (fun y : Y => TangentSpace I y)]
    [IsContinuousRiemannianBundle E (fun y : Y => TangentSpace I y)]
    [TopologicalSpace B] {p : Y → B} (_hp : IsQuotientCoveringMap p G)
    {F : Set Y} (_hF : IsFundamentalDomain G F (riemannianVolume I Y))
    (_hFm : MeasurableSet F)
    (_htransversal : ∀ y : Y, ∃! q : G × F, q.1 • (q.2 : Y) = y)
    (w : F → ℝ) (v : Y → Z) (_hw : Measurable w) (_hwpos : ∀ y, 0 < w y)
    (_hv : ∀ (γ : G) y, v (γ • y) = ρ γ (v y))
    (_hvm : StronglyMeasurable (fun y : F => v y)) :
    let ν : Measure F := (riemannianVolume I Y).comap Subtype.val
    ∃ m : MetricSpace (WeightedL2Section ρ ν w v),
      (∀ f g, @dist _ m.toDist f g = weightedL2SectionDist f g) ∧
      @CompleteSpace _ m.toUniformSpace ∧ @IsCATZeroSpace _ m.toPseudoMetricSpace := by
  sorry