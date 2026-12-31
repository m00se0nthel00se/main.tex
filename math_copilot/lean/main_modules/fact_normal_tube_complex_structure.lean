-- fact_normal_tube_complex_structure: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_normal_tube_complex_structure_31d5b592) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff
open TauCeti Bundle TopologicalSpace Set

variable {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
  {D : Set A} [ChartedSpace ℂ D]

/-- A realization of the given unitary product chart by the normal exponential of the
component inclusion. The radius is measured in the rescaled orthogonal frame. The
upstream product-chart data does not itself name a Riemannian metric or an exponential.
`closedDiskCoordinates` records the small choice of radius in the output of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_norm_le_subset`.
That theorem is in the library source but does not resolve in the imported environment,
so the relevant output data are spelled out using its `PartialDiffeomorph` carrier.
Closed-disk smoothness and the neighborhood property are not separate assumptions. -/
structure UnitaryNormalTube.ExponentialRealization
    [IsManifold 𝓘(ℝ, ℂ) ∞ D] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ A]
    [T2Space A] [SecondCountableTopology A]
    [RiemannianBundle (fun y : A => TangentSpace 𝓘(ℝ, ℂ × ℂ) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)
      (fun y : A => TangentSpace 𝓘(ℝ, ℂ × ℂ) y)]
    (T : UnitaryNormalTube D) (x : D) where
  embedding : SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ D A
  embedding_eq : ∀ b : D, embedding b = (b : A)
  hn : (∞ : ℕ∞ω) ≠ 0
  hermitian : ∀ (y : A) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) y),
    inner ℝ (show TangentSpace 𝓘(ℝ, ℂ × ℂ) y from Complex.I • (show ℂ × ℂ from v))
      (show TangentSpace 𝓘(ℝ, ℂ × ℂ) y from Complex.I • (show ℂ × ℂ from w)) = inner ℝ v w
  scale : T.base x → ℝ
  scale_pos : ∀ b, 0 < scale b
  embedding_closed : IsClosed (range embedding)
  normalRank : Module.finrank ℝ ℂ = Module.finrank ℝ (ℂ × ℂ) - Module.finrank ℝ ℂ
  closedDiskCoordinates :
    letI := embedding.normalSpaceFiberBundle hn normalRank
    let ν : D → Type := fun b => embedding.NormalSpace b hn
    letI : RiemannianBundle ν := ⟨embedding.normalRiemannianMetric hn⟩
    ∃ (Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
          (TotalSpace ℂ ν) A ∞)
      (r : C^∞⟮𝓘(ℝ, ℂ), D; 𝓘(ℝ), ℝ⟯),
      ⇑Φ = embedding.normalExp hn ∧ (∀ b, 0 < r b) ∧
      {p : TotalSpace ℂ ν | ‖p.2‖ ≤ r p.proj} ⊆ Φ.source ∧
      Φ.source ⊆ embedding.normalExpDomain hn ∧
      ∀ b : T.base x, scale b ≤ r b.1
  normalFrame : ∀ b : T.base x, LinearIsometryEquiv (RingHom.id ℝ) ℂ ((embedding.tangentRange b.1 hn)ᗮ : Submodule ℝ _)
  normalFrame_complex : ∀ (b : T.base x) (w : ℂ),
    (show ℂ × ℂ from (normalFrame b (Complex.I * w) : TangentSpace 𝓘(ℝ, ℂ × ℂ) (embedding b.1))) =
      Complex.I • (show ℂ × ℂ from (normalFrame b w : TangentSpace 𝓘(ℝ, ℂ × ℂ) (embedding b.1)))
  exp_eq : ∀ (b : T.base x) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 →
    let p : TotalSpace ℂ (fun d => embedding.NormalSpace d hn) :=
      ⟨b.1, embedding.normalClass b.1 hn
        (↑(scale b • normalFrame b w) : TangentSpace 𝓘(ℝ, ℂ × ℂ) (embedding b.1))⟩
    T.extendedChart x (b.1, w) = embedding.normalExp (P := ℂ) hn p

/-- The zero-section differential intertwines the product and ambient complex
structures. Its vertical part is a complex-linear isomorphism onto the orthogonal
normal space. The underlying real exponential identities are provided by
`TauCeti.SmoothEmbedding.normalExp_zeroSection`,
`TauCeti.SmoothEmbedding.isInvertible_mfderiv_normalExp_zeroSection` and
`TauCeti.SmoothEmbedding.mfderiv_normalExp_fiber_zero_apply`, not additional hypotheses. -/
theorem UnitaryNormalTube.closedProductChart_complexLinearAtZero
    [IsManifold 𝓘(ℂ, ℂ) ⊤ D] [IsManifold 𝓘(ℂ, ℂ × ℂ) ⊤ A]
    [IsManifold 𝓘(ℝ, ℂ) ∞ D] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ A]
    [T2Space A] [SecondCountableTopology A]
    [RiemannianBundle (fun y : A => TangentSpace 𝓘(ℝ, ℂ × ℂ) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)
      (fun y : A => TangentSpace 𝓘(ℝ, ℂ × ℂ) y)]
    (T : UnitaryNormalTube D) (x : D) (R : T.ExponentialRealization x)
    (hD : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (Subtype.val : D → A))
    (b : T.base x) :
    let L := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (T.extendedChart x) (b.1, (0 : ℂ))
    L.IsInvertible ∧
    (∀ v : ℂ × ℂ, (show ℂ × ℂ from L (Complex.I • v)) =
      Complex.I • (show ℂ × ℂ from L v)) ∧
    (∃ N : LinearMap (RingHom.id ℂ) ℂ (ℂ × ℂ), Function.Injective N ∧
      (∀ w : ℂ, N w = (show ℂ × ℂ from L (0, w))) ∧
      Set.range N = (fun v : TangentSpace 𝓘(ℝ, ℂ × ℂ) (R.embedding b.1) =>
        (show ℂ × ℂ from v)) '' ((R.embedding.tangentRange b.1 R.hn)ᗮ : Set _)) := by sorry

/-- The extended tube map written in a base and an ambient coordinate chart. -/
noncomputable def UnitaryNormalTube.productCoordinates (T : UnitaryNormalTube D) (x : D)
    (c : OpenPartialHomeomorph D ℂ) (a : OpenPartialHomeomorph A (ℂ × ℂ))
    (z : ℂ × ℂ) : ℂ × ℂ := a (T.extendedChart x (c.symm z.1, z.2))

/-- Its inverse in the same coordinate charts. -/
noncomputable def UnitaryNormalTube.productCoordinatesInv (T : UnitaryNormalTube D) (x : D)
    (c : OpenPartialHomeomorph D ℂ) (a : OpenPartialHomeomorph A (ℂ × ℂ))
    (w : ℂ × ℂ) : ℂ × ℂ :=
  let z := (T.extendedChart x).symm (a.symm w)
  (c z.1, z.2)

/-- The ambient complex structure written in the real product coordinates:
conjugate multiplication by `i` in the ambient holomorphic chart by the coordinate
Jacobians. This expression is used where the two coordinate maps are inverses. -/
noncomputable def UnitaryNormalTube.productComplexStructure (T : UnitaryNormalTube D) (x : D)
    (c : OpenPartialHomeomorph D ℂ) (a : OpenPartialHomeomorph A (ℂ × ℂ))
    (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  let I := 𝓘(ℝ, ℂ × ℂ)
  let F := T.productCoordinates x c a
  let G := T.productCoordinatesInv x c a
  (mfderiv I I G (F z)).comp
    ((Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)).comp (mfderiv I I F z))

/-- Uniform bounds for all real coordinate derivatives, including at the unit
circle, over a relatively compact base patch in the larger trivialization. An
ambient compact chart window allows the assertion to be used chartwise; when the
closed product over the base closure lies in one ambient chart, the window can be
its whole image. -/
theorem UnitaryNormalTube.closedProductChart_derivatives_bounded
    [IsManifold 𝓘(ℂ, ℂ) ⊤ D] [IsManifold 𝓘(ℂ, ℂ × ℂ) ⊤ A]
    [IsManifold 𝓘(ℝ, ℂ) ∞ D] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ A]
    (T : UnitaryNormalTube D) (x : D) (Ω : Opens D)
    (c : OpenPartialHomeomorph D ℂ) (a : OpenPartialHomeomorph A (ℂ × ℂ))
    (hc : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source)
    (hc' : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target)
    (ha : MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) a a.source)
    (ha' : MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) a.symm a.target)
    (hΩ : closure (Ω : Set D) ⊆ (T.base x : Set D) ∩ c.source)
    (hcompact : IsCompact (closure (Ω : Set D)))
    (W : Set A) (hW : IsCompact W) (hWa : W ⊆ a.source) :
    let U := ((fun p : D × ℂ => (c p.1, p.2)) ''
      (((Ω : Set D) ×ˢ Metric.closedBall (0 : ℂ) 1) ∩ (T.extendedChart x) ⁻¹' W))
    let F := T.productCoordinates x c a
    let G := T.productCoordinatesInv x c a
    let J := T.productComplexStructure x c a
    ∀ n : ℕ,
      Bornology.IsBounded (iteratedFDeriv ℝ n F '' U) ∧
      Bornology.IsBounded (iteratedFDeriv ℝ n G '' (F '' U)) ∧
      Bornology.IsBounded (iteratedFDeriv ℝ n J '' U) := by sorry