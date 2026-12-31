-- definition_prose_6cf8ac478a: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_6cf8ac478a_6758ff88) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff BigOperators TauCeti.ComplexManifold

/-- A smooth nonincreasing profile on the nonnegative half-line, with values in `[0,1]`.
The real-valued representative is unconstrained at negative arguments, which do not
occur when the profile is evaluated at rescaled Poincaré heights. -/
structure PoincareCutoffProfile where
  eta : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ eta (Set.Ici 0)
  antitone : AntitoneOn eta (Set.Ici 0)
  range_mem : Set.MapsTo eta (Set.Ici 0) (Set.Icc 0 1)
  eq_one : ∀ t ∈ Set.Icc 0 (1 / 2 : ℝ), eta t = 1
  eq_zero : ∀ t ∈ Set.Ici (2 / 3 : ℝ), eta t = 0

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}

/-- The cutoff `χₙ` on the open manifold: the finite product of the profile evaluated
at the rescaled Poincaré heights, for positive integer levels `n`. Compact support,
monotonicity, and convergence are properties of this product, not data of the definition. -/
noncomputable def QPCompactification.PoincareKahlerInput.cutoff
    (P : C.PoincareKahlerInput N) (η : PoincareCutoffProfile) (n : ℕ+) (x : M) : ℝ :=
  ∏ j : Fin B.numComponents, η.eta (P.T j x / (n : ℝ))

/-- The closure of the nonzero locus of the real differential, taken in `M`. -/
noncomputable def poincareDifferentialSupport (f : M → ℝ) : Set M :=
  closure {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0}

/-- The defining product identity; bounds and smoothness are not part of this
representation check. -/
theorem poincareCutoff_bounds_smooth (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) (n : ℕ+) (x : M) :
    P.cutoff η n x = ∏ j : Fin B.numComponents, η.eta (P.T j x / (n : ℝ)) := rfl