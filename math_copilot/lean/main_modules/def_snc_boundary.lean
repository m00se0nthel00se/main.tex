-- def_snc_boundary: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The complement of the given open manifold in the analytic compactification. -/
def QPCompactification.boundary (C : QPCompactification S) : Set C.analyticSpace :=
  (Set.range C.inclusion)ᶜ

/-- Centered holomorphic coordinates in which the incident components are distinct
coordinate hyperplanes. Holomorphicity of the forward chart is tested in an intrinsic
projective submanifold chart, and that of the inverse via the projective embedding. -/
structure QPCompactification.SNCBoundaryChart (C : QPCompactification S) {m : ℕ}
    (D : Fin m → Set C.analyticSpace) (x : C.analyticSpace) where
  reference : QPProjectiveSubmanifoldChart C.N (qpProjectiveZeroLocus C.equations)
  chart : OpenPartialHomeomorph C.analyticSpace (Fin reference.dim → ℂ)
  source_subset : chart.source ⊆ reference.intrinsic.source
  forward_holomorphic : MDifferentiableOn (𝓘(ℂ, Fin reference.dim → ℂ))
    (𝓘(ℂ, Fin reference.dim → ℂ)) (chart ∘ reference.intrinsic.symm)
    (reference.intrinsic.target ∩ reference.intrinsic.symm ⁻¹' chart.source)
  inverse_holomorphic : MDifferentiableOn (𝓘(ℂ, Fin reference.dim → ℂ))
    (𝓘(ℂ, Fin C.N → ℂ)) (C.ambientMap ∘ chart.symm) chart.target
  center_mem : x ∈ chart.source
  center_zero : chart x = 0
  coordinate : {j : Fin m // x ∈ D j} ↪ Fin reference.dim
  component_eq : ∀ (j : {j : Fin m // x ∈ D j}) (y : C.analyticSpace), y ∈ chart.source →
    y ∈ D j.1 ↔ chart y (coordinate j) = 0
  absent : ∀ j : Fin m, x ∉ D j → Disjoint (D j) chart.source

/-- The simple normal crossing divisor of a smooth compactification, with its
components. The individual local equations give the product equation for their union. -/
structure QPCompactification.SNCBoundary (C : QPCompactification S) where
  smooth : C.IsSmooth
  numComponents : ℕ
  component : Fin numComponents → Set C.analyticSpace
  component_closed : ∀ j, IsClosed (component j)
  component_connected : ∀ j, IsConnected (component j)
  boundary_eq : C.boundary = ⋃ j, component j
  localChart : ∀ x ∈ C.boundary, Nonempty (C.SNCBoundaryChart component x)

/-- The compactification has simple normal crossing boundary. -/
def QPCompactification.IsSNCBoundary (C : QPCompactification S) : Prop :=
  Nonempty C.SNCBoundary