-- def_obdim: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_obdim_b1546357) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Geometry
open scoped ENat

universe u

/-- Codimension-one incidence in the unordered deleted product, with one ordering chosen for each cell. -/
def obstructorBoundaryIncidence {n : ℕ} (s t : Finset (Fin n))
    (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
  (s ⊆ p.1 ∧ s.card + 1 = p.1.card ∧ t = p.2) ∨
  (s = p.1 ∧ t ⊆ p.2 ∧ t.card + 1 = p.2.card) ∨
  (t ⊆ p.1 ∧ t.card + 1 = p.1.card ∧ s = p.2) ∨
  (t = p.1 ∧ s ⊆ p.2 ∧ s.card + 1 = p.2.card)

open scoped Classical in
/-- A finite BKK `m`-obstructor, with a mod-two deleted-product cycle of
nonzero intersection parity and with the extra vertex parity condition. -/
structure BKKObstructor (m n : ℕ) where
  complex : PreAbstractSimplicialComplex (Fin n)
  dimension_le : ∀ s ∈ complex.faces, s.card ≤ m + 1
  pairs : Finset (Finset (Fin n) × Finset (Fin n))
  pairs_valid : ∀ p ∈ pairs, p.1 ∈ complex.faces ∧ p.2 ∈ complex.faces ∧
    Disjoint p.1 p.2 ∧ p.1.card + p.2.card = m + 2 ∧ p.swap ∉ pairs
  cycle : ∀ s ∈ complex.faces, ∀ t ∈ complex.faces, Disjoint s t →
    Even (pairs.filter (obstructorBoundaryIncidence s t)).card
  intersection_odd : ∃ f : Fin n → (Fin m → ℝ),
    (∀ s : Finset (Fin n), s.card ≤ m + 1 → AffineIndependent ℝ (fun i : s => f i)) ∧
    Odd (pairs.filter (fun p =>
      (convexHull ℝ (f '' (p.1 : Set (Fin n))) ∩
        convexHull ℝ (f '' (p.2 : Set (Fin n)))).Nonempty)).card
  vertex_parity : ∀ s ∈ complex.faces, s.card = m + 1 →
    Even (pairs.filter (fun p => (p.1 = s ∧ p.2.card = 1) ∨
      (p.2 = s ∧ p.1.card = 1))).card

/-- The open cone of a simplex, with the apex included and no outer boundary. -/
def obstructorSimplexCone {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i ∉ s, x i = 0}

/-- The one-skeleton of a cone triangulation. -/
noncomputable def obstructorConeGraph {n : ℕ} (T : SimplicialComplex ℝ (Fin n → ℝ)) :
    SimpleGraph T.vertices := by
  classical
  exact SimpleGraph.fromRel (fun x y : T.vertices => {x.val, y.val} ∈ T.faces)

/-- An `m`-obstructor admits a proper Lipschitz expanding vertex map to `G`,
using the edge-path metric on the triangulation and a word metric on `G`. -/
def HasObstructorConeMap (G : Type u) [Group G] (m : ℕ) : Prop :=
  ∃ (n k : ℕ) (K : BKKObstructor m n) (P : Group.Generators G (Fin k))
    (T : SimplicialComplex ℝ (Fin n → ℝ)) (f : T.vertices → G),
    T.space = (⋃ s ∈ K.complex.faces, obstructorSimplexCone s) ∧
    (∀ s ∈ K.complex.faces, obstructorSimplexCone s =
      ⋃ t ∈ {t ∈ T.faces | convexHull ℝ (t : Set (Fin n → ℝ)) ⊆ obstructorSimplexCone s},
        convexHull ℝ (t : Set (Fin n → ℝ))) ∧
    (∀ C : Set (Fin n → ℝ), IsCompact C →
      {t ∈ T.faces | (convexHull ℝ (t : Set (Fin n → ℝ)) ∩ C).Nonempty}.Finite) ∧
    (obstructorConeGraph T).Connected ∧
    (∃ d : MetricSpace T.vertices,
      letI : MetricSpace T.vertices := d
      letI : NormedGroup G := P.normedGroup
      (∀ x y : T.vertices, dist x y = ((obstructorConeGraph T).dist x y : ℝ)) ∧
      IsProperMap f ∧ ∃ L : NNReal, LipschitzWith L f) ∧
    (∀ s ∈ K.complex.faces, ∀ t ∈ K.complex.faces, Disjoint s t →
      ∀ R : ℕ, ∃ r : ℝ, ∀ x y : T.vertices,
        x.val ∈ obstructorSimplexCone s → y.val ∈ obstructorSimplexCone t →
        r ≤ ‖x.val‖ → r ≤ ‖y.val‖ → R ≤ P.wordLength ((f x)⁻¹ * f y))

/-- Specification of the obstructor dimension away from the finite and two-ended cases. -/
structure ObdimData (G : Type u) [Group G] [Group.FG G] where
  value : ℕ∞
  greatest_case : ∀ m : ℕ, IsGreatest {j | HasObstructorConeMap G j} m →
    value = (m : ℕ∞) + 2
  no_greatest_case : (¬ ∃ m : ℕ, IsGreatest {j | HasObstructorConeMap G j} m) → value = ⊤

noncomputable def obdimData (G : Type u) [Group G] [Group.FG G]
    (hfinite : ¬ Finite G) (hends : Group.groupEndCount G ≠ 2) : ObdimData G := sorry

open scoped Classical in
/-- Bestvina–Kapovich–Kleiner obstructor dimension of a finitely generated group. -/
noncomputable def obdim (G : Type u) [Group G] [Group.FG G] : ℕ∞ :=
  if hf : Finite G then 0 else if he : Group.groupEndCount G = 2 then 1
    else (obdimData G hf he).value