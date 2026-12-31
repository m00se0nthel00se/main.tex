-- fact_bddm_adapted_coordinates: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_adapted_coordinates_c83be9b9) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Manifold ContDiff

noncomputable abbrev bertiniAdaptedPolydisk (n : ℕ) : Opens (Fin n → ℂ) :=
  ⟨Set.pi Set.univ (fun _ => Metric.ball (0 : ℂ) 1),
    isOpen_set_pi (Set.toFinite _) (fun _ _ => Metric.isOpen_ball)⟩

noncomputable def bertiniAdaptedPolydiskCenter (n : ℕ) : bertiniAdaptedPolydisk n :=
  ⟨0, fun j _ => by simp⟩

/-- The ordered indexing of the coordinates transverse to direction `i`. -/
def bertiniTransverseIndex {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Fin (n - 1) → Fin n :=
  fun j => Fin.cast (Nat.sub_add_cancel hn)
    ((Fin.cast (Nat.sub_add_cancel hn).symm i).succAbove j)

/-- The section cutting out the hypersurface in transverse coordinate `j`. -/
noncomputable def bertiniPencilSection {V : Type} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (hn : 1 ≤ n) (s₀ : V) (s : Fin n → V) (i : Fin n)
    (w : bertiniAdaptedPolydisk (n - 1)) (j : Fin (n - 1)) : V :=
  s (bertiniTransverseIndex hn i j) - w.1 j • s₀

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- Normalized local section ratios and their good complete-intersection pencil families. -/
theorem QPCompactification.exists_bertini_adapted_coordinates (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (hn : 2 ≤ Module.finrank ℂ E) (k : ℕ) (hk : 3 ≤ k) :
    let n := Module.finrank ℂ E
    let hn' : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
    let B := L.tensorPow k
    ∃ (m : ℕ) (b : Module.Basis (Fin (m + 1)) ℂ (BertiniSections B)),
    ∀ x₀ : M, ∃ (U : Opens M) (hx : x₀ ∈ U)
      (z : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ (Fin n → ℂ))
        U (bertiniAdaptedPolydisk n) ⊤)
      (s₀ : BertiniSections B) (s : Fin n → BertiniSections B),
      z ⟨x₀, hx⟩ = bertiniAdaptedPolydiskCenter n ∧
      (∀ y : U, C.inclusion y.1 ∉
        C.divisorAnalyticPoints (B.zeroLocusIdealSheaf s₀)) ∧
      (∀ (y : U) (j : Fin n) (c : ℂ),
        C.inclusion y.1 ∈
          C.divisorAnalyticPoints (B.zeroLocusIdealSheaf (s j - c • s₀)) ↔ (z y).1 j = c) ∧
      ∀ i : Fin n,
        ∃ h : ∀ w j, bertiniPencilSection hn' s₀ s i w j ≠ 0,
        let t : bertiniAdaptedPolydisk (n - 1) → C.BertiniTuples L k :=
          fun w j => Projectivization.mk ℂ (bertiniPencilSection hn' s₀ s i w j) (h w j)
        let R := fun w => C.bertiniCurve (L := L) (k := k) (t w)
        (∀ w, t w ∈ C.bertiniGoodTuples D L k) ∧
        (∀ j : Fin (n - 1),
          MDifferentiable (modelWithCornersSelf ℂ (Fin (n - 1) → ℂ))
            (modelWithCornersSelf ℂ (Fin m → ℂ))
            (fun w => Projectivization.map b.equivFun.toLinearMap b.equivFun.injective (t w j))) ∧
        (∀ (w : bertiniAdaptedPolydisk (n - 1)) (y : U),
          (∀ j, (z y).1 (bertiniTransverseIndex hn' i j) = w.1 j) →
            C.inclusion y.1 ∈ R w) ∧
        ∃ e : {p : bertiniAdaptedPolydisk (n - 1) × C.analyticSpace //
            p.2 ∈ R p.1} ≃ₜ (bertiniAdaptedPolydisk (n - 1) ×
              ↥(R (bertiniAdaptedPolydiskCenter (n - 1)))),
          ∀ p, (e p).1 = p.1.1 := by
  sorry

set_option maxHeartbeats 1600000 in
/-- At a smooth boundary point the first coordinate cuts out the boundary, and each
first-coordinate disk is contained in a good complete-intersection curve. -/
theorem QPCompactification.exists_bertini_boundary_adapted_coordinates (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (hn : 2 ≤ Module.finrank ℂ E) (k : ℕ) (hk : 3 ≤ k) :
    let n := Module.finrank ℂ E
    let hn' : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
    let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
    ∀ x₀ : C.analyticSpace,
      (∃! j : Fin D.numComponents, x₀ ∈ D.component j) →
      ∃ (U : Opens C.analyticSpace) (hx : x₀ ∈ U)
        (z : U ≃ₜ bertiniAdaptedPolydisk n)
        (ref : QPProjectiveSubmanifoldChart C.N (qpProjectiveZeroLocus C.equations)),
        (U : Set C.analyticSpace) ⊆ ref.intrinsic.source ∧
        MDifferentiableOn (modelWithCornersSelf ℂ (Fin ref.dim → ℂ))
          (modelWithCornersSelf ℂ (Fin n → ℂ))
          (fun a => @dite (Fin n → ℂ) (ref.intrinsic.symm a ∈ U) (Classical.propDecidable _)
            (fun ha => (z ⟨ref.intrinsic.symm a, ha⟩).1) (fun _ => 0))
          (ref.intrinsic.target ∩ ref.intrinsic.symm ⁻¹' (U : Set C.analyticSpace)) ∧
        C.IsHolomorphic (F := Fin n → ℂ) (fun w : bertiniAdaptedPolydisk n => (z.symm w).1) ∧
        z ⟨x₀, hx⟩ = bertiniAdaptedPolydiskCenter n ∧
        (∀ y : U, y.1 ∈ C.boundary ↔ (z y).1 i = 0) ∧
        ∀ w : bertiniAdaptedPolydisk (n - 1), ∃ t ∈ C.bertiniGoodTuples D L k,
          ∀ y : U, (∀ j, (z y).1 (bertiniTransverseIndex hn' i j) = w.1 j) →
            y.1 ∈ C.bertiniCurve (L := L) (k := k) t := by
  sorry