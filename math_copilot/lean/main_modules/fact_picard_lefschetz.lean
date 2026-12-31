-- fact_picard_lefschetz: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_picard_lefschetz_a760e026) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory WeilPetersson

/-- The smoothing exponent is the order at zero of the node chart's smoothing
parameter. The chart supplies holomorphicity and nonvanishing at zero of its unit factor. -/
theorem StableFamily.exponent_eq_analyticOrderAt {g : ℕ} {R : ℝ}
    (F : StableFamily g R) (i : F.nodes) :
    (↑(F.exponent i)) =
      analyticOrderAt (fun t : ℂ => t ^ F.exponent i * (F.nodeChart i).unitFactor t) 0 := by
  sorry

/-- Picard–Lefschetz monodromy over a disk: each central node contributes the
positive twist about its vanishing cycle, raised to its smoothing exponent. -/
theorem stableFamily_picard_lefschetz {g : ℕ} {R : ℝ} (F : StableFamily g R) :
    ∃ (n : ℕ) (e : Fin n ≃ F.nodes) (C : Multicurve g),
      (C.val : Set (Curve g)) = Set.range (fun i : Fin n => F.vanishingCycle (e i)) ∧
      Function.Injective F.vanishingCycle ∧
      (∀ i : Fin n, 0 < F.exponent (e i)) ∧
      (0 < n ↔ ∃ a : F.total, (F.projection.toLRSHom.base a).val = 0 ∧
        ¬ IsStableFamilySmoothAt F.projection a) ∧
      (C.val.Nonempty ↔ ∃ a : F.total, (F.projection.toLRSHom.base a).val = 0 ∧
        ¬ IsStableFamilySmoothAt F.projection a) ∧
      IsConj F.monodromy
        (dehnMultitwist (fun i : Fin n => F.vanishingCycle (e i))
          (fun i : Fin n => (F.exponent (e i) : ℤ))) := by
  sorry

/-- A stable family with smooth central fiber has trivial monodromy. -/
theorem stableFamily_monodromy_eq_one_of_smooth_center {g : ℕ} {R : ℝ}
    (F : StableFamily g R)
    (h : ∀ a : F.total, (F.projection.toLRSHom.base a).val = 0 →
      IsStableFamilySmoothAt F.projection a) : F.monodromy = 1 := by
  sorry