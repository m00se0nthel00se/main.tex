-- fact_kobayashi_royden: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kobayashi_royden_00acfe3a) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped MatrixGroups
open UpperHalfPlane TauCeti.SurfaceGroup

/-- The Teichmüller distance, in extended-real form. A comparison map is lifted
 to the upper half-plane, where compatibility with the markings is equivariance
 for the two marked Fuchsian representations. -/
noncomputable def teichmullerEDist {g : ℕ} (x y : WeilPetersson.TeichmullerSpace g) : ENNReal :=
  sInf {d | ∃ (S T : WeilPetersson.MarkedClosedSurface g) (K : ℝ)
      (f : ℍ ≃ₜ ℍ) (F : ℂ → ℂ),
    WeilPetersson.mkTeichmuller S = x ∧ WeilPetersson.mkTeichmuller T = y ∧
    Complex.IsQuasiconformalHomeomorphOn K F {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} ∧
    (∀ z : ℍ, F (z : ℂ) = (f z : ℂ)) ∧
    (∀ (a : Orientable g 0) (z : ℍ),
      f ((S.marking a : PSL(2, ℝ)) • z) = (T.marking a : PSL(2, ℝ)) • f z) ∧
    d = ENNReal.ofReal (Real.log K / 2)}

/-- Royden's equality for the standard Bers complex structure on the Teichmüller
space of a closed surface of genus `g ≥ 2`. The Kobayashi distance uses the
unit-disk normalization `d(0, r) = Real.artanh r`, matching `½ inf log K`. -/
theorem teichmuller_kobayashi_eq_teichmullerEDist (g : ℕ) (hg : 2 ≤ g)
    (C : TeichmullerComplexStructure g hg) :
    letI := C.chartedSpace
    ∀ x y, Complex.kobayashiManifoldDist (TeichmullerComplexModel g)
      (WeilPetersson.TeichmullerSpace g) x y = teichmullerEDist x y := by
  sorry

/-- The Teichmüller distance is the extended distance of a complete metric
 inducing the original topology. -/
theorem teichmuller_complete_metric (g : ℕ) (hg : 2 ≤ g) :
    ∃ m : MetricSpace (WeilPetersson.TeichmullerSpace g),
      (∀ x y, @edist _ m.toPseudoMetricSpace.toEDist x y = teichmullerEDist x y) ∧
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (WeilPetersson.TeichmullerSpace g)) ∧
      @CompleteSpace _ m.toPseudoMetricSpace.toUniformSpace := by
  sorry

/-- Teichmüller space with its Bers complex structure is Kobayashi hyperbolic. -/
theorem teichmuller_isKobayashiHyperbolic (g : ℕ) (hg : 2 ≤ g)
    (C : TeichmullerComplexStructure g hg) :
    letI := C.chartedSpace
    Complex.IsKobayashiHyperbolic (TeichmullerComplexModel g)
      (WeilPetersson.TeichmullerSpace g) := by
  sorry

/-- The Kobayashi distance is the extended distance of a complete metric inducing
 the original topology on Teichmüller space. -/
theorem teichmuller_kobayashi_complete_metric (g : ℕ) (hg : 2 ≤ g)
    (C : TeichmullerComplexStructure g hg) :
    letI := C.chartedSpace
    ∃ m : MetricSpace (WeilPetersson.TeichmullerSpace g),
      (∀ x y, @edist _ m.toPseudoMetricSpace.toEDist x y =
        Complex.kobayashiManifoldDist (TeichmullerComplexModel g)
          (WeilPetersson.TeichmullerSpace g) x y) ∧
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (WeilPetersson.TeichmullerSpace g)) ∧
      @CompleteSpace _ m.toPseudoMetricSpace.toUniformSpace := by
  sorry