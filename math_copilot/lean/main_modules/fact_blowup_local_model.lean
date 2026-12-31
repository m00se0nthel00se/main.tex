-- fact_blowup_local_model: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_blowup_local_model_2da8e655) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The product of the affine open with projective space, over `Spec ℂ`. -/
noncomputable abbrev blowupGraphAmbient {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (U : X.affineOpens) (r : ℕ) : Scheme.{0} :=
  pullback (U.1.toScheme ↘ Spec (.of ℂ)) (projectiveSpace ℂ r ↘ Spec (.of ℂ))

instance blowupGraphAmbient_locallyOfFiniteType {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [IsQuasiProjective (X ↘ Spec (.of ℂ))] (U : X.affineOpens) (r : ℕ) :
    LocallyOfFiniteType (blowupGraphAmbient U r ↘ Spec (.of ℂ)) := by
  letI : LocallyOfFiniteType (U.1.toScheme ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (U.1.ι ≫ (X ↘ Spec (.of ℂ)))
    infer_instance
  let π := pullback.fst (U.1.toScheme ↘ Spec (.of ℂ)) (projectiveSpace ℂ r ↘ Spec (.of ℂ))
  rw [← (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp (inferInstance : π.IsOver _)]
  dsimp [π]
  infer_instance

instance blowupGraphAmbient_quasiCompact {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (U : X.affineOpens) (r : ℕ) : QuasiCompact (blowupGraphAmbient U r ↘ Spec (.of ℂ)) := by
  let π := pullback.fst (U.1.toScheme ↘ Spec (.of ℂ)) (projectiveSpace ℂ r ↘ Spec (.of ℂ))
  rw [← (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp (inferInstance : π.IsOver _)]
  dsimp [π]
  infer_instance

/-- The generators evaluated at a complex point in the affine open. -/
noncomputable def blowupGeneratorValues {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {U : X.affineOpens} {r : ℕ} (f : Fin (r + 1) → Γ(X, U.1))
    (x : QPComplexPoint X) (hx : x.point ∈ U.1) : Fin (r + 1) → ℂ :=
  fun i => x.eval U.1 hx (f i)

/-- The local blow-up is the reduced Zariski closure of the graph of any chosen
set of generators of the ideal itself. Its analytification contains the classical
closure of the graph. Properness and the isomorphism away from the support are
provided separately by `Scheme.IdealSheafData.isProper_blowupToBase_of_isLocallyNoetherian`
and `Scheme.IdealSheafData.isIso_blowupToBase_restrict_of_disjoint_support`. -/
theorem analyticBlowup_localCoordinates {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [IsReduced X] [IsQuasiProjective (X ↘ Spec (.of ℂ))]
    (I : X.IdealSheafData) (_hfg : ∀ U : X.affineOpens, (I.ideal U).FG)
    (_hd : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (I.support : Set X))
    (U : X.affineOpens) (r : ℕ) (f : Fin (r + 1) → Γ(X, U.1))
    (_hf : Ideal.span (Set.range f) = I.ideal U) :
    let V := U.1 ⊓ I.support.compl
    let π₁ := pullback.fst (U.1.toScheme ↘ Spec (.of ℂ)) (projectiveSpace ℂ r ↘ Spec (.of ℂ))
    let π₂ := pullback.snd (U.1.toScheme ↘ Spec (.of ℂ)) (projectiveSpace ℂ r ↘ Spec (.of ℂ))
    ∃ (g : V.toScheme ⟶ blowupGraphAmbient U r) (_ : g.IsOver (Spec (.of ℂ)))
      (Z : ClosedSubvariety (blowupGraphAmbient U r))
      (e : (I.blowupToBase ⁻¹ᵁ U.1).toScheme ≅ Z.Z),
      g ≫ π₁ = X.homOfLE inf_le_left ∧
      (∀ x : QPComplexPoint V.toScheme,
        let y := x.map V.ι
        let v := blowupGeneratorValues (U := U) f y (show y.point ∈ U.1 from x.point.property.1)
        v ≠ 0 ∧ ∀ (d : ℕ) (F : MvPolynomial (Fin (r + 1)) ℂ), F.IsHomogeneous d →
          (F ∈ qpProjectivePointIdeal ((g ≫ π₂) x.point) ↔ MvPolynomial.eval v F = 0)) ∧
      Set.range Z.ι = closure (Set.range g) ∧
      e.hom ≫ Z.ι ≫ π₁ = I.blowupToBase ∣_ U.1 ∧
      closure (Set.range g.analytificationMap) ⊆ Z.complexPoints := by sorry