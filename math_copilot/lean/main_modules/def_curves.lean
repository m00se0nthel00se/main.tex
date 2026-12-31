-- def_curves: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_curves_975504dd) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- Unoriented isotopy classes of essential simple closed curves on the closed surface of
    genus `g ≥ 2`, modeled by the simple primitive unoriented conjugacy classes.
    Primitivity excludes multiple traversals of a simple geodesic. -/
def Curve (g : ℕ) : Type :=
  {η : PrimitiveEssentialCurve g // IsSimpleEssentialCurve g 0 η.toEssentialCurve}

/-- Distinct curve classes with geometric intersection number zero, expressed by the
    disjointness of their geodesic representatives. -/
def Curve.disjoint {g : ℕ} (a b : Curve g) : Prop :=
  a ≠ b ∧ AreDisjointEssentialCurves g 0 a.val.toEssentialCurve b.val.toEssentialCurve

/-- Preservation of simplicity and disjointness by the library action on primitive classes. -/
structure CurveActionData (g : ℕ) : Prop where
  simple_smul (γ : MappingClassGroup g) (a : Curve g) :
    IsSimpleEssentialCurve g 0 (γ • a.val).toEssentialCurve
  disjoint_smul_iff (γ : MappingClassGroup g) (a b : Curve g) :
    ((γ • a.val) ≠ (γ • b.val) ∧
      AreDisjointEssentialCurves g 0 (γ • a.val).toEssentialCurve
        (γ • b.val).toEssentialCurve) ↔ Curve.disjoint a b

/-- The library mapping-class action preserves simplicity and disjointness. -/
theorem curveActionData (g : ℕ) : CurveActionData g := sorry

/-- Restrict the library mapping-class action to the simple primitive classes. -/
@[instance_reducible] noncomputable def CurveActionData.action {g : ℕ} (h : CurveActionData g) :
    MulAction (MappingClassGroup g) (Curve g) :=
  letI := instMulActionMCGPrimitiveEssentialCurve g
  { smul := fun γ a => ⟨γ • a.val, h.simple_smul γ a⟩
    one_smul := fun a => Subtype.ext (one_smul (MappingClassGroup g) a.val)
    mul_smul := fun γ δ a => Subtype.ext (mul_smul γ δ a.val) }

noncomputable instance instMulActionMappingClassGroupCurve (g : ℕ) :
    MulAction (MappingClassGroup g) (Curve g) := (curveActionData g).action

theorem Curve.disjoint_symm {g : ℕ} {a b : Curve g} (h : a.disjoint b) : b.disjoint a := sorry

theorem Curve.disjoint_irrefl {g : ℕ} (a : Curve g) : ¬ a.disjoint a :=
  fun h => h.1 rfl

theorem Curve.disjoint_smul_iff {g : ℕ} (γ : MappingClassGroup g) (a b : Curve g) :
    (γ • a).disjoint (γ • b) ↔ a.disjoint b := by
  rw [← (curveActionData g).disjoint_smul_iff γ a b]
  change ((γ • a : Curve g) ≠ γ • b ∧ _) ↔
    ((γ • a).val ≠ (γ • b).val ∧ _)
  exact and_congr_left' (not_congr Subtype.ext_iff)