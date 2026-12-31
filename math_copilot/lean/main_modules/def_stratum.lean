-- def_stratum: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_stratum_cb8913e4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- A curve is pinched at a WP completion point if that point is in the closure of
marked surfaces on which its hyperbolic length is less than ε, for every ε > 0. -/
def IsWPPinchedCurve {g : ℕ} [Fact (2 ≤ g)] (a : Curve g)
    (x : UniformSpace.Completion (TeichmullerSpace g)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    x ∈ closure
      (UniformSpace.Completion.coe' ''
        {X : TeichmullerSpace g | ∃ S : MarkedClosedSurface g,
          mkTeichmuller S = X ∧
            essentialLengthOfHom S.marking.toMonoidHom a.val.toEssentialCurve < ε})

/-- The WP strata for the closed oriented reference surface of genus `g ≥ 2`
(hence of finite type and negative Euler characteristic), indexed by the
multicurve of all pinched curves. -/
structure WPStratumData (g : ℕ) [Fact (2 ≤ g)] where
  strata : Multicurve g → Set (UniformSpace.Completion (TeichmullerSpace g))
  mem_iff (σ : Multicurve g) (x : UniformSpace.Completion (TeichmullerSpace g)) :
    x ∈ strata σ ↔ ∀ a : Curve g, IsWPPinchedCurve a x ↔ a ∈ σ.val
  empty_eq_range : strata (∅ : Multicurve g) =
    Set.range (UniformSpace.Completion.coe' :
      TeichmullerSpace g → UniformSpace.Completion (TeichmullerSpace g))

noncomputable def wpStratumData (g : ℕ) [Fact (2 ≤ g)] : WPStratumData g := sorry

/-- The stratum of surfaces with exactly the curves of `σ` pinched. -/
noncomputable def wpStratum {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) :
    Set (UniformSpace.Completion (TeichmullerSpace g)) :=
  (wpStratumData g).strata σ