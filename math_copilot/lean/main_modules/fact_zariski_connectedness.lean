-- fact_zariski_connectedness: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_zariski_connectedness_8814e791) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)

/-- A connected proper complex scheme has connected complex points in the analytic topology. -/
theorem connectedSpace_analytification_of_proper (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    [ConnectedSpace (X : Type)] : ConnectedSpace (X.Analytification ℂ) := by
  sorry

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [QuasiCompact (X ↘ Spec (.of ℂ))] [QuasiCompact (Y ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  [IsReduced X] [IsIntegral Y] [IsNormalScheme Y]

/-- The scheme fibers of a proper birational morphism onto a normal complex variety are connected. -/
theorem proper_birational_connected_fibers (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of ℂ))] [IsProper f] [IsBirational f]
    (hdom : ∀ C ∈ irreducibleComponents (X : Type), Dense (f '' C)) :
    ∀ y : Y, ConnectedSpace (f.fiber y : Type) := by
  sorry

/-- The fibers on complex points are connected in the analytic topology. -/
theorem proper_birational_connected_analytic_fibers (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of ℂ))] [IsProper f] [IsBirational f]
    (hdom : ∀ C ∈ irreducibleComponents (X : Type), Dense (f '' C)) :
    ∀ y : Y.Analytification ℂ, IsConnected (f.analytificationMap ⁻¹' {y}) := by
  sorry