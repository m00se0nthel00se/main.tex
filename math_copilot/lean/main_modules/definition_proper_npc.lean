-- definition_proper_npc: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_proper_npc_939156fa) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- The maximum displacement by the generators at `P`. For the empty
finset the displacement is defined to be zero. -/
noncomputable def generatorDisplacement {G X : Type*} [Group G] [MetricSpace X]
    (ρ : G →* (X ≃ᵢ X)) (Λ : Finset G) (P : X) : ℝ :=
  ((Λ.sup (fun g => nndist (ρ g P) P) : NNReal) : ℝ)

/-- Properness of an isometric representation on a complete CAT(0) space:
all sublevel sets of the displacement for the given finite generating set
are metrically bounded. -/
def IsProperNPCRepresentation {G X : Type*} [Group G] [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    (ρ : G →* (X ≃ᵢ X)) (Λ : Finset G)
    (_hgen : Subgroup.closure (Λ : Set G) = ⊤) : Prop :=
  ∀ c : ℝ, Bornology.IsBounded {P : X | generatorDisplacement ρ Λ P ≤ c}

theorem IsProperNPCRepresentation.of_bounded_sublevels {G X : Type*}
    [Group G] [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    {ρ : G →* (X ≃ᵢ X)} {Λ : Finset G}
    {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (h : ∀ c : ℝ, Bornology.IsBounded {P : X | generatorDisplacement ρ Λ P ≤ c}) :
    IsProperNPCRepresentation ρ Λ hgen := h

theorem IsProperNPCRepresentation.bounded_sublevel {G X : Type*}
    [Group G] [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    {ρ : G →* (X ≃ᵢ X)} {Λ : Finset G}
    {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (h : IsProperNPCRepresentation ρ Λ hgen) (c : ℝ) :
    Bornology.IsBounded {P : X | generatorDisplacement ρ Λ P ≤ c} := h c