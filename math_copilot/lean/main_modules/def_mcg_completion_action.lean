-- def_mcg_completion_action: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson UniformSpace

/-- The mapping class action on Teichmüller space, bundled as WP isometries. -/
noncomputable def mcgWPIsometryHom (g : ℕ) [Fact (2 ≤ g)] :
    MappingClassGroup g →* (TeichmullerSpace g ≃ᵢ TeichmullerSpace g) where
  toFun γ :=
    { toEquiv := MulAction.toPerm γ
      isometry_toFun := wp_smul_isometry γ }
  map_one' := by
    apply IsometryEquiv.ext
    intro x
    exact one_smul (MappingClassGroup g) x
  map_mul' γ δ := by
    apply IsometryEquiv.ext
    intro x
    exact mul_smul γ δ x

/-- The mapping class representation on the WP completion, obtained by extending
 each WP isometry of Teichmüller space. -/
noncomputable def mcgCompletionAction (g : ℕ) [Fact (2 ≤ g)] :
    MappingClassGroup g →* (Completion (TeichmullerSpace g) ≃ᵢ Completion (TeichmullerSpace g)) :=
  (IsometryEquiv.completionMonoidHom (TeichmullerSpace g)).comp (mcgWPIsometryHom g)

@[simp] theorem mcgCompletionAction_coe {g : ℕ} [Fact (2 ≤ g)]
    (γ : MappingClassGroup g) (x : TeichmullerSpace g) :
    mcgCompletionAction g γ (Completion.coe' x) = Completion.coe' (γ • x) := by
  change IsometryEquiv.completionMonoidHom (TeichmullerSpace g) (mcgWPIsometryHom g γ)
    (Completion.coe' x) = Completion.coe' (γ • x)
  rw [IsometryEquiv.completionMonoidHom_apply]
  exact IsometryEquiv.completionMap_coe (mcgWPIsometryHom g γ) x

theorem mcgCompletionAction_hom {g : ℕ} [Fact (2 ≤ g)] :
    mcgCompletionAction g 1 = 1 ∧
      ∀ γ δ : MappingClassGroup g,
        mcgCompletionAction g (γ * δ) = mcgCompletionAction g γ * mcgCompletionAction g δ :=
  ⟨(mcgCompletionAction g).map_one, (mcgCompletionAction g).map_mul⟩