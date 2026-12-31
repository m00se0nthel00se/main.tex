-- def_pmf: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_pmf_6e88a05f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- The Thurston boundary of genus-`g` Teichmüller space as a topological space. -/
noncomputable def pmfSpace (g : ℕ) [Fact (2 ≤ g)] : TopCat.{0} := sorry

/-- The points of the projective measured foliation boundary. -/
def ProjectiveMeasuredFoliation (g : ℕ) [Fact (2 ≤ g)] : Type := pmfSpace g

instance instTopologicalSpaceProjectiveMeasuredFoliation (g : ℕ) [Fact (2 ≤ g)] :
    TopologicalSpace (ProjectiveMeasuredFoliation g) := (pmfSpace g).str

/-- The natural action on the Thurston boundary, bundled by homeomorphisms. -/
noncomputable def pmfAction (g : ℕ) [Fact (2 ≤ g)] : MappingClassGroup g →*
    (ProjectiveMeasuredFoliation g ≃ₜ ProjectiveMeasuredFoliation g) := sorry

noncomputable instance instMulActionMappingClassGroupPMF (g : ℕ) [Fact (2 ≤ g)] :
    MulAction (MappingClassGroup g) (ProjectiveMeasuredFoliation g) :=
  MulAction.compHom (ProjectiveMeasuredFoliation g) (pmfAction g)

/-- For the discrete mapping class group, continuity of the action means continuity of
translation by each mapping class. -/
instance instContinuousConstSMulMappingClassGroupPMF (g : ℕ) [Fact (2 ≤ g)] :
    ContinuousConstSMul (MappingClassGroup g) (ProjectiveMeasuredFoliation g) where
  continuous_const_smul γ := (pmfAction g γ).continuous

instance instTopologicalSpaceMappingClassGroupPMF (g : ℕ) :
    TopologicalSpace (MappingClassGroup g) := ⊥

instance instDiscreteTopologyMappingClassGroupPMF (g : ℕ) :
    DiscreteTopology (MappingClassGroup g) := ⟨rfl⟩

instance instContinuousSMulMappingClassGroupPMF (g : ℕ) [Fact (2 ≤ g)] :
    ContinuousSMul (MappingClassGroup g) (ProjectiveMeasuredFoliation g) where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun γ =>
    (pmfAction g γ).continuous