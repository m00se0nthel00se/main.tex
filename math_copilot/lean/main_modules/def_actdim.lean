-- def_actdim: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_actdim_58dec032) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped ENat

universe u

/-- `G` acts properly by homeomorphisms on a contractible topological
`n`-manifold without boundary. -/
def AdmitsProperContractibleManifoldAction (G : Type u) [Group G] (n : ℕ) : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X) (a : MulAction G X),
    letI := t
    letI := a
    T2Space X ∧ SecondCountableTopology X ∧
      Nonempty (ChartedSpace (Fin n → ℝ) X) ∧ ContractibleSpace X ∧
      ContinuousConstSMul G X ∧ ProperlyDiscontinuousSMul G X

/-- The least dimension of a contractible manifold admitting a properly
 discontinuous action of `G`, or `⊤` if there is no such manifold. -/
noncomputable def actdim (G : Type u) [Group G] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, AdmitsProperContractibleManifoldAction G n ∧ d = (n : ℕ∞)}