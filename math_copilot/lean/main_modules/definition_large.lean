-- definition_large: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_large_1132924c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

universe u

/-- The fixed points of a mapping class on Thurston's projective measured foliation space. -/
def mcgPMFFixedPoints {g : ℕ} [Fact (2 ≤ g)] (a : MappingClassGroup g) :
    Set (ProjectiveMeasuredFoliation g) :=
  MulAction.fixedBy (ProjectiveMeasuredFoliation g) a

/-- Two pseudo-Anosov mapping classes are independent when their two-element sets of
fixed points on the projective measured foliation space are distinct. -/
def IsIndependentPseudoAnosovPair {g : ℕ} [Fact (2 ≤ g)] (a b : MappingClassGroup g) : Prop :=
  IsPseudoAnosov (g := g) a ∧ IsPseudoAnosov (g := g) b ∧
    (mcgPMFFixedPoints (g := g) a).ncard = 2 ∧
    (mcgPMFFixedPoints (g := g) b).ncard = 2 ∧
    mcgPMFFixedPoints (g := g) a ≠ mcgPMFFixedPoints (g := g) b

/-- A sufficiently large subgroup contains an independent pseudo-Anosov pair. -/
def Subgroup.IsSufficientlyLarge {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, IsIndependentPseudoAnosovPair (g := g) a b

/-- A representation into the mapping class group is sufficiently large if its range is. -/
def MonoidHom.IsSufficientlyLarge {π : Type u} [Group π] {g : ℕ} [Fact (2 ≤ g)]
    (ρ : π →* MappingClassGroup g) : Prop :=
  Subgroup.IsSufficientlyLarge (g := g) ρ.range

/-- The explicit fixed-point characterization of a sufficiently large subgroup. -/
theorem Subgroup.IsSufficientlyLarge.mono {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) :
    Subgroup.IsSufficientlyLarge (g := g) H ↔
      ∃ a ∈ H, ∃ b ∈ H,
        IsPseudoAnosov (g := g) a ∧ IsPseudoAnosov (g := g) b ∧
          (mcgPMFFixedPoints (g := g) a).ncard = 2 ∧
          (mcgPMFFixedPoints (g := g) b).ncard = 2 ∧
          mcgPMFFixedPoints (g := g) a ≠ mcgPMFFixedPoints (g := g) b :=
  Iff.rfl

theorem MonoidHom.isSufficientlyLarge_iff_range {π : Type u} [Group π] {g : ℕ}
    [Fact (2 ≤ g)] (ρ : π →* MappingClassGroup g) :
    MonoidHom.IsSufficientlyLarge (g := g) ρ ↔ Subgroup.IsSufficientlyLarge (g := g) ρ.range :=
  Iff.rfl