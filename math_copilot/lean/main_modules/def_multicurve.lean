-- def_multicurve: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_multicurve_4fc7c857) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- A finite family of isotopy classes whose distinct elements have disjoint representatives. -/
def IsMulticurve {g : ℕ} (s : Finset (Curve g)) : Prop :=
  (s : Set (Curve g)).Pairwise (fun a b =>
    AreDisjointEssentialCurves g 0 a.val.toEssentialCurve b.val.toEssentialCurve)

/-- A multicurve, including the empty one. -/
def Multicurve (g : ℕ) : Type := {s : Finset (Curve g) // IsMulticurve s}

theorem Multicurve.empty_isMulticurve (g : ℕ) : IsMulticurve (∅ : Finset (Curve g)) := by
  intro a ha
  exact (Finset.notMem_empty a ha).elim

instance instEmptyCollectionMulticurve (g : ℕ) : EmptyCollection (Multicurve g) :=
  ⟨⟨∅, Multicurve.empty_isMulticurve g⟩⟩

/-- The finite image of a family of curves under a mapping class. -/
noncomputable def Multicurve.image {g : ℕ} (γ : MappingClassGroup g)
    (s : Finset (Curve g)) : Finset (Curve g) := by
  classical
  exact s.image (fun a => γ • a)

theorem Multicurve.image_isMulticurve {g : ℕ} (γ : MappingClassGroup g)
    {s : Finset (Curve g)} (hs : IsMulticurve s) : IsMulticurve (Multicurve.image γ s) := by
  classical
  intro a ha b hb hab
  change a ∈ Multicurve.image γ s at ha
  change b ∈ Multicurve.image γ s at hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := fun h => hab (congrArg (γ • ·) h)
  exact ((Curve.disjoint_smul_iff γ x y).2 ⟨hxy, hs hx hy hxy⟩).2

noncomputable instance instMulActionMappingClassGroupMulticurve (g : ℕ) :
    MulAction (MappingClassGroup g) (Multicurve g) where
  smul γ s := ⟨Multicurve.image γ s.val, Multicurve.image_isMulticurve γ s.property⟩
  one_smul s := by
    classical
    apply Subtype.ext
    change Multicurve.image (1 : MappingClassGroup g) s.val = s.val
    simp [Multicurve.image]
  mul_smul γ δ s := by
    classical
    apply Subtype.ext
    change Multicurve.image (γ * δ) s.val = Multicurve.image γ (Multicurve.image δ s.val)
    simp [Multicurve.image, Finset.image_image, Function.comp_def, mul_smul]