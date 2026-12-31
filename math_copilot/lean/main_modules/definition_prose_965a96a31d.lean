-- definition_prose_965a96a31d: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_965a96a31d_5c97dd12) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
open scoped Manifold

/-- The fixed cutoff radius `R`. -/
noncomputable def normalTubeCutoffRadius : ℝ := 1 / 4

variable {M A ι : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
  {D : ι → Set A} {charts : ∀ j, ChartedSpace ℂ (D j)}

/-- The union of the radius-`r` normal tubes, pulled back to the open manifold. -/
def normalTubeOpenUnion (T : ∀ j, @UnitaryNormalTube A _ _ (D j) (charts j))
    (incl : M → A) (r : ℝ) : Set M :=
  incl ⁻¹' (⋃ j, @UnitaryNormalTube.openRegionAtRadius A _ _ (D j) (charts j) (T j) r)

/-- The part of the open manifold outside the radius-`r` tubes. -/
def normalTubeTruncation (T : ∀ j, @UnitaryNormalTube A _ _ (D j) (charts j))
    (incl : M → A) (r : ℝ) : Set M := (normalTubeOpenUnion T incl r)ᶜ

/-- The annular region, with closure taken in the open manifold. -/
def normalTubeAnnulus [TopologicalSpace M]
    (T : ∀ j, @UnitaryNormalTube A _ _ (D j) (charts j))
    (incl : M → A) (r₁ r₂ : ℝ) (_h₁ : 0 < r₁) (_h₁₂ : r₁ < r₂)
    (_h₂ : r₂ ≤ normalTubeCutoffRadius) : Set M :=
  normalTubeOpenUnion T incl r₂ \ closure (normalTubeOpenUnion T incl r₁)

theorem normalTubeOpenUnion_mono (T : ∀ j, @UnitaryNormalTube A _ _ (D j) (charts j))
    (incl : M → A) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    normalTubeOpenUnion T incl r₁ ⊆ normalTubeOpenUnion T incl r₂ := by
  simp only [normalTubeOpenUnion, Set.preimage_iUnion,
    UnitaryNormalTube.openRegionAtRadius, Set.mem_iUnion, Set.mem_preimage,
    Set.mem_ofPred_eq, Set.subset_def]
  rintro x ⟨j, b, hy, hr⟩
  exact ⟨j, b, hy, lt_of_lt_of_le hr h⟩

theorem normalTubeAnnulus_disjoint_truncation [TopologicalSpace M]
    (T : ∀ j, @UnitaryNormalTube A _ _ (D j) (charts j)) (incl : M → A) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius) :
    Disjoint (normalTubeAnnulus T incl r₁ r₂ h₁ h₁₂ h₂) (normalTubeTruncation T incl r₂) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact hy hx.1

theorem normalTubeTruncation_union_openUnion
    (T : ∀ j, @UnitaryNormalTube A _ _ (D j) (charts j)) (incl : M → A) (r : ℝ) :
    normalTubeTruncation T incl r ∪ normalTubeOpenUnion T incl r = Set.univ := by
  simp [normalTubeTruncation]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
  [ConnectedSpace X] {S : SmoothQuasiProjectiveStructure E X}
  {C : QPCompactification S} {B : C.SNCBoundary}

/-- The union `𝒟_r` of the open normal tubes in the given open manifold. -/
noncomputable def QPCompactification.NormalTubes.openTubeUnion (T : C.NormalTubes B)
    (r : ℝ) : Set X :=
  letI := T.ambientCharts
  normalTubeOpenUnion (charts := T.componentCharts) T.tube C.inclusion r

/-- The complement `M_r` in the given open manifold. -/
noncomputable def QPCompactification.NormalTubes.truncatedManifold (T : C.NormalTubes B)
    (r : ℝ) : Set X :=
  letI := T.ambientCharts
  normalTubeTruncation (charts := T.componentCharts) T.tube C.inclusion r

/-- The annulus `𝒟_{r₁,r₂}` in the given open manifold. -/
noncomputable def QPCompactification.NormalTubes.tubeAnnulus (T : C.NormalTubes B)
    (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius) : Set X :=
  letI := T.ambientCharts
  normalTubeAnnulus (charts := T.componentCharts) T.tube C.inclusion r₁ r₂ h₁ h₁₂ h₂