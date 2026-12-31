-- definition_prose_a7b464b829: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_a7b464b829_8b145f33) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold

/-- A compact Riemann surface with finitely many punctures and disjoint normalized
holomorphic coordinate disks about them. -/
structure PuncturedRiemannSurface (M : Type*) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M]
    [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] (n : ℕ) where
  puncture : Fin n ↪ M
  coordinate : Fin n → OpenPartialHomeomorph M ℂ
  target_eq : ∀ j, (coordinate j).target = Metric.ball (0 : ℂ) 1
  puncture_mem : ∀ j, puncture j ∈ (coordinate j).source
  centered : ∀ j, coordinate j (puncture j) = 0
  holomorphic : ∀ j, MDifferentiableOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ))
    (coordinate j) (coordinate j).source
  inverse_holomorphic : ∀ j, MDifferentiableOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ))
    (coordinate j).symm (coordinate j).target
  disjoint_sources : Pairwise (fun i j => Disjoint (coordinate i).source (coordinate j).source)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}

/-- The complement of the punctures in the compact surface. -/
def PuncturedRiemannSurface.regularSet (S : PuncturedRiemannSurface M n) : Set M :=
  (Set.range S.puncture)ᶜ

/-- The punctured surface with its subspace topology. -/
abbrev PuncturedRiemannSurface.carrier (S : PuncturedRiemannSurface M n) := ↥S.regularSet

/-- The open coordinate disk of radius `r` at the `j`-th puncture. -/
def PuncturedRiemannSurface.disk (S : PuncturedRiemannSurface M n) (j : Fin n)
    (r : ℝ) : Set M :=
  (S.coordinate j).source ∩ (S.coordinate j) ⁻¹' Metric.ball (0 : ℂ) r

/-- The part of the radius-`r` coordinate disk in the punctured surface. -/
def PuncturedRiemannSurface.puncturedDisk (S : PuncturedRiemannSurface M n) (j : Fin n)
    (r : ℝ) : Set M := S.disk j r ∩ S.regularSet

/-- The core obtained by deleting the punctured radius-`r` disks. -/
def PuncturedRiemannSurface.core (S : PuncturedRiemannSurface M n) (r : ℝ) : Set M :=
  S.regularSet \ ⋃ j, S.puncturedDisk j r

theorem PuncturedRiemannSurface.core_exhaustion (S : PuncturedRiemannSurface M n) (r : ℝ) :
    S.core r = S.regularSet \ ⋃ j, S.puncturedDisk j r := rfl

/-- Larger deleted disks give smaller cores (contract item 2). -/
theorem PuncturedRiemannSurface.isCompact_core (S : PuncturedRiemannSurface M n)
    {r s : ℝ} (h : s ≤ r) : S.core r ⊆ S.core s := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hxs
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxs
  apply hx.2
  refine Set.mem_iUnion.mpr ⟨j, ⟨hj.1.1, ?_⟩, hj.2⟩
  change S.coordinate j x ∈ Metric.ball (0 : ℂ) r
  exact Metric.ball_subset_ball h (show S.coordinate j x ∈ Metric.ball (0 : ℂ) s from hj.1.2)

/-- Inverse coordinates on a punctured disk, regarded as a continuous map into the
punctured surface. -/
def PuncturedRiemannSurface.discInclusion (S : PuncturedRiemannSurface M n) (j : Fin n) :
    C(↥(Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ)), S.carrier) := by
  let e := S.coordinate j
  have ht (z : ↥(Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ))) : (z : ℂ) ∈ e.target := by
    change (z : ℂ) ∈ (S.coordinate j).target
    rw [S.target_eq j]
    exact z.property.1
  have hreg (z : ↥(Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ))) : e.symm z ∈ S.regularSet := by
    change e.symm (z : ℂ) ∉ Set.range S.puncture
    rintro ⟨i, hi⟩
    have hs := e.map_target (ht z)
    have hi' : e.symm (z : ℂ) ∈ (S.coordinate i).source := hi ▸ S.puncture_mem i
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (S.disjoint_sources hne) hs hi'
    subst i
    exact z.property.2 (Set.mem_singleton_iff.mpr ((e.right_inv (ht z)).symm.trans
      ((congrArg (fun x => e x) hi.symm).trans (S.centered j))))
  exact ⟨fun z => ⟨e.symm z, hreg z⟩,
    (e.symm.continuousOn.comp_continuous continuous_subtype_val ht).subtype_mk _⟩

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [TauCeti.IsCATZeroSpace Z]

/-- The representation on the punctured coordinate disk, transported along a path
from the coordinate basepoint to the basepoint of the surface. -/
noncomputable def PuncturedRiemannSurface.localRepresentation (S : PuncturedRiemannSurface M n)
    {b : S.carrier} (ρ : FundamentalGroup S.carrier b →* (Z ≃ᵢ Z)) (j : Fin n)
    (p : Path (S.discInclusion j TauCeti.puncturedDiscBasepoint) b) :
    PuncturedDiscFundamentalGroup →* (Z ≃ᵢ Z) :=
  ρ.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
    (FundamentalGroup.map (S.discInclusion j) TauCeti.puncturedDiscBasepoint))

/-- Data for a proper NPC representation on a punctured compact Riemann surface, with
semisimple peripheral isometries. -/
structure PuncturedSurfaceRepresentation (M : Type*) (Z : Type*) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M]
    [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] [MetricSpace Z] [CompleteSpace Z]
    [TauCeti.IsCATZeroSpace Z] (n : ℕ) where
  surface : PuncturedRiemannSurface M n
  basepoint : surface.carrier
  rho : FundamentalGroup surface.carrier basepoint →* (Z ≃ᵢ Z)
  generators : Finset (FundamentalGroup surface.carrier basepoint)
  generates : Subgroup.closure (generators : Set (FundamentalGroup surface.carrier basepoint)) = ⊤
  proper : IsProperNPCRepresentation rho generators generates
  toBasepoint : ∀ j, Path (surface.discInclusion j TauCeti.puncturedDiscBasepoint) basepoint
  semisimple : ∀ j, Metric.IsSemisimple
    (puncturedDiscMonodromy (surface.localRepresentation rho j (toBasepoint j)))

/-- The peripheral isometry for the positive meridian about puncture `j`. -/
noncomputable def PuncturedSurfaceRepresentation.peripheral
    (A : PuncturedSurfaceRepresentation M Z n) (j : Fin n) : Z ≃ᵢ Z :=
  puncturedDiscMonodromy (A.surface.localRepresentation A.rho j (A.toBasepoint j))

/-- The circle energy at the `j`-th puncture. -/
noncomputable def PuncturedSurfaceRepresentation.energy
    (A : PuncturedSurfaceRepresentation M Z n) (j : Fin n) : ℝ :=
  circleEnergy (A.peripheral j)

theorem PuncturedSurfaceRepresentation.energy_eq
    (A : PuncturedSurfaceRepresentation M Z n) (j : Fin n) :
    A.energy j = Metric.translationLength (A.peripheral j) ^ 2 / (2 * Real.pi) := rfl

/-- The representation of the left deck action of the chosen universal cover.
The endpoint identification lands in the opposite group, so a deck element `g`
is sent to `op g⁻¹` before applying the inverse identification. -/
noncomputable def PuncturedSurfaceRepresentation.deckRepresentation
    (A : PuncturedSurfaceRepresentation M Z n) {E G : Type*}
    [TopologicalSpace E] [SimplyConnectedSpace E] [Group G] [MulAction G E]
    {p : E → A.surface.carrier} (hp : IsQuotientCoveringMap p G)
    (e : ↥(p ⁻¹' {A.basepoint})) : G →* (Z ≃ᵢ Z) :=
  A.rho.comp ((MulEquiv.inv' G).trans (hp.fundamentalGroupEquiv e).symm).toMonoidHom

/-- Flat bundle sections presented as equivariant maps for the deck representation. -/
abbrev PuncturedSurfaceRepresentation.Section
    (A : PuncturedSurfaceRepresentation M Z n) {E G : Type*}
    [TopologicalSpace E] [SimplyConnectedSpace E] [Group G] [MulAction G E]
    {p : E → A.surface.carrier} (hp : IsQuotientCoveringMap p G)
    (e : ↥(p ⁻¹' {A.basepoint})) :=
  FlatBundleSection (A.deckRepresentation hp e) E