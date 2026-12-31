-- def_boundary_blowup: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_boundary_blowup_e5b66564) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory

open TauCeti (Compactification)

open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The underlying library compactification, literally the object of the given dense compactification. -/
abbrev QPCompactification.toCompactification (C : QPCompactification S) :
    Compactification (S.X_alg ↘ Spec (.of ℂ)) :=
  C.denseCompactification.obj

/-- A single library boundary blow-up. The source identification permits a different
presentation of the same compactification; it is an isomorphism of compactifications,
not just an isomorphism of ambient schemes. -/
def QPCompactification.IsBoundaryBlowupStep {X B : Scheme.{0}} {f : X ⟶ B}
    (C₁ C₀ : Compactification f) (ν : C₁ ⟶ C₀) : Prop :=
  ∃ (I : C₀.Xbar.IdealSheafData) (hI : C₀.IsBoundarySupported I)
    (hfg : ∀ U : C₀.Xbar.affineOpens, (I.ideal U).FG)
    (e : C₁ ≅ C₀.blowupAtBoundary I hI hfg),
    ν = e.hom ≫ C₀.blowupAtBoundaryToSelf I hI hfg

universe u v w

/-- Finite composites of the specified steps, including the empty composite. -/
inductive BoundaryBlowupComposite {D : Type v} [Category.{w} D] {I : Type u} {A : I → D}
    (step : (i j : I) → (A i ⟶ A j) → Prop) :
    (i j : I) → (A i ⟶ A j) → Prop
  | nil (i : I) : BoundaryBlowupComposite step i i (𝟙 (A i))
  | cons {i j k : I} {ν : A i ⟶ A j} {μ : A j ⟶ A k}
      (head : step i j ν) (tail : BoundaryBlowupComposite step j k μ) :
      BoundaryBlowupComposite step i k (ν ≫ μ)

/-- A boundary blow-up is the underlying scheme map of a finite composite of library
boundary blow-ups in the category of compactifications of the fixed structure map.
Only the endpoints need a specified projective presentation. -/
def QPCompactification.IsBoundaryBlowup (C₁ C₀ : QPCompactification S)
    (μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg) : Prop :=
  ∃ ν : C₁.toCompactification ⟶ C₀.toCompactification,
    BoundaryBlowupComposite (A := id) QPCompactification.IsBoundaryBlowupStep
      C₁.toCompactification C₀.toCompactification ν ∧ ν.hom.h = μ

/-- The map on the projective zero loci, obtained by transporting the complex-point map. -/
noncomputable def QPCompactification.boundaryBlowupAnalyticMap
    (C₁ C₀ : QPCompactification S) (μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg)
    [μ.IsOver (Spec (.of ℂ))] : C₁.analyticSpace → C₀.analyticSpace :=
  C₀.kappa ∘ QPComplexPoint.map μ ∘ C₁.kappa.symm

/-- The empty composite is the identity. -/
theorem QPCompactification.isBoundaryBlowup_id (C : QPCompactification S) :
    C.IsBoundaryBlowup C (𝟙 C.Xbar_alg) :=
  ⟨𝟙 C.toCompactification, BoundaryBlowupComposite.nil _, rfl⟩

/-- The morphism of compactifications commutes with the given open embeddings. -/
theorem QPCompactification.IsBoundaryBlowup.restrictsToIdentity
    {C₁ C₀ : QPCompactification S} {μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg}
    (h : C₁.IsBoundaryBlowup C₀ μ) : C₁.j ≫ μ = C₀.j := by
  obtain ⟨ν, _, rfl⟩ := h
  exact ν.hom.ι_h

/-- A stage is the structure morphism of the boundary-supported scheme blow-up,
after identifying its source with the blow-up compactification. -/
theorem QPCompactification.IsBoundaryBlowupStep.schemeBlowup
    {X B : Scheme.{0}} {f : X ⟶ B} {C₁ C₀ : Compactification f} {ν : C₁ ⟶ C₀}
    (h : QPCompactification.IsBoundaryBlowupStep C₁ C₀ ν) :
    ∃ (I : C₀.Xbar.IdealSheafData) (hI : C₀.IsBoundarySupported I)
      (hfg : ∀ U : C₀.Xbar.affineOpens, (I.ideal U).FG)
      (e : C₁ ≅ C₀.blowupAtBoundary I hI hfg),
      ν.hom.h = e.hom.hom.h ≫ I.blowupToBase ∧
        C₀.blowupAtBoundaryJ I hI ≫ I.blowupToBase = C₀.j := by
  obtain ⟨I, hI, hfg, e, rfl⟩ := h
  exact ⟨I, hI, hfg, e, rfl, C₀.blowupAtBoundaryJ_blowupToBase I hI⟩

/-- An encoding helper for using the transported map of a boundary blow-up. -/
abbrev QPCompactification.IsBoundaryBlowup.isOver
    {C₁ C₀ : QPCompactification S} {μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg}
    (h : C₁.IsBoundaryBlowup C₀ μ) : μ.IsOver (Spec (.of ℂ)) := by
  obtain ⟨ν, _, rfl⟩ := h
  exact (Scheme.Hom.isOver_iff _).mpr ν.hom.h_π

/-- The transported map restricts to the identity on the common open manifold. -/
theorem QPCompactification.IsBoundaryBlowup.analyticMap_inclusion
    {C₁ C₀ : QPCompactification S} {μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg}
    (h : C₁.IsBoundaryBlowup C₀ μ) (x : M) :
    letI := h.isOver
    C₁.boundaryBlowupAnalyticMap C₀ μ (C₁.inclusion x) = C₀.inclusion x := by
  letI := h.isOver
  unfold QPCompactification.boundaryBlowupAnalyticMap QPCompactification.inclusion
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  apply Subtype.ext
  change ((S.iota x).val ≫ C₁.j) ≫ μ = (S.iota x).val ≫ C₀.j
  rw [Category.assoc, h.restrictsToIdentity]

/-- Auxiliary predicate: a morphism of compactifications is an isomorphism over the
interior and its preimage of the interior is the interior. -/
def bbAux_IsIsoOverInterior {X B : Scheme.{0}} {f : X ⟶ B} {C₁ C₀ : Compactification f}
    (ν : C₁ ⟶ C₀) : Prop :=
  ν.hom.h ⁻¹ᵁ C₀.j.opensRange = C₁.j.opensRange ∧ IsIso (ν.hom.h ∣_ C₀.j.opensRange)

theorem bbAux_IsIsoOverInterior.id {X B : Scheme.{0}} {f : X ⟶ B} (C : Compactification f) :
    bbAux_IsIsoOverInterior (𝟙 C) := by
  refine ⟨?_, ?_⟩
  · change (𝟙 C.Xbar) ⁻¹ᵁ C.j.opensRange = C.j.opensRange
    simp
  · change IsIso ((𝟙 C.Xbar) ∣_ C.j.opensRange)
    rw [morphismRestrict_id]
    exact IsIso.id _

theorem bbAux_IsIsoOverInterior.comp {X B : Scheme.{0}} {f : X ⟶ B}
    {C₁ C₂ C₃ : Compactification f} {ν₁ : C₁ ⟶ C₂} {ν₂ : C₂ ⟶ C₃}
    (h₁ : bbAux_IsIsoOverInterior ν₁) (h₂ : bbAux_IsIsoOverInterior ν₂) :
    bbAux_IsIsoOverInterior (ν₁ ≫ ν₂) := by
  obtain ⟨e₁, i₁⟩ := h₁
  obtain ⟨e₂, i₂⟩ := h₂
  refine ⟨?_, ?_⟩
  · change (ν₁.hom.h ≫ ν₂.hom.h) ⁻¹ᵁ C₃.j.opensRange = C₁.j.opensRange
    rw [Scheme.Hom.comp_preimage, e₂, e₁]
  · haveI : IsIso (ν₁.hom.h ∣_ (ν₂.hom.h ⁻¹ᵁ C₃.j.opensRange)) := by rw [e₂]; exact i₁
    change IsIso ((ν₁.hom.h ≫ ν₂.hom.h) ∣_ C₃.j.opensRange)
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ this i₂

theorem bbAux_IsIsoOverInterior.of_iso {X B : Scheme.{0}} {f : X ⟶ B}
    {C₁ C₂ : Compactification f} (e : C₁ ≅ C₂) :
    bbAux_IsIsoOverInterior e.hom := by
  have h1 : e.hom.hom.h ≫ e.inv.hom.h = 𝟙 _ :=
    congrArg (fun φ : C₁ ⟶ C₁ => φ.hom.h) e.hom_inv_id
  have h2 : e.inv.hom.h ≫ e.hom.hom.h = 𝟙 _ :=
    congrArg (fun φ : C₂ ⟶ C₂ => φ.hom.h) e.inv_hom_id
  haveI : IsIso e.hom.hom.h := ⟨e.inv.hom.h, h1, h2⟩
  haveI : IsOpenImmersion C₁.j := C₁.property.1
  refine ⟨?_, ?_⟩
  · have hj : C₂.j = C₁.j ≫ e.hom.hom.h := e.hom.hom.ι_h.symm
    apply TopologicalSpace.Opens.ext
    ext y
    change e.hom.hom.h y ∈ C₂.j.opensRange ↔ y ∈ C₁.j.opensRange
    simp only [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, Set.mem_range]
    have hcomp : ∀ x, C₂.j x = e.hom.hom.h (C₁.j x) := by
      intro x
      rw [hj]
      rfl
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, (Scheme.Hom.homeomorph e.hom.hom.h).injective ?_⟩
      change e.hom.hom.h (C₁.j x) = e.hom.hom.h y
      rw [← hcomp]
      exact hx
    · rintro ⟨x, rfl⟩
      exact ⟨x, hcomp x⟩
  · infer_instance

theorem bbAux_IsIsoOverInterior.blowup {X B : Scheme.{0}} {f : X ⟶ B}
    (C : Compactification f) (I : C.Xbar.IdealSheafData) (hI : C.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG) :
    bbAux_IsIsoOverInterior (C.blowupAtBoundaryToSelf I hI hfg) := by
  have hdisj : Disjoint (C.j.opensRange : Set C.Xbar) (I.support : Set C.Xbar) :=
    Set.disjoint_left.mpr fun x hx hx' => (hI hx') hx
  haveI hiso : IsIso (I.blowupToBase ∣_ C.j.opensRange) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hJ : C.blowupAtBoundaryJ I hI ≫ I.blowupToBase = C.j :=
    C.blowupAtBoundaryJ_blowupToBase I hI
  refine ⟨?_, hiso⟩
  change I.blowupToBase ⁻¹ᵁ C.j.opensRange = (C.blowupAtBoundaryJ I hI).opensRange
  apply TopologicalSpace.Opens.ext
  ext y
  change I.blowupToBase y ∈ C.j.opensRange ↔ y ∈ (C.blowupAtBoundaryJ I hI).opensRange
  have hcomp : ∀ x, C.j x = I.blowupToBase (C.blowupAtBoundaryJ I hI x) := by
    intro x; rw [← hJ]; rfl
  constructor
  · intro hy
    obtain ⟨x, hx⟩ : ∃ x, C.j x = I.blowupToBase y := by
      rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at hy
      exact hy
    have hz : I.blowupToBase (C.blowupAtBoundaryJ I hI x) ∈ C.j.opensRange := by
      rw [← hcomp, ← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
      exact ⟨x, rfl⟩
    have key : (I.blowupToBase ∣_ C.j.opensRange) ⟨y, hy⟩ =
        (I.blowupToBase ∣_ C.j.opensRange) ⟨C.blowupAtBoundaryJ I hI x, hz⟩ := by
      rw [morphismRestrict_base]
      exact Subtype.ext (hx.symm.trans (hcomp x))
    have := congrArg Subtype.val
      ((Scheme.Hom.homeomorph (I.blowupToBase ∣_ C.j.opensRange)).injective key)
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
    exact ⟨x, this.symm⟩
  · intro hy
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at hy
    obtain ⟨x, rfl⟩ := hy
    rw [← hcomp, ← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
    exact ⟨x, rfl⟩

theorem bbAux_IsIsoOverInterior.of_step {X B : Scheme.{0}} {f : X ⟶ B}
    {C₁ C₀ : Compactification f} {ν : C₁ ⟶ C₀}
    (h : QPCompactification.IsBoundaryBlowupStep C₁ C₀ ν) : bbAux_IsIsoOverInterior ν := by
  obtain ⟨I, hI, hfg, e, rfl⟩ := h
  exact (bbAux_IsIsoOverInterior.of_iso e).comp (bbAux_IsIsoOverInterior.blowup C₀ I hI hfg)

theorem bbAux_IsIsoOverInterior.of_composite {X B : Scheme.{0}} {f : X ⟶ B}
    {C₁ C₀ : Compactification f} {ν : C₁ ⟶ C₀}
    (h : @BoundaryBlowupComposite (Compactification f) _ (Compactification f)
      (fun C : Compactification f => C) QPCompactification.IsBoundaryBlowupStep C₁ C₀ ν) :
    bbAux_IsIsoOverInterior ν :=
  match C₁, C₀, ν, h with
  | _, _, _, .nil C => bbAux_IsIsoOverInterior.id C
  | _, _, _, .cons head tail =>
    (bbAux_IsIsoOverInterior.of_step head).comp (bbAux_IsIsoOverInterior.of_composite tail)

/-- Boundary blow-ups are proper and are isomorphisms over the open variety. The
library inputs for the canonical stages are `isProper_blowupToBase_of_isLocallyNoetherian`
and `isIso_blowupToBase_restrict_of_disjoint_support`. -/
theorem QPCompactification.IsBoundaryBlowup.proper_and_isIso_restrict
    {C₁ C₀ : QPCompactification S} {μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg}
    (h : C₁.IsBoundaryBlowup C₀ μ) :
    IsProper μ ∧ IsIso (μ ∣_ C₀.j.opensRange) := by
  obtain ⟨ν, hν, rfl⟩ := h
  refine ⟨?_, (bbAux_IsIsoOverInterior.of_composite hν).2⟩
  haveI : IsProper C₀.toCompactification.obj.π := C₀.toCompactification.property.2.2
  have h1 : IsProper (ν.hom.h ≫ C₀.toCompactification.obj.π) := by
    rw [ν.hom.h_π]
    exact C₁.toCompactification.property.2.2
  exact IsProper.comp_iff.mp h1
/-

#print TauCeti.Compactification.p
#print TauCeti.Compactification.Xbar
#print TauCeti.Compactification.j
#check @AlgebraicGeometry.morphismRestrict_id
#check @AlgebraicGeometry.Scheme.preimage_comp
#check @AlgebraicGeometry.Scheme.Hom.comp_preimage
#check @AlgebraicGeometry.Scheme.preimage_id
#check @AlgebraicGeometry.IsProper.comp_iff
#check @AlgebraicGeometry.Scheme.Opens.ι_apply
example {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] : Function.Injective f := by exact?
example {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) : (f ≫ g) ⁻¹ᵁ U = f ⁻¹ᵁ g ⁻¹ᵁ U := by exact?
#check @AlgebraicGeometry.IsProper.of_comp_of_isSeparated
#check @AlgebraicGeometry.morphismRestrict_comp
#check @AlgebraicGeometry.morphismRestrict_base
#check @AlgebraicGeometry.morphismRestrict_ι
#check @AlgebraicGeometry.Scheme.Hom.opensRange_comp
#check @AlgebraicGeometry.Scheme.Hom.preimage_image_eq
#check @AlgebraicGeometry.Scheme.Hom.preimage_comp
#check @AlgebraicGeometry.Scheme.comp_preimage
#check @AlgebraicGeometry.Scheme.Hom.homeomorph
#check @AlgebraicGeometry.Scheme.Opens.ι_injective
#check @CategoryTheory.Factorisation.Hom.h_π
#check @CategoryTheory.Factorisation.Hom.ι_h
example {X : Scheme} [IsProper (X ↘ Spec (.of ℂ))] [X.Over (Spec (.of ℂ))] : IsLocallyNoetherian X := by infer_instance
example {X Y : Scheme} (f : X ⟶ Y) [IsIso f] : IsProper f := inferInstance
example {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper (f ≫ g)] [IsProper g] : IsProper f := by
  exact?
#print TauCeti.compactificationProperty
#check @TauCeti.Compactification.Xbar
#check @TauCeti.Compactification.j
#check @TauCeti.Compactification.boundaryCloseds
#print TauCeti.Compactification.boundaryCloseds
#check @TauCeti.Compactification.blowupAtBoundaryJ
#print TauCeti.Compactification.blowupAtBoundaryToSelf
#print TauCeti.Compactification.blowupAtBoundary
#check @TauCeti.Compactification.blowupAtBoundaryToSelf
#check @TauCeti.Compactification.Hom
#print TauCeti.Compactification.Hom
#print TauCeti.Compactification
#check @TauCeti.Compactification.blowupAtBoundaryJ_blowupToBase
#check @AlgebraicGeometry.Scheme.IdealSheafData.isProper_blowupToBase_of_isLocallyNoetherian
#check @AlgebraicGeometry.Scheme.IdealSheafData.isIso_blowupToBase_restrict_of_disjoint_support
#print TauCeti.Compactification.IsBoundarySupported

-/
