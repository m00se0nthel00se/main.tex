-- fact_de_rham_local: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_de_rham_local_801a77cc) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory CategoryTheory.Limits TauCeti TopologicalSpace Opposite
open scoped Manifold TensorProduct ContDiff

set_option maxHeartbeats 2500000

universe u

/-- Parallel sections over an open set are invariant under transport along its paths. -/
def flatSectionsOn {X : Type u} [TopologicalSpace X]
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (U : Opens X) :
    Submodule ℝ (∀ x : U, L.obj (FundamentalGroupoid.mk (x : X))) where
  carrier := {s | ∀ (x y : U) (p : Path x y),
    L.map ((FundamentalGroupoid.map U.inclusion'.hom).map (Path.Homotopic.Quotient.mk p))
      (s x) = s y}
  zero_mem' := by
    intro x y p
    exact map_zero (L.map ((FundamentalGroupoid.map U.inclusion'.hom).map (Path.Homotopic.Quotient.mk p))).hom
  add_mem' := by
    intro a b ha hb x y p
    change (L.map _).hom (a x + b x) = a y + b y
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (ha x y p) (hb x y p))
  smul_mem' := by
    intro c a ha x y p
    change (L.map _).hom (c • a x) = c • a y
    exact (map_smul _ _ _).trans (congrArg (c • ·) (ha x y p))

theorem flatSectionsOn_pullback_mem {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y))
    (U : Opens X) (V : Opens Y) (h : ∀ x : U, f x ∈ V) (s : flatSectionsOn L V) :
    (fun x : U => s.1 ⟨f x, h x⟩) ∈ flatSectionsOn ((LocalCoefficientSystem.pullback f).obj L) U := by sorry

noncomputable def flatSectionsPullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y))
    (U : Opens X) (V : Opens Y) (h : ∀ x : U, f x ∈ V) :
    LinearMap (RingHom.id ℝ) (flatSectionsOn L V)
      (flatSectionsOn ((LocalCoefficientSystem.pullback f).obj L) U) where
  toFun s := ⟨fun x => s.1 ⟨f x, h x⟩, flatSectionsOn_pullback_mem f L U V h s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatSectionsOn_restrict_mem {X : Type u} [TopologicalSpace X]
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) {U V : Opens X} (h : U ≤ V)
    (s : flatSectionsOn L V) : (fun x : U => s.1 ⟨x, h x.2⟩) ∈ flatSectionsOn L U := by sorry

noncomputable def flatSectionsPresheaf {X : Type u} [TopologicalSpace X]
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℝ where
  obj U := ModuleCat.of ℝ (flatSectionsOn L (unop U))
  map h := ModuleCat.ofHom {
    toFun := fun s => ⟨fun x => s.1 ⟨x, (leOfHom h.unop) x.2⟩,
      flatSectionsOn_restrict_mem L (leOfHom h.unop) s⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def flatCoefficientSheaf {X : Type u} [TopologicalSpace X]
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) : (TopCat.of X).Sheaf (ModuleCat.{u} ℝ) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℝ)).obj (flatSectionsPresheaf L)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

noncomputable def scalarFormRestriction (k : ℕ) {U V : Opens X} (h : U ≤ V) :
    LinearMap (RingHom.id ℝ) (SmoothForm 𝓘(ℝ, E) V ℝ k) (SmoothForm 𝓘(ℝ, E) U ℝ k) :=
  SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)

theorem scalarFormRestriction_id (k : ℕ) (U : Opens X) :
    scalarFormRestriction (E := E) k (le_refl U) = LinearMap.id := by sorry

theorem scalarFormRestriction_comp (k : ℕ) {U V W : Opens X} (h : U ≤ V) (g : V ≤ W) :
    scalarFormRestriction (E := E) k (h.trans g) =
      (scalarFormRestriction k h).comp (scalarFormRestriction k g) := by sorry

noncomputable def scalarSmoothFormPresheaf (k : ℕ) : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℝ where
  obj U := ModuleCat.of ℝ (SmoothForm 𝓘(ℝ, E) (↑(unop U) : Type u) ℝ k)
  map h := ModuleCat.ofHom (scalarFormRestriction k (leOfHom h.unop))
  map_id U := by rw [scalarFormRestriction_id]; rfl
  map_comp h g := by rw [scalarFormRestriction_comp k (leOfHom g.unop) (leOfHom h.unop)]; rfl

/-- Pointwise algebraic tensor product of presheaves of real vector spaces. -/
noncomputable def formPresheafTensor {S : Type u} [TopologicalSpace S]
    (A B : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} ℝ) : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} ℝ where
  obj U := ModuleCat.of ℝ (TensorProduct ℝ (A.obj U) (B.obj U))
  map h := ModuleCat.ofHom (TensorProduct.map (A.map h).hom (B.map h).hom)
  map_id U := by simp [TensorProduct.map_id]
  map_comp h g := by
    apply ModuleCat.hom_ext
    simpa only [Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
      TensorProduct.map_comp (A.map g).hom (B.map g).hom (A.map h).hom (B.map h).hom

theorem formPresheafTensorMap_naturality {S : Type u} [TopologicalSpace S]
    {A B C D : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} ℝ} (f : A ⟶ C) (g : B ⟶ D)
    {U V : (Opens S)ᵒᵖ} (h : U ⟶ V) :
    (formPresheafTensor A B).map h ≫
      ModuleCat.ofHom (TensorProduct.map (f.app V).hom (g.app V).hom) =
    ModuleCat.ofHom (TensorProduct.map (f.app U).hom (g.app U).hom) ≫
      (formPresheafTensor C D).map h := by sorry

noncomputable def formPresheafTensorMap {S : Type u} [TopologicalSpace S]
    {A B C D : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} ℝ} (f : A ⟶ C) (g : B ⟶ D) :
    formPresheafTensor A B ⟶ formPresheafTensor C D where
  app U := ModuleCat.ofHom (TensorProduct.map (f.app U).hom (g.app U).hom)
  naturality _ _ h := formPresheafTensorMap_naturality f g h

/-- The presheaf of algebraic tensors; sheafification allows the finite sum of
simple tensors to vary with the open neighborhood. -/
noncomputable def localFormPresheaf
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ) :
    (Opens X)ᵒᵖ ⥤ ModuleCat.{u} ℝ :=
  formPresheafTensor (scalarSmoothFormPresheaf (E := E) (X := X) k) (flatSectionsPresheaf L)

/-- The sheaf of smooth forms with flat coefficients, with no finite rank assumption. -/
noncomputable def localFormSheaf
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ) :
    (TopCat.of X).Sheaf (ModuleCat.{u} ℝ) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℝ)).obj
    (localFormPresheaf (E := E) L k)

theorem scalarFormDifferential_naturality (k : ℕ) {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (scalarSmoothFormPresheaf (E := E) k).map i ≫
      ModuleCat.ofHom (mextDerivₗ (M := (↑(unop V) : Type u)) (F := ℝ) 𝓘(ℝ,E) k) =
    ModuleCat.ofHom (mextDerivₗ (M := (↑(unop U) : Type u)) (F := ℝ) 𝓘(ℝ,E) k) ≫
      (scalarSmoothFormPresheaf (E := E) (k + 1)).map i := by sorry

noncomputable def scalarFormDifferential (k : ℕ) :
    scalarSmoothFormPresheaf (E := E) (X := X) k ⟶ scalarSmoothFormPresheaf (E := E) (k+1) where
  app U := ModuleCat.ofHom (mextDerivₗ (M := (↑(unop U) : Type u)) (F := ℝ) 𝓘(ℝ,E) k)
  naturality _ _ i := scalarFormDifferential_naturality k i

/-- The flat differential is the exterior derivative tensored with the identity. -/
noncomputable def localFormDifferential
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ) :
    localFormSheaf (E := E) L k ⟶ localFormSheaf (E := E) L (k+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℝ)).map
    (formPresheafTensorMap (scalarFormDifferential (E := E) (X := X) k)
      (𝟙 (flatSectionsPresheaf L)))

theorem localFormDifferential_sq
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ) :
    localFormDifferential (E := E) L k ≫ localFormDifferential (E := E) L (k+1) = 0 := by sorry

noncomputable def localDeRhamSheafComplex
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) :
    CochainComplex ((TopCat.of X).Sheaf (ModuleCat.{u} ℝ)) ℕ :=
  CochainComplex.of (localFormSheaf (E := E) L) (localFormDifferential (E := E) L)
    (localFormDifferential_sq (E := E) L)

noncomputable def localDeRhamSectionsFunctor (X : Type u) [TopologicalSpace X] :
    (TopCat.of X).Sheaf (ModuleCat.{u} ℝ) ⥤ ModuleCat.{u} ℝ :=
  TopCat.Sheaf.forget _ (TopCat.of X) ⋙ (evaluation _ _).obj (op (⊤ : Opens X))

instance localDeRhamSectionsFunctor_preservesZero (X : Type u) [TopologicalSpace X] :
    (localDeRhamSectionsFunctor X).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The cochain complex of global sections of the flat de Rham sheaves. -/
noncomputable def localDeRhamComplex
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) : CochainComplex (ModuleCat.{u} ℝ) ℕ :=
  ((localDeRhamSectionsFunctor X).mapHomologicalComplex _).obj (localDeRhamSheafComplex (E := E) L)

theorem localFormAugmentationPresheaf_naturality
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (s : (flatSectionsPresheaf L).obj U) :
    (localFormPresheaf (E := E) L 0).map i
        (TensorProduct.tmul ℝ (SmoothForm.ofFunction (ContMDiffMap.const 1)) s) =
      TensorProduct.tmul ℝ (SmoothForm.ofFunction (ContMDiffMap.const 1))
        ((flatSectionsPresheaf L).map i s) := by sorry

noncomputable def localFormAugmentationPresheaf
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) :
    flatSectionsPresheaf L ⟶ localFormPresheaf (E := E) L 0 where
  app U := ModuleCat.ofHom (TensorProduct.mk ℝ
    (SmoothForm 𝓘(ℝ,E) (↑(unop U) : Type u) ℝ 0) ((flatSectionsPresheaf L).obj U)
    (SmoothForm.ofFunction (ContMDiffMap.const 1)))
  naturality _ _ i := by
    apply ConcreteCategory.hom_ext
    intro s
    exact (localFormAugmentationPresheaf_naturality (E := E) L i s).symm

/-- The augmentation sends a parallel section to the same section viewed as a zero-form. -/
noncomputable def localFormAugmentation
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) :
    flatCoefficientSheaf L ⟶ localFormSheaf (E := E) L 0 :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℝ)).map
    (localFormAugmentationPresheaf (E := E) L)

theorem localFormAugmentation_sq (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) :
    localFormAugmentation (E := E) L ≫ localFormDifferential (E := E) L 0 = 0 := by sorry

/-- The constant real coefficient system, with identity path transport. -/
noncomputable def constantRealDeRhamCoefficients (S : Type u) [TopologicalSpace S] :
    LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of S) :=
  (Functor.const _).obj (ModuleCat.of ℝ (ULift.{u} ℝ))

/-- Standard scalar de Rham input (Poincaré lemma and fineness). With identity
transport on `ℝ`, the parallel-section sheaf is the constant real sheaf and the
form sheaves canonically identify with the ordinary smooth form sheaves. -/
theorem scalarDeRham_fine_resolution [FiniteDimensional ℝ E] [T2Space X] [ParacompactSpace X] :
    let R := constantRealDeRhamCoefficients X
    Mono (localFormAugmentation (E := E) R) ∧
    (ShortComplex.mk (localFormAugmentation (E := E) R) (localFormDifferential (E := E) R 0)
      (localFormAugmentation_sq (E := E) R)).Exact ∧
    (∀ k : ℕ, (localDeRhamSheafComplex (E := E) R).ExactAt (k+1)) ∧
    (∀ k : ℕ, TopCat.Sheaf.IsFine (X := TopCat.of X)
      ((sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u})).obj
        (localFormSheaf (E := E) R k))) := by sorry

/-- Derived from the scalar de Rham input: on trivializing charts the scalar
resolution is tensored stalkwise over `ℝ` with the coefficient fibre. Tensoring
is exact even for infinite-dimensional fibres, and smooth partitions of unity
act on the form factor to give fineness. This twisted resolution is not an
additional standard input. -/
theorem localDeRham_fine_resolution [FiniteDimensional ℝ E] [T2Space X] [ParacompactSpace X]
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) :
    Mono (localFormAugmentation (E := E) L) ∧
    (ShortComplex.mk (localFormAugmentation (E := E) L) (localFormDifferential (E := E) L 0)
      (localFormAugmentation_sq (E := E) L)).Exact ∧
    (∀ k : ℕ, (localDeRhamSheafComplex (E := E) L).ExactAt (k+1)) ∧
    (∀ k : ℕ, TopCat.Sheaf.IsFine (X := TopCat.of X)
      ((sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u})).obj
        (localFormSheaf (E := E) L k))) := by sorry

variable {F Y : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]

lemma localFormPullbackOn_smooth (f : C(X, Y)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (V : Opens Y) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
      (fun x : (↑((Opens.map (TopCat.ofHom f)).obj V) : Type u) => (⟨f x, x.2⟩ : V)) := by sorry

/-- On algebraic tensors over an open set, pull back both factors. -/
noncomputable def localFormPullbackOn (f : C(X, Y)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ) (V : Opens Y) :
    (localFormPresheaf (E := F) L k).obj (op V) ⟶
    (localFormPresheaf (E := E) ((LocalCoefficientSystem.pullback f).obj L) k).obj
      (op ((Opens.map (TopCat.ofHom f)).obj V)) :=
  ModuleCat.ofHom (TensorProduct.map
    (SmoothForm.mpullback _ (localFormPullbackOn_smooth f hf V))
    (flatSectionsPullback f L _ V fun x => x.2))

theorem localFormPullbackPresheaf_naturality (f : C(X, Y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ)
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    (localFormPresheaf (E := F) L k).map i ≫ localFormPullbackOn f hf L k (unop V) =
      localFormPullbackOn f hf L k (unop U) ≫
        ((TopCat.Presheaf.pushforward _ (TopCat.ofHom f)).obj
          (localFormPresheaf (E := E) ((LocalCoefficientSystem.pullback f).obj L) k)).map i := by sorry

noncomputable def localFormPullbackPresheaf (f : C(X, Y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ) :
    localFormPresheaf (E := F) L k ⟶ (TopCat.Presheaf.pushforward _ (TopCat.ofHom f)).obj
      (localFormPresheaf (E := E) ((LocalCoefficientSystem.pullback f).obj L) k) where
  app U := localFormPullbackOn f hf L k (unop U)
  naturality _ _ i := localFormPullbackPresheaf_naturality f hf L k i

/-- Pullback of locally finite sums of simple tensors, by extension from the tensor presheaf. -/
noncomputable def localFormPullbackSheaf (f : C(X, Y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ) :
    localFormSheaf (E := F) L k ⟶ (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).obj
      (localFormSheaf (E := E) ((LocalCoefficientSystem.pullback f).obj L) k) := by
    let A := localFormPresheaf (E := F) L k
    let B := localFormPresheaf (E := E) ((LocalCoefficientSystem.pullback f).obj L) k
    let aX := sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} ℝ)
    let aY := sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{u} ℝ)
    let P := TopCat.Presheaf.pushforward (ModuleCat.{u} ℝ) (TopCat.ofHom f)
    let D := (TopCat.Sheaf.pushforward (ModuleCat.{u} ℝ) (TopCat.ofHom f)).obj
      (localFormSheaf (E := E) ((LocalCoefficientSystem.pullback f).obj L) k)
    let i : A ⟶ P.obj B := localFormPullbackPresheaf f hf L k
    let j : P.obj B ⟶ D.obj := P.map (aX.unit.app B)
    exact (aY.homEquiv A D).symm (i ≫ j)

noncomputable def localFormPullbackGlobal (f : C(X, Y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ) :
    (localDeRhamComplex (E := F) L).X k ⟶
    (localDeRhamComplex (E := E) ((LocalCoefficientSystem.pullback f).obj L)).X k :=
  (localFormPullbackSheaf f hf L k).hom.app (op (⊤ : Opens Y))

theorem localFormPullbackGlobal_comm (f : C(X, Y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel i j) :
    let A := localDeRhamComplex (E := F) L
    let B := localDeRhamComplex (E := E) ((LocalCoefficientSystem.pullback f).obj L)
    let P : ∀ k, A.X k ⟶ B.X k := localFormPullbackGlobal f hf L
    P i ≫ B.d i j = A.d i j ≫ P j := by sorry

noncomputable def localDeRhamPullback (f : C(X, Y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) :
    localDeRhamComplex (E := F) L ⟶
      localDeRhamComplex (E := E) ((LocalCoefficientSystem.pullback f).obj L) where
  f := localFormPullbackGlobal f hf L
  comm' := localFormPullbackGlobal_comm f hf L

/-- Flat de Rham cohomology agrees naturally with singular cohomology with
 direct local coefficients, including systems with infinite-dimensional fibres. -/
theorem localDeRham_comparison :
    ∃ e : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
        [T2Space X] [ParacompactSpace X]
        (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ),
        (localDeRhamComplex (E := E) L).homology k ≅ L.cohomology k,
      ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
        [ChartedSpace E X] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
        [T2Space X] [T2Space Y] [ParacompactSpace X] [ParacompactSpace Y]
        (f : C(X,Y)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
        (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ),
        let M := (LocalCoefficientSystem.pullback f).obj L
        let A := localDeRhamComplex (E := F) L
        let B := localDeRhamComplex (E := E) M
        let P : A ⟶ B := localDeRhamPullback f hf L
        let eA : A.homology k ≅ L.cohomology k := e F Y L k
        let eB : B.homology k ≅ M.cohomology k := e E X M k
        let H : L.cohomology k ⟶ M.cohomology k :=
          LocalCoefficientSystem.cohomologyPullback (TopCat.ofHom f) L k
        HomologicalComplex.homologyMap P k ≫ eB.hom = eA.hom ≫ H := by sorry

theorem flatSectionsPullback_naturality {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] (f : C(S,T))
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of T))
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) :
    let P := TopCat.Presheaf.pushforward (ModuleCat.{u} ℝ) (TopCat.ofHom f)
    let M := (LocalCoefficientSystem.pullback f).obj L
    let p : ∀ W : (Opens T)ᵒᵖ, (flatSectionsPresheaf L).obj W ⟶
        (P.obj (flatSectionsPresheaf M)).obj W := fun W =>
      ModuleCat.ofHom (flatSectionsPullback f L _ (unop W) fun x => x.2)
    (flatSectionsPresheaf L).map i ≫ p V = p U ≫ (P.obj (flatSectionsPresheaf M)).map i := by sorry

noncomputable def flatSectionsPullbackPresheaf {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] (f : C(S,T))
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of T)) :
    flatSectionsPresheaf L ⟶ (TopCat.Presheaf.pushforward _ (TopCat.ofHom f)).obj
      (flatSectionsPresheaf ((LocalCoefficientSystem.pullback f).obj L)) where
  app W := ModuleCat.ofHom (flatSectionsPullback f L _ (unop W) fun x => x.2)
  naturality _ _ i := flatSectionsPullback_naturality f L i

noncomputable def flatCoefficientSheafPushforwardMap {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] (f : C(S,T))
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of T)) :
    flatCoefficientSheaf L ⟶ (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).obj
      (flatCoefficientSheaf ((LocalCoefficientSystem.pullback f).obj L)) := by
  let A := flatSectionsPresheaf L
  let B := flatSectionsPresheaf ((LocalCoefficientSystem.pullback f).obj L)
  let aS := sheafificationAdjunction (Opens.grothendieckTopology S) (ModuleCat.{u} ℝ)
  let aT := sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat.{u} ℝ)
  let P := TopCat.Presheaf.pushforward (ModuleCat.{u} ℝ) (TopCat.ofHom f)
  let D := (TopCat.Sheaf.pushforward (ModuleCat.{u} ℝ) (TopCat.ofHom f)).obj
    (flatCoefficientSheaf ((LocalCoefficientSystem.pullback f).obj L))
  let j : P.obj B ⟶ D.obj := P.map (aS.unit.app B)
  exact (aT.homEquiv A D).symm (flatSectionsPullbackPresheaf f L ≫ j)

/-- The locally constant coefficient sheaf, viewed as a sheaf of abelian groups
for the sheaf cohomology functor. -/
noncomputable def flatCoefficientAbelianSheaf {S : Type u} [TopologicalSpace S]
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of S)) :
    (TopCat.of S).Sheaf AddCommGrpCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology S) (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u})).obj
    (flatCoefficientSheaf L)

/-- The inverse-image comparison induced by pulling back parallel sections. -/
noncomputable def flatCoefficientAbelianSheafPullbackMap {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] (f : C(S,T))
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of T)) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} (TopCat.ofHom f)).obj
      (flatCoefficientAbelianSheaf L) ⟶
    flatCoefficientAbelianSheaf ((LocalCoefficientSystem.pullback f).obj L) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (TopCat.ofHom f)
  exact (adj.homEquiv (flatCoefficientAbelianSheaf L)
    (flatCoefficientAbelianSheaf ((LocalCoefficientSystem.pullback f).obj L))).symm
    ((sheafCompose (Opens.grothendieckTopology T)
      (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u})).map (flatCoefficientSheafPushforwardMap f L))

/-- Pullback on sheaf cohomology, followed by the comparison to the sheaf of the
pulled-back local system. -/
noncomputable def flatCoefficientSheafCohomologyPullback {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] (f : C(S,T))
    (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of T)) (k : ℕ) :
    (flatCoefficientAbelianSheaf L).H.{u} k →+
      (flatCoefficientAbelianSheaf ((LocalCoefficientSystem.pullback f).obj L)).H.{u} k :=
  (CategoryTheory.Sheaf.H.map (flatCoefficientAbelianSheafPullbackMap f L) k).comp
    ((TopCat.ofHom f).cohomologyPullback (flatCoefficientAbelianSheaf L) k)

/-- Global flat de Rham cohomology computes sheaf cohomology, which in turn agrees
with direct singular cohomology. Both comparisons intertwine the respective pullbacks.
The sheaf comparison is stated on underlying additive groups, as `Sheaf.H` is
implemented for abelian sheaves. -/
theorem localDeRham_sheaf_comparison :
    ∃ a : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
        [T2Space X] [ParacompactSpace X]
        (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ),
        (localDeRhamComplex (E := E) L).homology k ≃+ (flatCoefficientAbelianSheaf L).H.{u} k,
      ∃ b : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
        [T2Space X] [ParacompactSpace X]
        (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of X)) (k : ℕ),
        (flatCoefficientAbelianSheaf L).H.{u} k ≃+ L.cohomology k,
      ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
        [ChartedSpace E X] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
        [T2Space X] [T2Space Y] [ParacompactSpace X] [ParacompactSpace Y]
        (f : C(X,Y)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
        (L : LocalCoefficientSystem.{0,u,u} ℝ (TopCat.of Y)) (k : ℕ),
        let M := (LocalCoefficientSystem.pullback f).obj L
        let P := HomologicalComplex.homologyMap (localDeRhamPullback f hf L) k
        let Q := flatCoefficientSheafCohomologyPullback f L k
        let H := LocalCoefficientSystem.cohomologyPullback (TopCat.ofHom f) L k
        (∀ x, a E X M k (P x) = Q (a F Y L k x)) ∧
        (∀ y, b E X M k (Q y) = H (b F Y L k y)) := by sorry