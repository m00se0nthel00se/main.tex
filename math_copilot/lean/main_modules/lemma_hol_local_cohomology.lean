-- lemma_hol_local_cohomology: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_hol_local_cohomology_cbe64373) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti

section HolLocalCohomologyHelpers

open CategoryTheory

open scoped TensorProduct

universe u

/-- In any module, `(-1) ^ m • x` is the integer multiple `(-1) ^ m • x`. -/
theorem hlc_neg_one_pow_smul_eq_zsmul {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
    [Module k M] (m : ℕ) (x : M) : (-1 : k) ^ m • x = ((-1 : ℤ) ^ m) • x := by
  rw [← Int.cast_smul_eq_zsmul k]
  push_cast
  rfl

/-- Group cohomology only depends on the underlying additive group of the coefficients
together with the group action: an additive equivalence of representations over possibly
different coefficient rings, compatible with the actions, induces an additive equivalence
of group cohomology. -/
theorem hlc_groupCohomology_addEquiv {k₁ k₂ G : Type u} [CommRing k₁] [CommRing k₂] [Group G]
    (A₁ : Rep.{u} k₁ G) (A₂ : Rep.{u} k₂ G) (e : A₁ ≃+ A₂)
    (he : ∀ (g : G) (x : A₁), e (A₁.ρ g x) = A₂.ρ g (e x)) (n : ℕ) :
    Nonempty (groupCohomology A₁ n ≃+ groupCohomology A₂ n) := by
  let F₁ := forget₂ (ModuleCat.{u} k₁) AddCommGrpCat.{u}
  let F₂ := forget₂ (ModuleCat.{u} k₂) AddCommGrpCat.{u}
  let K₁ := (F₁.mapHomologicalComplex _).obj (groupCohomology.inhomogeneousCochains A₁)
  let K₂ := (F₂.mapHomologicalComplex _).obj (groupCohomology.inhomogeneousCochains A₂)
  let c : ∀ i, K₁.X i ≅ K₂.X i := fun i =>
    (AddEquiv.piCongrRight (fun _ : (Fin i → G) => e)).toAddCommGrpIso
  have hc : ∀ i j, (ComplexShape.up ℕ).Rel i j →
      (c i).hom ≫ K₂.d i j = K₁.d i j ≫ (c j).hom := by
    rintro i j (rfl : i + 1 = j)
    have h1 : K₁.d i (i + 1) = F₁.map (inhomogeneousCochains.d A₁ i) := by
      show F₁.map ((groupCohomology.inhomogeneousCochains A₁).d i (i + 1)) = _
      rw [groupCohomology.inhomogeneousCochains.d_def]
    have h2 : K₂.d i (i + 1) = F₂.map (inhomogeneousCochains.d A₂ i) := by
      show F₂.map ((groupCohomology.inhomogeneousCochains A₂).d i (i + 1)) = _
      rw [groupCohomology.inhomogeneousCochains.d_def]
    rw [h1, h2]
    ext f
    funext g
    change (inhomogeneousCochains.d A₂ i).hom (fun x => e (f x)) g =
      e ((inhomogeneousCochains.d A₁ i).hom f g)
    simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, he,
      hlc_neg_one_pow_smul_eq_zsmul, map_zsmul]
  let φ : K₁ ≅ K₂ := HomologicalComplex.Hom.isoOfComponents c hc
  let i₁ : K₁.homology n ≅ F₁.obj (groupCohomology A₁ n) :=
    ((groupCohomology.inhomogeneousCochains A₁).sc n).mapHomologyIso F₁
  let i₂ : K₂.homology n ≅ F₂.obj (groupCohomology A₂ n) :=
    ((groupCohomology.inhomogeneousCochains A₂).sc n).mapHomologyIso F₂
  exact ⟨(i₁.symm ≪≫ HomologicalComplex.homologyMapIso φ n ≪≫ i₂).addCommGroupIsoToAddEquiv⟩

/-- The cohomology of the left regular representation does not see a change of coefficients
along an additive isomorphism of the coefficient rings. -/
theorem hlc_regular_addEquiv {k₁ k₂ G : Type u} [CommRing k₁] [CommRing k₂] [Group G]
    (e : k₁ ≃+ k₂) (n : ℕ) :
    Nonempty (groupCohomology (Rep.of (Representation.ofMulAction k₁ G G)) n ≃+
      groupCohomology (Rep.of (Representation.ofMulAction k₂ G G)) n) := by
  refine hlc_groupCohomology_addEquiv _ _ (MonoidAlgebra.mapAddEquiv G e) (fun g x => ?_) n
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r => simp [Representation.ofMulAction_single]

/-- An additive equivalence of `ℤ`-modules is `ℤ`-linear, for any `ℤ`-module structures. -/
def hlc_addEquivToIntLinearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [iM : Module ℤ M] [iN : Module ℤ N] (e : M ≃+ N) : M ≃ₗ[ℤ] N := by
  obtain rfl : iM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain rfl : iN = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  exact e.toIntLinearEquiv

/-- A finite resolution by finitely generated projectives of the trivial module `ℤ` gives one
of the trivial module `ULift ℤ`, with the same complex. -/
theorem hlc_typeFP_ulift (G : Type) [Group G]
    (P : ProjectiveResolution (Rep.trivial ℤ G ℤ))
    (hfin : ∀ n, Module.Finite (MonoidAlgebra ℤ G)
      ((Rep.equivalenceModuleMonoidAlgebra (k := ℤ) (G := G)).functor.obj (P.complex.X n)))
    (N : ℕ) (hN : ∀ n > N, Limits.IsZero (P.complex.X n)) :
    ∃ (P : ProjectiveResolution (Rep.trivial ℤ G (ULift.{0} ℤ))) (N : ℕ),
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X n).ρ.asModule) ∧
      ∀ n, N < n → Limits.IsZero (P.complex.X n) := by
  let i : Rep.trivial ℤ G ℤ ≅ Rep.trivial ℤ G (ULift.{0} ℤ) :=
    Rep.mkIso (Representation.Equiv.mk ULift.moduleEquiv.symm (fun _ => rfl))
  exact ⟨{ complex := P.complex, π := P.π ≫ (ChainComplex.single₀ _).map i.hom }, N,
    fun n => hfin n, fun n hn => hN n hn⟩

/-- `H^{4g-5}(Γ'; ℝ[Γ']) ≠ 0`: the integral dualizing module tensored with `ℝ` is nonzero,
and for the type FP group `Γ'` it computes the real regular cohomology. -/
theorem hlc_realRegular_groupCohomology_nontrivial {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (MappingClassGroup g)) [Subgroup.FiniteIndex H] [IsMulTorsionFree H] :
    Nontrivial (groupCohomology (realRegularRep H) (4 * g - 5)) := by
  obtain ⟨P, hfin, N, hN⟩ := mcg_finiteIndex_typeFP hg H
  obtain ⟨E⟩ := groupCohomology_real_regular_baseChange H (hlc_typeFP_ulift H P hfin N hN)
    (4 * g - 5)
  obtain ⟨e₂⟩ := hlc_regular_addEquiv (G := H) (AddEquiv.ulift.{0, 0} (α := ℤ)).symm (4 * g - 5)
  have h1 : Nontrivial (mappingClassDualizingModule H ⊗[ℤ] ℝ) :=
    mappingClassDualizingModule_real_nonzero hg H
  let e₂' : mappingClassDualizingModule H ≃ₗ[ℤ]
      groupCohomology (Rep.of (Representation.ofMulAction (ULift.{0} ℤ) H H)) (4 * g - 5) :=
    hlc_addEquivToIntLinearEquiv e₂
  haveI h2 : Nontrivial (groupCohomology (Rep.of (Representation.ofMulAction (ULift.{0} ℤ) H H))
      (4 * g - 5) ⊗[ℤ] ℝ) :=
    @Equiv.nontrivial _ _ (TensorProduct.congr e₂' (LinearEquiv.refl ℤ ℝ)).symm.toEquiv h1
  haveI h3 : Nontrivial (groupCohomology (Rep.of (Representation.ofMulAction (ULift.{0} ℝ) H H))
      (4 * g - 5)) := E.toEquiv.nontrivial
  obtain ⟨e₁⟩ := hlc_regular_addEquiv (G := H) (AddEquiv.ulift.{0, 0} (α := ℝ)) (4 * g - 5)
  exact e₁.symm.toEquiv.nontrivial

end HolLocalCohomologyHelpers

/-- The top-degree cohomology of `𝒯/H` with its real left regular local system is nonzero. -/
theorem teichmullerRegularLocalCohomology_nonzero {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [Subgroup.FiniteIndex H] [IsMulTorsionFree H] :
    Nontrivial ↥(LocalCoefficientSystem.cohomology (teichmullerRegularLocalSystem H)
      (4 * g - 5)) := by
  have hg : 2 ≤ g := Fact.out
  haveI := hlc_realRegular_groupCohomology_nontrivial hg H
  haveI : ContractibleSpace (TeichmullerSpace g) :=
    (teichmuller_contractible g hg).some.contractibleSpace
  exact ((teichmullerSubgroupCovering H).cohomologyIsoGroupCohomology ℝ (realRegularRep H)
    (4 * g - 5)).toLinearEquiv.toEquiv.nontrivial