-- def_siegel_level3: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_siegel_level3_737d4a00) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Matrix TauCeti Topology
open PaperLib.Algebra.KTheory.MinkowskiTorsion
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.PrincipallyPolarizedModuli
open scoped Manifold ContDiff Matrix.Norms.Elementwise

/-- The principal level-three subgroup of the integral symplectic group. -/
abbrev siegelLevelThreeSubgroup (g : ℕ) : Subgroup (GLSymplectic (Fin g) ℤ) :=
  principalSiegelCongruenceSubgroup (Fin g) 3

/-- Reindex the integral matrices of the level-three subgroup for Minkowski's theorem. -/
def siegelLevelThreeReindex (g : ℕ) :
    siegelLevelThreeSubgroup g →* Matrix.GeneralLinearGroup (Fin (g + g)) ℤ :=
  (Units.mapEquiv (Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv).toMulEquiv).toMonoidHom.comp
    ((GLSymplectic (Fin g) ℤ).subtype.comp (siegelLevelThreeSubgroup g).subtype)

theorem siegelLevelThreeReindex_mem (g : ℕ) (γ : siegelLevelThreeSubgroup g) :
    siegelLevelThreeReindex g γ ∈ congruenceKernelGL (g + g) (Ideal.span {(3 : ℤ)}) := sorry

/-- Torsion-freeness inherited from Minkowski's integral GL congruence kernel via
`isMulTorsionFree_congruenceKernelGL_int`. -/
@[instance] theorem siegelLevelThreeTorsionFree (g : ℕ) : IsMulTorsionFree (siegelLevelThreeSubgroup g) := sorry

/-- Extension of scalars from the level-three subgroup to the real symplectic group. -/
noncomputable def siegelLevelThreeReal (g : ℕ) :
    siegelLevelThreeSubgroup g →* GLSymplectic (Fin g) ℝ :=
  (GLSymplectic.map (Fin g) (Int.castRingHom ℝ)).comp (siegelLevelThreeSubgroup g).subtype

/-- Restrict the library's integral fractional linear action to level three. -/
noncomputable instance siegelLevelThreeAction (g : ℕ) :
    MulAction (siegelLevelThreeSubgroup g) (SiegelUpperHalfSpace (Fin g)) :=
  @MulAction.compHom _ _ _ _ SiegelUpperHalfSpace.instMulActionInt _ (siegelLevelThreeSubgroup g).subtype

/-- The inclusion into the integral symplectic stabilizer of the same period matrix. -/
def siegelLevelThreeStabilizerInclusion (g : ℕ) (Z : SiegelUpperHalfSpace (Fin g)) :
    MulAction.stabilizer (siegelLevelThreeSubgroup g) Z →
      MulAction.stabilizer (GLSymplectic (Fin g) ℤ) Z :=
  fun γ => ⟨γ.val.val, γ.property⟩

theorem siegelLevelThreeStabilizerInclusion_injective (g : ℕ)
    (Z : SiegelUpperHalfSpace (Fin g)) :
    Function.Injective (siegelLevelThreeStabilizerInclusion g Z) := by
  intro a b h
  have hh := congrArg (fun x : MulAction.stabilizer (GLSymplectic (Fin g) ℤ) Z => x.val) h
  exact Subtype.ext (Subtype.ext hh)

/-- Finiteness follows by inclusion from `TauCeti.Hodge.StandardWeightOne.finite_stabilizer_spInt`. -/
theorem siegelLevelThreeFiniteStabilizer (g : ℕ) (Z : SiegelUpperHalfSpace (Fin g)) :
    Finite (MulAction.stabilizer (siegelLevelThreeSubgroup g) Z) :=
  sorry

/-- The space of symmetric complex period matrices, modelling the Siegel upper half space. -/
def siegelSymmetricSubmodule (g : ℕ) : Submodule ℂ (Matrix (Fin g) (Fin g) ℂ) where
  carrier := {Z | Z.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hA hB := Matrix.IsSymm.add hA hB
  smul_mem' := fun c {_} hA => Matrix.IsSymm.smul hA c

def SiegelModel (g : ℕ) : Type := siegelSymmetricSubmodule g

noncomputable instance siegelModelNormedAddCommGroup (g : ℕ) : NormedAddCommGroup (SiegelModel g) :=
  inferInstanceAs (NormedAddCommGroup ↥(siegelSymmetricSubmodule g))

instance siegelModelNormedSpace (g : ℕ) : NormedSpace ℂ (SiegelModel g) :=
  inferInstanceAs (NormedSpace ℂ ↥(siegelSymmetricSubmodule g))

instance siegelModelFiniteDimensional (g : ℕ) : FiniteDimensional ℂ (SiegelModel g) :=
  inferInstanceAs (FiniteDimensional ℂ ↥(siegelSymmetricSubmodule g))

/-- Positive imaginary part in the vector space of symmetric period matrices. -/
def siegelPeriodSet (g : ℕ) : Set (SiegelModel g) :=
  {Z | (Z.val.map Complex.im).PosDef}

theorem siegelPeriodSet_isOpen (g : ℕ) : IsOpen (siegelPeriodSet g) := sorry

def siegelPeriodOpen (g : ℕ) : TopologicalSpace.Opens (SiegelModel g) :=
  ⟨siegelPeriodSet g, siegelPeriodSet_isOpen g⟩

/-- Interpret the library's period matrices as points of the open complex matrix domain. -/
def siegelPeriodEquiv (g : ℕ) : SiegelUpperHalfSpace (Fin g) ≃ siegelPeriodOpen g where
  toFun Z := ⟨⟨Z.val, Z.isSymm⟩, Z.posDef_im⟩
  invFun Z := ⟨Z.val.val, Z.val.property, Z.property⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

instance siegelUpperHalfSpaceTopology (g : ℕ) : TopologicalSpace (SiegelUpperHalfSpace (Fin g)) :=
  TopologicalSpace.induced (siegelPeriodEquiv g) inferInstance

noncomputable def siegelPeriodHomeomorph (g : ℕ) :
    SiegelUpperHalfSpace (Fin g) ≃ₜ siegelPeriodOpen g :=
  (siegelPeriodEquiv g).toHomeomorphOfIsInducing (IsInducing.induced _)

noncomputable instance siegelUpperHalfSpaceCharts (g : ℕ) :
    ChartedSpace (SiegelModel g) (SiegelUpperHalfSpace (Fin g)) :=
  (siegelPeriodHomeomorph g).pullbackChartedSpace

instance siegelUpperHalfSpaceManifold (g : ℕ) :
    IsManifold (modelWithCornersSelf ℂ (SiegelModel g)) ⊤ (SiegelUpperHalfSpace (Fin g)) :=
  (siegelPeriodHomeomorph g).pullback_isManifold _ _

instance siegelUpperHalfSpaceHausdorff (g : ℕ) : T2Space (SiegelUpperHalfSpace (Fin g)) :=
  (siegelPeriodHomeomorph g).symm.t2Space

instance siegelUpperHalfSpaceLocallyCompact (g : ℕ) :
    LocallyCompactSpace (SiegelUpperHalfSpace (Fin g)) := by
  letI := FiniteDimensional.proper ℂ (SiegelModel g)
  letI : LocallyCompactSpace (siegelPeriodOpen g) :=
    (TopologicalSpace.Opens.isOpenEmbedding' (siegelPeriodOpen g)).locallyCompactSpace
  exact (siegelPeriodHomeomorph g).isOpenEmbedding.locallyCompactSpace

@[instance] theorem siegelUpperHalfSpaceConnected (g : ℕ) :
    ConnectedSpace (SiegelUpperHalfSpace (Fin g)) := sorry

@[instance] theorem siegelLevelThreeHolomorphicAction (g : ℕ) :
    ContMDiffConstSMul (modelWithCornersSelf ℂ (SiegelModel g)) ⊤ (siegelLevelThreeSubgroup g)
      (SiegelUpperHalfSpace (Fin g)) := sorry

instance siegelLevelThreeContinuousAction (g : ℕ) :
    ContinuousConstSMul (siegelLevelThreeSubgroup g) (SiegelUpperHalfSpace (Fin g)) :=
  ⟨fun γ => (ContMDiffConstSMul.contMDiff_const_smul
    (I := modelWithCornersSelf ℂ (SiegelModel g)) (n := ⊤) γ).continuous⟩

@[instance] theorem siegelLevelThreeProperlyDiscontinuous (g : ℕ) :
    ProperlyDiscontinuousSMul (siegelLevelThreeSubgroup g) (SiegelUpperHalfSpace (Fin g)) := sorry

/-- Each stabilizer is finite by inclusion into the integral stabilizer, and is trivial
because the level-three subgroup is torsion-free. -/
@[instance] theorem siegelLevelThreeFree (g : ℕ) :
    IsCancelSMul (siegelLevelThreeSubgroup g) (SiegelUpperHalfSpace (Fin g)) := sorry

/-- The analytic Siegel modular variety with full level-three structure. -/
abbrev SiegelLevelThree (g : ℕ) : Type :=
  MulAction.orbitRel.Quotient (siegelLevelThreeSubgroup g) (SiegelUpperHalfSpace (Fin g))

/-- Send a period matrix to its level-three orbit. -/
def siegelLevelThreeProjection (g : ℕ) : SiegelUpperHalfSpace (Fin g) → SiegelLevelThree g :=
  Quotient.mk (MulAction.orbitRel (siegelLevelThreeSubgroup g) (SiegelUpperHalfSpace (Fin g)))

instance siegelLevelThreeConnected (g : ℕ) : ConnectedSpace (SiegelLevelThree g) :=
  (Quotient.mk'_surjective (s := MulAction.orbitRel (siegelLevelThreeSubgroup g)
    (SiegelUpperHalfSpace (Fin g)))).connectedSpace continuous_quotient_mk'

/-- The smooth quasiprojective structure on the level-three Siegel quotient.
Classically this is the complex fine moduli variety of principally polarized abelian varieties
with symplectic level-three structure, relative to a fixed primitive cube root of unity.
The analytic identification is part of the output: its complex-point equivalence and local
coordinates are on the actual orbit quotient with its quotient manifold charts. -/
noncomputable def siegelLevelThreeQuasiProjective (g : ℕ) :
    SmoothQuasiProjectiveStructure (SiegelModel g) (SiegelLevelThree g) := sorry