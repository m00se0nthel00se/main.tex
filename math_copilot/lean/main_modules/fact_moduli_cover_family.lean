-- fact_moduli_cover_family: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_moduli_cover_family_189f8b64) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti TauCeti.SurfaceGroup UpperHalfPlane Manifold AlgebraicGeometry CategoryTheory Limits
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace PaperLib.AlgebraicGeometry.Stack
open scoped Manifold MatrixGroups ContDiff

/-- Pointed marked Fuchsian presentations of the universal Teichmüller curve. -/
structure UniversalTeichmullerCurve (g : ℕ) (hg : 2 ≤ g)
    [ChartedSpace (TeichmullerComplexModel g) (TeichmullerSpace g)] where
  total : Type
  [topology : TopologicalSpace total]
  [hausdorff : T2Space total]
  [charts : ChartedSpace (TeichmullerComplexModel g × ℂ) total]
  [manifold : IsManifold 𝓘(ℂ, TeichmullerComplexModel g × ℂ) ⊤ total]
  [action : MulAction (MappingClassGroup g) total]
  [holomorphicAction : ContMDiffConstSMul 𝓘(ℂ, TeichmullerComplexModel g × ℂ) ⊤
    (MappingClassGroup g) total]
  proj : C(total, TeichmullerSpace g)
  submersion : IsSubmersion 𝓘(ℂ, TeichmullerComplexModel g × ℂ)
    𝓘(ℂ, TeichmullerComplexModel g) ⊤ (⇑proj)
  equivariant : ∀ (γ : MappingClassGroup g) (x : total), proj (γ • x) = γ • proj x
  point : MarkedClosedSurface g → ℍ → total
  point_proj : ∀ S z, proj (point S z) = mkTeichmuller S
  point_surjective : Function.Surjective (fun p : MarkedClosedSurface g × ℍ => point p.1 p.2)
  point_eq : ∀ S T z w, point S z = point T w ↔
    ∃ σ : PSL(2, ℝ), (∀ a : Orientable g 0,
      (T.marking a : PSL(2, ℝ)) = σ * (S.marking a : PSL(2, ℝ)) * σ⁻¹) ∧
      ∃ δ : T.group, w = δ.val • (σ • z)
  point_immersion : ∀ S, IsImmersion 𝓘(ℂ, ℂ) 𝓘(ℂ, TeichmullerComplexModel g × ℂ) ⊤ (point S)
  point_smul : ∀ (ψ : orientableAutSubgroup g) S z,
    (QuotientGroup.mk' (innerAutSubgroup g) ψ) • point S z = point (actOrientableAutMarked ψ S) z
  trivialization : total ≃ₜ TeichmullerSpace g × TeichmullerReferenceSurface g hg
  trivialization_base : ∀ x, (trivialization x).1 = proj x
  trivialization_marked : ∀ S, ∃ F : ℍ ≃ₜ ℍ, IsOrientationPreservingHomeomorph F ∧
    (∀ (δ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) z,
      F (δ.val • z) = (S.marking (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv hg δ)).val • F z) ∧
    ∀ z, (trivialization (point S (F z))).2 = teichmullerReferenceProj g hg z

attribute [instance] UniversalTeichmullerCurve.topology UniversalTeichmullerCurve.hausdorff
  UniversalTeichmullerCurve.charts UniversalTeichmullerCurve.manifold
  UniversalTeichmullerCurve.action UniversalTeichmullerCurve.holomorphicAction

/-- The class of fiber transport is computed from the action of a lift on the deck group. -/
def IsTeichmullerTransportClass {g : ℕ} (hg : 2 ≤ g)
    (t : TeichmullerReferenceSurface g hg → TeichmullerReferenceSurface g hg)
    (γ : MappingClassGroup g) : Prop :=
  let e := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv hg
  ∃ (ψ : orientableAutSubgroup g) (F : ℍ ≃ₜ ℍ),
    QuotientGroup.mk' (innerAutSubgroup g) ψ = γ ∧ IsOrientationPreservingHomeomorph F ∧
    (∀ (δ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) z,
      F (δ.val • z) = (e.symm (ψ.val (e δ))).val • F z) ∧
    ∀ z, t (teichmullerReferenceProj g hg z) = teichmullerReferenceProj g hg (F z)

/-- Inverse fiber transport in the marked trivialization, using the endpoint convention. -/
def UniversalTeichmullerCurve.endpointTransport {g : ℕ} {hg : 2 ≤ g}
    [ChartedSpace (TeichmullerComplexModel g) (TeichmullerSpace g)]
    (U : UniversalTeichmullerCurve g hg) (x : TeichmullerSpace g) (γ : MappingClassGroup g)
    (z : TeichmullerReferenceSurface g hg) : TeichmullerReferenceSurface g hg :=
  (U.trivialization (γ • U.trivialization.symm (x, z))).2

/-- The descended projection on the orbit quotients. -/
def UniversalTeichmullerCurve.quotientProjection {g : ℕ} {hg : 2 ≤ g}
    [ChartedSpace (TeichmullerComplexModel g) (TeichmullerSpace g)]
    (U : UniversalTeichmullerCurve g hg) (H : Subgroup (MappingClassGroup g)) :
    MulAction.orbitRel.Quotient H U.total → teichmullerSubgroupQuotient H :=
  Quotient.map U.proj (by
    intro a b hab
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨h, (U.equivariant h.val b).symm.trans (congrArg U.proj hh)⟩))

/-- Hubbard–Koch, with no curves pinched. -/
theorem exists_universalTeichmullerCurve (g : ℕ) (hg : 2 ≤ g) :
    letI := teichmullerChartedSpace g hg
    Nonempty (UniversalTeichmullerCurve g hg) := by sorry

/-- A family on the level space, with its marking on the covering space. The marked
presentation is independent of any particular witness of Hubbard–Koch's theorem. -/
def HasModuliLevelPresentation {g : ℕ} (hg : 2 ≤ g) (H : Subgroup (MappingClassGroup g))
    [IsMulTorsionFree H] {A B : ComplexAnalyticSpace} (p : A ⟶ B)
    (base : teichmullerSubgroupQuotient H → B) : Prop :=
  letI : Fact (2 ≤ g) := ⟨hg⟩
  letI := teichmullerChartedSpace g hg
  letI := teichmullerIsManifold g hg
  letI := teichmullerSubgroupChartedSpace H
  letI := teichmullerSubgroupIsManifold H
  let T := TeichmullerSpace g
  let M := teichmullerSubgroupQuotient H
  let E := TeichmullerComplexModel g
  letI : IsManifold 𝓘(ℂ, E) 1 T := IsManifold.of_le le_top
  letI : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le le_top
  let q := ComplexAnalyticSpace.ofManifoldHomEquiv.symm
    ⟨teichmullerSubgroupProjection H, (teichmullerSubgroupProjection_isLocalDiffeomorph H).mdifferentiable (by simp)⟩
  ∃ (b : ComplexAnalyticSpace.ofManifold E M ≅ B) (W : UniversalTeichmullerCurve g hg),
    letI : IsManifold 𝓘(ℂ, E × ℂ) 1 W.total := IsManifold.of_le le_top
    let w := ComplexAnalyticSpace.ofManifoldHomEquiv.symm
      ⟨⇑W.proj, W.submersion.contMDiff.mdifferentiable (by simp)⟩
    ∃ j : ComplexAnalyticSpace.ofManifold (E × ℂ) W.total ⟶ A,
      (∀ x : M, b.hom.toLRSHom.base x = base x) ∧
      IsPullback j w p (q ≫ b.hom) ∧
      ∀ (h : H) (x : W.total), j.toLRSHom.base (h.val • x) = j.toLRSHom.base x

/-- Freedman–Lucas: the analytic universal family with level `H`. -/
theorem exists_moduliCoverFamily (g : ℕ) (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := @teichmullerSubgroupChartedSpace g _
    letI := @teichmullerSubgroupIsManifold g _
    ∀ (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H],
      let B := teichmullerSubgroupQuotient H
      let E := TeichmullerComplexModel g
      letI : IsManifold 𝓘(ℂ, E) 1 B := IsManifold.of_le le_top
      ∃ (A : ComplexAnalyticSpace) (p : A ⟶ ComplexAnalyticSpace.ofManifold E B),
        IsProperMap p.toLRSHom.base ∧ HasModuliLevelPresentation hg H p (fun x => x) := by sorry

/-- The scheme-test description of a finite étale cover of the smooth genus-`g` moduli
stack by a scheme carrying the classifying curve `C`. A point of a base change to a
family `P` is a map to the cover and an isomorphism of the two induced curves (encoded
as a cartesian map of total spaces). The universal square represents this functor. -/
def IsFiniteEtaleGenusModuliCover {g : ℕ} {V : Scheme.{0}}
    [V.Over (Spec (.of ℂ))] (C : StablePointedFamily g 0 V) : Prop :=
  Smooth C.obj.toBase ∧
  ∀ (S : Scheme.{0}) [S.Over (Spec (.of ℂ))]
    (P : StablePointedFamily g 0 S), Smooth P.obj.toBase →
    ∃ (R : Scheme.{0}) (r : R ⟶ S) (v : R ⟶ V)
      (a : pullback r P.obj.toBase ⟶ C.obj.total),
      IsFinite r ∧ Etale r ∧
      v ≫ (V ↘ Spec (.of ℂ)) = r ≫ (S ↘ Spec (.of ℂ)) ∧
      IsPullback a (pullback.fst r P.obj.toBase) C.obj.toBase v ∧
      ∀ (Z : Scheme.{0}) (s : Z ⟶ S) (t : Z ⟶ V)
        (k : pullback s P.obj.toBase ⟶ C.obj.total),
        t ≫ (V ↘ Spec (.of ℂ)) = s ≫ (S ↘ Spec (.of ℂ)) →
        IsPullback k (pullback.fst s P.obj.toBase) C.obj.toBase t →
        ∃! l : Z ⟶ R, ∃ h : l ≫ r = s,
          l ≫ v = t ∧ Limits.pullback.map s P.obj.toBase r P.obj.toBase l (𝟙 _) (𝟙 S)
            (by simpa using h.symm) (by simp) ≫ a = k

/-- Noohi's algebraization, stated on scheme tests of the smooth moduli stack.
No comparison to the chosen quasiprojective algebraization is asserted here. -/
theorem exists_algebraicModuliStackCover (g : ℕ) (hg : 2 ≤ g)
    (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H] :
    ∃ (V : Scheme.{0}) (hV : V.Over (Spec (.of ℂ)))
      (hft : LocallyOfFiniteType (V ↘ Spec (.of ℂ))) (C : StablePointedFamily g 0 V),
      letI := hV
      letI := hft
      letI : C.obj.total.Over (Spec (.of ℂ)) := ⟨C.obj.toBase ≫ (V ↘ Spec (.of ℂ))⟩
      letI : C.obj.toBase.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
      ∃ hC : LocallyOfFiniteType (C.obj.total ↘ Spec (.of ℂ)),
        letI := hC
        IsFiniteEtaleGenusModuliCover C ∧
          ∃ base, HasModuliLevelPresentation hg H (analytifySchemeMap C.obj.toBase) base := by sorry

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

/-- Deligne–Mumford on the universal smooth curve, tested on schemes. The relative
very ampleness of the third tensor power is tested after every affine base change. -/
theorem smoothGenusModuli_universalCurve_properties (g : ℕ) (hg : 2 ≤ g) :
    ∀ (S : Scheme.{0}) (C : StablePointedFamily g 0 S),
      (∀ x : C.obj.total, x ∈ C.obj.toBase.smoothLocus) →
      Smooth C.obj.toBase ∧ IsProper C.obj.toBase ∧
      ∀ (R : Type) [CommRing R] (s : Spec (.of R) ⟶ S),
        let P := pullback C.obj.toBase s
        letI : P.Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
        ∃ L : InvertibleSheaf P,
          Nonempty (L.obj ≅ P.relativeDifferentials R) ∧ (L.npow 3).IsVeryAmpleOver R := by sorry