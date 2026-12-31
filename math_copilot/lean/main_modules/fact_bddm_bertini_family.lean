-- fact_bddm_bertini_family: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_bertini_family_d3caf991) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open AlgebraicGeometry.AffineDistanceVanishing
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The product of complete linear systems, one copy for each divisor of the tuple. -/
abbrev QPCompactification.BertiniTuples (C : QPCompactification S)
    (L : InvertibleSheaf C.Xbar_alg) (k : ℕ) :=
  Fin (Module.finrank ℂ E - 1) → Projectivization ℂ (BertiniSections (L.tensorPow k))

noncomputable def QPCompactification.bertiniTupleIdeal (C : QPCompactification S)
    {L : InvertibleSheaf C.Xbar_alg} {k : ℕ} (t : C.BertiniTuples L k)
    (i : Fin (Module.finrank ℂ E - 1)) : C.Xbar_alg.IdealSheafData :=
  (L.tensorPow k).zeroLocusIdealSheaf (t i).rep

noncomputable def QPCompactification.bertiniCurve (C : QPCompactification S)
    {L : InvertibleSheaf C.Xbar_alg} {k : ℕ} (t : C.BertiniTuples L k) :
    Set C.analyticSpace :=
  ⋂ i, C.divisorAnalyticPoints (C.bertiniTupleIdeal (L := L) (k := k) t i)

/-- The good locus uses one coordinate hyperplane per incident member of the combined list. -/
noncomputable def QPCompactification.bertiniGoodTuples (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (k : ℕ) :
    Set (C.BertiniTuples L k) :=
  {t | (∀ i, Smooth ((C.bertiniTupleIdeal (L := L) (k := k) t i).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ)))) ∧
    let A := Fin.addCases (fun i => C.divisorAnalyticPoints
      (C.bertiniTupleIdeal (L := L) (k := k) t i)) D.component
    ∀ x ∈ ⋃ i, A i, Nonempty (C.SNCBoundaryChart A x)}

/-- Zariski openness on a product of projective spaces, tested on the product of punctured
vector spaces. The inverse image of the closed complement is given by polynomial equations. -/
def BertiniTupleZariskiOpen {V : Type} [AddCommGroup V] [Module ℂ V] {r m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) (U : Set (Fin r → Projectivization ℂ V)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin r × Fin m) ℂ),
    ∀ s : Fin r → {v : V // v ≠ 0},
      (fun i => Projectivization.mk' ℂ (s i)) ∈ U ↔
        ∃ F ∈ P, MvPolynomial.eval (fun ij => b.equivFun (s ij.1).1 ij.2) F ≠ 0

theorem QPCompactification.bertiniGoodTuples_zariskiOpen (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (hn : 2 ≤ Module.finrank ℂ E) (k : ℕ) (hk : 3 ≤ k) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ (BertiniSections (L.tensorPow k))),
      BertiniTupleZariskiOpen b (C.bertiniGoodTuples D L k) := by sorry

theorem QPCompactification.bertini_family_nonempty (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (hn : 2 ≤ Module.finrank ℂ E) (k : ℕ) (hk : 3 ≤ k) :
    (C.bertiniGoodTuples D L k).Nonempty := by sorry

theorem QPCompactification.bertini_family_tangent (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (hn : 2 ≤ Module.finrank ℂ E) (k : ℕ) (hk : 3 ≤ k)
    (x : M) (v : TangentSpace (modelWithCornersSelf ℂ E) x) :
    ∃ t ∈ C.bertiniGoodTuples D L k,
      ∃ (f : ℂ → M) (ε : ℝ), 0 < ε ∧ f 0 = x ∧
        MDifferentiableOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) f
          (Metric.ball 0 ε) ∧
        Set.MapsTo f (Metric.ball 0 ε)
          (C.inclusion ⁻¹' C.bertiniCurve (L := L) (k := k) t) ∧
        mfderiv (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) f 0 (1 : ℂ) = v := by sorry

/-- Local product charts for the incidence family, preserving the projection and the marks. -/
def BertiniMarkedLocallyTrivial {T A : Type} [TopologicalSpace T] [TopologicalSpace A]
    (fiber : T → Set A) (marks : Set A) : Prop :=
  (∀ t, (fiber t ∩ marks).Finite) ∧
  ∀ t : T, ∃ U : Opens T, t ∈ U ∧
    ∃ e : Homeomorph {p : U × A // p.2 ∈ fiber p.1.1} (U × ↥(fiber t)),
      ∀ p, (e p).1 = p.1.1 ∧ (p.1.2 ∈ marks ↔ (e p).2.1 ∈ marks)

theorem QPCompactification.bertini_family_locally_trivial (C : QPCompactification S)
    (D : C.SNCBoundary) (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (hn : 2 ≤ Module.finrank ℂ E) (k : ℕ) (hk : 3 ≤ k) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ (BertiniSections (L.tensorPow k))) :
    letI : TopologicalSpace (BertiniSections (L.tensorPow k)) :=
      TopologicalSpace.induced b.equivFun inferInstance
    BertiniMarkedLocallyTrivial
      (fun t : ↥(C.bertiniGoodTuples D L k) => C.bertiniCurve (L := L) (k := k) t.1)
      C.boundary := by sorry

abbrev BertiniProjectivePoint (N : ℕ) := Projectivization ℂ (Fin (N + 1) → ℂ)

/-- Local equation of a homogeneous polynomial on the affine chart where coordinate `i`
is nonzero. -/
noncomputable def bertiniDehomEquation {N : ℕ} (i : Fin (N + 1))
    (F : MvPolynomial (Fin (N + 1)) ℂ) (p : BertiniProjectivePoint N) : ℂ :=
  MvPolynomial.eval (Fin.insertNth (α := fun _ => ℂ) i 1
    (Projectivization.affineChart (K := ℂ) i p)) F

/-- The two linear conditions defining the system with prescribed point and tangent vector. -/
noncomputable def bertiniPrescribedConditions {N : ℕ} (x : BertiniProjectivePoint N)
    (v : TangentSpace (modelWithCornersSelf ℂ (Fin N → ℂ)) x) (i : Fin (N + 1))
    (F : MvPolynomial (Fin (N + 1)) ℂ) : ℂ × ℂ :=
  (bertiniDehomEquation i F x,
    mfderiv (modelWithCornersSelf ℂ (Fin N → ℂ)) (modelWithCornersSelf ℂ ℂ)
      (bertiniDehomEquation i F) x v)

theorem bertiniPrescribedConditions_add {N : ℕ} (x : BertiniProjectivePoint N)
    (v : TangentSpace (modelWithCornersSelf ℂ (Fin N → ℂ)) x) (i : Fin (N + 1))
    (hi : x.rep i ≠ 0) (F G : MvPolynomial (Fin (N + 1)) ℂ) :
    bertiniPrescribedConditions x v i (F + G) =
      bertiniPrescribedConditions x v i F + bertiniPrescribedConditions x v i G := by sorry

theorem bertiniPrescribedConditions_smul {N : ℕ} (x : BertiniProjectivePoint N)
    (v : TangentSpace (modelWithCornersSelf ℂ (Fin N → ℂ)) x) (i : Fin (N + 1))
    (hi : x.rep i ≠ 0) (a : ℂ) (F : MvPolynomial (Fin (N + 1)) ℂ) :
    bertiniPrescribedConditions x v i (a • F) = a • bertiniPrescribedConditions x v i F := by sorry

noncomputable def bertiniPrescribedSystem {N : ℕ} (d : ℕ) (x : BertiniProjectivePoint N)
    (v : TangentSpace (modelWithCornersSelf ℂ (Fin N → ℂ)) x) (i : Fin (N + 1))
    (hi : x.rep i ≠ 0) : Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d ⊓
    LinearMap.ker ({ toFun := bertiniPrescribedConditions x v i
                     map_add' := bertiniPrescribedConditions_add x v i hi
                     map_smul' := bertiniPrescribedConditions_smul x v i hi } :
      LinearMap (RingHom.id ℂ) (MvPolynomial (Fin (N + 1)) ℂ) (ℂ × ℂ))

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def bertiniPolynomialIdeal {N d : ℕ}
    (F : MvPolynomial (Fin (N + 1)) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d) :
    (projectiveSpace ℂ N).IdealSheafData :=
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) := ⊥
  let f : bertiniAmbientGrading N d :=
    ⟨Ideal.Quotient.mk I.toIdeal F, Submodule.mem_map.mpr ⟨F, hF, rfl⟩⟩
  (bertiniAmbientTwist N d).zeroLocusIdealSheaf
    (Proj.toTwistingSheaf (bertiniAmbientGrading N) rfl ⊤ f)

theorem prescribed_point_bertini (N d m : ℕ) (hN : 3 ≤ N) (hd : 3 ≤ d)
    (x : BertiniProjectivePoint N) (v : TangentSpace (modelWithCornersSelf ℂ (Fin N → ℂ)) x)
    (i : Fin (N + 1)) (hi : x.rep i ≠ 0)
    (Y : ClosedSubvariety (projectiveSpace ℂ N))
    (hY : SmoothOfRelativeDimension m (Y.Z ↘ Spec (.of ℂ))) (hm : 1 ≤ m)
    (hy : 2 ≤ m ∨ (projectiveSpaceAnalytificationEquivProjectivization N).symm x ∉ Y.complexPoints) :
    let V := bertiniPrescribedSystem d x v i hi
    BertiniGeneral (fun p : Projectivization ℂ V =>
      let I := bertiniPolynomialIdeal p.rep.1 p.rep.2.1
      Smooth (I.subschemeι ≫ (projectiveSpace ℂ N ↘ Spec (.of ℂ))) ∧
        SmoothOfRelativeDimension (m - 1) ((I.comap Y.ι).subschemeι ≫ (Y.Z ↘ Spec (.of ℂ)))) ∧
    {y : BertiniProjectivePoint N | ∀ F : V, MvPolynomial.eval y.rep F.1 = 0} = {x} := by sorry