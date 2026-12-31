-- lemma_disk_lifting: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_lifting_65e297ed) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

-- Use the standard complex structures explicitly, independently of extra imports.
local instance (priority := 10000) diskLiftingComplexField : NontriviallyNormedField ℂ :=
  Complex.instDenselyNormedField.toNontriviallyNormedField

local instance (priority := 10000) diskLiftingComplexNormedSpace : NormedSpace ℂ ℂ :=
  @NormedField.toNormedSpace ℂ Complex.instNormedField

local instance (priority := 10000) diskLiftingComplexFiniteDimensional : FiniteDimensional ℂ ℂ :=
  Module.Finite.self ℂ

local instance (priority := 10000) diskLiftingComplexMetric : PseudoMetricSpace ℂ :=
  Complex.instNormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace

local instance (priority := 10000) diskLiftingComplexTopology : TopologicalSpace ℂ :=
  diskLiftingComplexMetric.toUniformSpace.toTopologicalSpace

local instance (priority := 10000) diskLiftingComplexChart : ChartedSpace ℂ ℂ :=
  @chartedSpaceSelf ℂ diskLiftingComplexTopology

local instance (priority := 10000) diskLiftingOpenChart (U : Opens ℂ) : ChartedSpace ℂ U :=
  @Opens.instChartedSpace ℂ ℂ diskLiftingComplexTopology diskLiftingComplexTopology
    diskLiftingComplexChart U

local instance (priority := 10000) diskLiftingOpenManifold (U : Opens ℂ) :
    IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ U :=
  @Opens.instIsManifoldSubtypeMem ℂ diskLiftingComplexField ℂ Complex.instNormedAddCommGroup
    diskLiftingComplexNormedSpace ℂ diskLiftingComplexTopology _ ⊤ ℂ diskLiftingComplexTopology
    diskLiftingComplexChart instIsManifoldModelSpace U

/-- The open unit disk with its open-submanifold structure. -/
noncomputable abbrev unitDiskOpen : Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

/-- The punctured open unit disk with its open-submanifold structure. -/
noncomputable abbrev puncturedUnitDiskOpen : Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩

/-- Inclusion of the punctured open unit disk into the open unit disk. -/
noncomputable def puncturedUnitDiskPoint (z : puncturedUnitDiskOpen) : unitDiskOpen :=
  ⟨z.val, z.property.1⟩

noncomputable def diskLiftExtend {A : Type*} (g : unitDiskOpen → A)
    (base : unitDiskOpen) (t : ℂ) : A := by
  classical
  exact if ht : t ∈ unitDiskOpen then g ⟨t, ht⟩ else g base

theorem diskLiftExtend_coe {A : Type*} (g : unitDiskOpen → A)
    (base t : unitDiskOpen) : diskLiftExtend g base t.val = g t := by
  simp only [diskLiftExtend, dite_eq_left t.property]

section
open Filter
open scoped Topology

theorem diskLift_factor_vector {n : ℕ} {v : ℂ → Fin (n + 1) → ℂ} {z : ℂ}
    (hv : AnalyticAt ℂ v z) (hnz : ∃ᶠ t in 𝓝 z, v t ≠ 0) :
    ∃ (m : ℕ) (w : ℂ → Fin (n + 1) → ℂ), AnalyticAt ℂ w z ∧ w z ≠ 0 ∧
      ∀ᶠ t in 𝓝 z, v t = (t - z) ^ m • w t := by
  have horder : analyticOrderAt v z ≠ ⊤ := fun hh ↦
    hnz ((analyticOrderAt_eq_top.mp hh).mono fun _ heq hne ↦ hne heq)
  obtain ⟨w, hw, hw0, heq⟩ := hv.analyticOrderAt_ne_top.mp horder
  exact ⟨_, w, hw, hw0, heq⟩

theorem diskLift_analytic_projective_model {n : ℕ} {z : ℂ}
    {v : ℂ → Fin (n + 1) → ℂ} (hv : AnalyticAt ℂ v z) (hnz : v z ≠ 0) :
    ∃ g : ℂ → Projectivization ℂ (Fin (n + 1) → ℂ),
      MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ)) g z ∧
      ∀ᶠ t in 𝓝 z, ∃ ht : v t ≠ 0, g t = Projectivization.mk ℂ (v t) ht := by
  classical
  let g : ℂ → Projectivization ℂ (Fin (n + 1) → ℂ) := fun t ↦
    if ht : v t ≠ 0 then Projectivization.mk ℂ (v t) ht else Projectivization.mk ℂ (v z) hnz
  have heq : ∀ᶠ t in 𝓝 z, ∃ ht : v t ≠ 0, g t = Projectivization.mk ℂ (v t) ht := by
    filter_upwards [hv.continuousAt.eventually_ne hnz] with t ht
    exact ⟨ht, dite_eq_left ht⟩
  exact ⟨g, (Projectivization.contMDiffAt_of_eventually_eq_mk
    (hv.contDiffAt (n := (1 : ℕ∞ω))).contMDiffAt heq).mdifferentiableAt one_ne_zero, heq⟩
end

noncomputable def diskLiftPointFactor {A B : Scheme.{0}}
    [A.Over (Spec (.of ℂ))] [B.Over (Spec (.of ℂ))]
    (i : A ⟶ B) [IsOpenImmersion i] [i.IsOver (Spec (.of ℂ))]
    (p : QPComplexPoint B) (hp : p.point ∈ Set.range i) : QPComplexPoint A := by
  let p' : B.Analytification ℂ := ⟨p.val, p.property⟩
  let q := IsOpenImmersion.lift i p.val (fun _ ⟨x, hx⟩ ↦
    hx ▸ (p'.hom_apply_eq_toScheme x).symm ▸ hp)
  have hq : q ≫ i = p.val := IsOpenImmersion.lift_fac ..
  exact ⟨q, by rw [← (Scheme.Hom.isOver_iff _).mp (inferInstance : i.IsOver (Spec (.of ℂ))), ← Category.assoc,
    hq, p.property]⟩

theorem diskLiftPointFactor_map {A B : Scheme.{0}}
    [A.Over (Spec (.of ℂ))] [B.Over (Spec (.of ℂ))]
    (i : A ⟶ B) [IsOpenImmersion i] [i.IsOver (Spec (.of ℂ))]
    (p : QPComplexPoint B) (hp : p.point ∈ Set.range i) :
    (diskLiftPointFactor i p hp).map i = p :=
  Subtype.ext (IsOpenImmersion.lift_fac ..)

noncomputable def diskLiftChartSpec (n : ℕ) (i : Fin (n + 1)) :
    Spec (.of (MvPolynomial (Fin n) ℂ)) ⟶ projectiveSpace ℂ n :=
  (projectiveSpaceChartIsoSpec ℂ n i).inv ≫ projectiveSpaceChartι ℂ n i

instance diskLiftChartSpec_open (n : ℕ) (i : Fin (n + 1)) : IsOpenImmersion (diskLiftChartSpec n i) :=
  show IsOpenImmersion ((projectiveSpaceChartIsoSpec ℂ n i).inv ≫ projectiveSpaceChartι ℂ n i) from
    inferInstance

instance diskLiftChartSpec_over (n : ℕ) (i : Fin (n + 1)) :
    (diskLiftChartSpec n i).IsOver (Spec (.of ℂ)) :=
  show ((projectiveSpaceChartIsoSpec ℂ n i).inv ≫ projectiveSpaceChartι ℂ n i).IsOver (Spec (.of ℂ)) from
    inferInstance

theorem diskLiftChartSpec_range (n : ℕ) (i : Fin (n + 1)) :
    (diskLiftChartSpec n i).opensRange = projectiveSpaceBasicOpen ℂ n i := by
  change ((projectiveSpaceChartIsoSpec ℂ n i).inv ≫ projectiveSpaceChartι ℂ n i).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, opensRange_projectiveSpaceChartι]

section
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem diskLiftChartSpec_preimage (n : ℕ) (i : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : f.IsHomogeneous 1) :
    diskLiftChartSpec n i ⁻¹ᵁ
      Proj.basicOpen (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).quotientGrading
        (Ideal.Quotient.mk _ f) = PrimeSpectrum.basicOpen (TauCeti.dehomogenize i f) := by
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := ⊥
  let equiv := (I.awayEquivDehomogenize i).trans
    ((Ideal.quotientEquivAlgOfEq ℂ
      (show I.toIdeal.map (TauCeti.dehomogenize i) = ⊥ from Ideal.map_bot)).trans
      (AlgEquiv.quotientBot ℂ (MvPolynomial (Fin n) ℂ)))
  have hcoord : Ideal.Quotient.mk I.toIdeal f ∈ I.quotientGrading 1 :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).2 ⟨f, hf, rfl⟩
  have heq : diskLiftChartSpec n i = Spec.map (CommRingCat.ofHom equiv.toRingHom) ≫
      Proj.awayι I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos := by
    change (Spec.map (CommRingCat.ofHom equiv.toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv) ≫
      (Proj.basicOpen I.quotientGrading _).ι = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  refine (congrArg (fun m : Spec (.of (MvPolynomial (Fin n) ℂ)) ⟶ Proj I.quotientGrading ↦
    m ⁻¹ᵁ Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal f)) heq).trans ?_
  rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ _ Nat.one_pos hcoord Nat.one_pos,
    SpecMap_preimage_basicOpen]
  congr 1
  change equiv (Away.mk _ (I.mk_X_mem_quotientGrading i) 1
    (Ideal.Quotient.mk I.toIdeal f ^ 1) _) = _
  have ha : ∀ g : MvPolynomial (Fin (n + 1)) ℂ,
      ∀ hg : Ideal.Quotient.mk I.toIdeal g ∈ I.quotientGrading (1 • 1),
      equiv (Away.mk _ (I.mk_X_mem_quotientGrading i) 1 _ hg) = TauCeti.dehomogenize i g := by
    intro g hg
    simp only [equiv, AlgEquiv.trans_apply, HomogeneousIdeal.awayEquivDehomogenize_mk]
    exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize i g)
  simpa only [pow_one] using ha f (by simpa only [one_nsmul] using hcoord)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

theorem diskLift_chart_mem (P : QPCompactification S) (p : QPComplexPoint P.Xbar_alg)
    (i : Fin (P.N + 1)) :
    P.embedding p.point ∈ projectiveSpaceBasicOpen ℂ P.N i ↔
      (P.kappa p).val ∈ Projectivization.affineOpen i := by
  let v := (P.kappa p).val.rep
  have hv : v ≠ 0 := Projectivization.rep_ne_zero _
  have heq : Projectivization.mk ℂ v hv = (P.kappa p).val := Projectivization.mk_rep _
  rw [← heq, Projectivization.mk_mem_affineOpen_iff]
  change MvPolynomial.X i ∉ qpProjectivePointIdeal (P.embedding p.point) ↔ v i ≠ 0
  exact (P.kappa_coordinates p v hv heq 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).not.trans
    (by rw [MvPolynomial.eval_X])

theorem diskLift_chart_coordinates (P : QPCompactification S) (p : QPComplexPoint P.Xbar_alg)
    (i : Fin (P.N + 1)) (r : (Spec (.of (MvPolynomial (Fin P.N) ℂ))).Analytification ℂ)
    (hr : r.hom ≫ diskLiftChartSpec P.N i = p.val ≫ P.embedding) :
    Spec.analytificationEquivAlgHom r =
      MvPolynomial.aeval (Projectivization.affineChart i (P.kappa p).val) := by
  classical
  have hpoint : diskLiftChartSpec P.N i r.toScheme = P.embedding p.point := by
    exact congrArg (fun u : Spec (.of ℂ) ⟶ projectiveSpace ℂ P.N ↦ u (IsLocalRing.closedPoint ℂ)) hr
  have hmem : (P.kappa p).val ∈ Projectivization.affineOpen i :=
    (diskLift_chart_mem P p i).mp (by
      rw [← hpoint, ← diskLiftChartSpec_range]
      exact ⟨r.toScheme, rfl⟩)
  let w := Projectivization.affineChart i (P.kappa p).val
  let v : Fin (P.N + 1) → ℂ := i.insertNth 1 w
  have hv : v ≠ 0 := fun heq ↦ by simpa [v] using congrFun heq i
  have hrep : Projectivization.mk ℂ v hv = (P.kappa p).val :=
    (Projectivization.affineChart_symm_apply i w).symm.trans
      ((Projectivization.affineChart i).left_inv hmem)
  apply MvPolynomial.algHom_ext
  intro j
  let f := MvPolynomial.X (i.succAbove j) - MvPolynomial.C (w j) * MvPolynomial.X i
  have hf : f.IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.isHomogeneous_X ℂ _) ?_
    simpa only [zero_add] using MvPolynomial.IsHomogeneous.mul
      (MvPolynomial.isHomogeneous_C (σ := Fin (P.N + 1)) (w j)) (MvPolynomial.isHomogeneous_X ℂ i)
  have hfzero : MvPolynomial.eval v f = 0 := by simp [f, v]
  have hvanish := (P.kappa_coordinates p v hv hrep 1 f hf).2 hfzero
  have hnon : r.toScheme ∉ PrimeSpectrum.basicOpen (TauCeti.dehomogenize i f) := by
    rw [← diskLiftChartSpec_preimage _ _ _ hf]
    change diskLiftChartSpec P.N i r.toScheme ∉ Proj.basicOpen _ _
    rw [hpoint]
    exact fun h ↦ h hvanish
  let φ := Spec.analytificationEquivAlgHom r
  have hrmap : r.hom = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    have heq := congrArg Scheme.Analytification.hom
      ((Spec.analytificationEquivAlgHom (K := ℂ)).symm_apply_apply r)
    simpa only [Spec.analytificationEquivAlgHom_symm_hom] using heq.symm
  have hne : IsLocalRing.closedPoint ℂ ∉ PrimeSpectrum.basicOpen (φ (TauCeti.dehomogenize i f)) := by
    change IsLocalRing.closedPoint ℂ ∉ (PrimeSpectrum.basicOpen
      ((CommRingCat.ofHom φ.toRingHom).hom (TauCeti.dehomogenize i f)) : (Spec (.of ℂ)).Opens)
    rw [← SpecMap_preimage_basicOpen (CommRingCat.ofHom φ.toRingHom), ← hrmap]
    exact hnon
  have hzero : φ (TauCeti.dehomogenize i f) = 0 := by
    by_contra hnz
    exact hne (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_ne_zero.mpr hnz))
  have hdehom : TauCeti.dehomogenize i f = MvPolynomial.X j - MvPolynomial.C (w j) := by
    simp [f, MvPolynomial.algHom_C]
  rw [hdehom, map_sub, MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hzero
  simpa only [MvPolynomial.aeval_X] using hzero
end

abbrev diskLiftAnPoint {A : Scheme.{0}} [A.Over (Spec (.of ℂ))]
    (p : QPComplexPoint A) : A.Analytification ℂ := ⟨p.val, p.property⟩

theorem diskLift_eval_appLE {A B : Scheme.{0}} [A.Over (Spec (.of ℂ))]
    [B.Over (Spec (.of ℂ))] (f : A ⟶ B) [f.IsOver (Spec (.of ℂ))]
    (p : QPComplexPoint A) {U : B.Opens} {V : A.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (hp : ⊤ ≤ p.val ⁻¹ᵁ V) (hpf : ⊤ ≤ (p.map f).val ⁻¹ᵁ U) (s : Γ(B, U)) :
    (diskLiftAnPoint (p.map f)).evalSection U hpf s =
      (diskLiftAnPoint p).evalSection V hp (f.appLE U V h s) := by
  change ((p.val ≫ f).appLE U ⊤ hpf ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) s =
    (f.appLE U V h ≫ p.val.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) s
  rw [Scheme.Hom.appLE_comp_appLE_assoc]

theorem diskLift_eval_ι {A : Scheme.{0}} [A.Over (Spec (.of ℂ))] (U : A.Opens)
    (p : QPComplexPoint U) (hp : ⊤ ≤ (p.map U.ι).val ⁻¹ᵁ U) (s : Γ(U, ⊤)) :
    (diskLiftAnPoint (p.map U.ι)).evalSection U hp (U.topIso.hom s) =
      (diskLiftAnPoint p).evalTop s := by
  have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.property
  have heq : U.ι.appLE U ⊤ hU = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso]
    rfl
  rw [diskLift_eval_appLE U.ι p hU (by simp) hp, heq, Iso.hom_inv_id_apply]
  rfl

theorem diskLift_eval_eq {A : Scheme.{0}} [A.Over (Spec (.of ℂ))]
    {p q : QPComplexPoint A} (h : p = q) {U : A.Opens}
    (hp : ⊤ ≤ p.val ⁻¹ᵁ U) (hq : ⊤ ≤ q.val ⁻¹ᵁ U) (s : Γ(A, U)) :
    (diskLiftAnPoint p).evalSection U hp s = (diskLiftAnPoint q).evalSection U hq s := by
  subst q
  rfl

theorem diskLift_over_of_fac {A B C : Scheme.{0}} [A.Over (Spec (.of ℂ))]
    [B.Over (Spec (.of ℂ))] [C.Over (Spec (.of ℂ))] (f : A ⟶ B)
    (i : B ⟶ C) [hi : i.IsOver (Spec (.of ℂ))] (g : A ⟶ C)
    [hg : g.IsOver (Spec (.of ℂ))] (h : f ≫ i = g) : f.IsOver (Spec (.of ℂ)) :=
  (Scheme.Hom.isOver_iff _).mpr (by
    rw [← (Scheme.Hom.isOver_iff _).mp hi, ← Category.assoc, h,
      (Scheme.Hom.isOver_iff _).mp hg])

section
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

abbrev diskLiftAffineOpen (P : QPCompactification S) (i : Fin (P.N + 1)) : P.Xbar_alg.Opens :=
  P.embedding ⁻¹ᵁ projectiveSpaceBasicOpen ℂ P.N i

theorem diskLift_isAffineOpen (P : QPCompactification S) (i : Fin (P.N + 1)) :
    IsAffineOpen (projectiveSpaceBasicOpen ℂ P.N i) := by
  rw [← diskLiftChartSpec_range]
  exact isAffineOpen_opensRange _

theorem diskLift_section_polynomial (P : QPCompactification S) (i : Fin (P.N + 1))
    (s : Γ(P.Xbar_alg, diskLiftAffineOpen P i)) :
    ∃ f : MvPolynomial (Fin P.N) ℂ,
      ∀ (p : QPComplexPoint P.Xbar_alg) (hp : p.point ∈ diskLiftAffineOpen P i),
        (diskLiftAnPoint p).evalSection (diskLiftAffineOpen P i)
            (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.2 hp) s =
          MvPolynomial.eval (Projectivization.affineChart i (P.kappa p).val) f := by
  let U := projectiveSpaceBasicOpen ℂ P.N i
  let δ := diskLiftChartSpec P.N i
  obtain ⟨g, rfl⟩ := P.embedding.app_surjective U (diskLift_isAffineOpen P i) s
  have hδU : δ.opensRange = U := diskLiftChartSpec_range P.N i
  have hδ : ⊤ ≤ δ ⁻¹ᵁ U := by rw [← hδU, Scheme.Hom.preimage_opensRange]
  refine ⟨(Scheme.ΓSpecIso _).hom (δ.appLE U ⊤ hδ g), ?_⟩
  intro p hp
  have hp' : (p.map P.embedding).point ∈ Set.range δ := by
    change P.embedding p.point ∈ Set.range δ
    rw [← Scheme.Hom.coe_opensRange, hδU]
    exact hp
  let r := diskLiftPointFactor δ (p.map P.embedding) hp'
  have hr := diskLiftPointFactor_map δ (p.map P.embedding) hp'
  have hrcoord := diskLift_chart_coordinates P p i (diskLiftAnPoint r)
    (congrArg Subtype.val hr)
  have hpr : ⊤ ≤ p.val ⁻¹ᵁ diskLiftAffineOpen P i :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.2 hp
  have hpre : ⊤ ≤ (p.map P.embedding).val ⁻¹ᵁ U := hpr
  have hres := diskLift_eval_appLE P.embedding p (U := U) (V := diskLiftAffineOpen P i)
    le_rfl hpr hpre g
  have hrg := diskLift_eval_appLE δ r hδ (by simp) (by rw [hr]; exact hpre) g
  change _ = MvPolynomial.aeval _ _
  rw [← hrcoord, Spec.analytificationEquivAlgHom_apply, Iso.hom_inv_id_apply]
  rw [← Scheme.Analytification.evalSection_top _ (show ⊤ ≤ r.val ⁻¹ᵁ ⊤ by simp), ← hrg]
  refine Eq.trans ?_ (diskLift_eval_eq hr _ hpre g).symm
  rw [← P.embedding.app_eq_appLE] at hres
  exact hres.symm
end

section
variable {E M E' M' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold (modelWithCornersSelf ℂ E') ⊤ M']
  [ConnectedSpace M'] {S' : SmoothQuasiProjectiveStructure E' M'}

set_option maxHeartbeats 1000000 in
theorem diskLift_rational_chart (P : QPCompactification S) (Q : QPCompactification S')
    {U : Scheme.{0}} [U.Over (Spec (.of ℂ))] (i : U ⟶ P.Xbar_alg)
    [IsOpenImmersion i] [i.IsOver (Spec (.of ℂ))] (f : U ⟶ Q.Xbar_alg)
    [f.IsOver (Spec (.of ℂ))] (source : Fin (P.N + 1)) (target : Fin (Q.N + 1))
    (s : Γ(P.Xbar_alg, diskLiftAffineOpen P source))
    (hs : P.Xbar_alg.basicOpen s ≤ i ''ᵁ (f ⁻¹ᵁ diskLiftAffineOpen Q target)) :
    ∃ (den : MvPolynomial (Fin P.N) ℂ) (num : Fin Q.N → MvPolynomial (Fin P.N) ℂ)
      (orders : Fin Q.N → ℕ),
      ∀ (p : QPComplexPoint U), (p.map i).point ∈ diskLiftAffineOpen P source →
        let w := Projectivization.affineChart source (P.kappa (p.map i)).val
        ((p.map i).point ∈ P.Xbar_alg.basicOpen s ↔ MvPolynomial.eval w den ≠ 0) ∧
        ((p.map i).point ∈ P.Xbar_alg.basicOpen s →
          (Q.kappa (p.map f)).val ∈ Projectivization.affineOpen target ∧
          ∀ j, Projectivization.affineChart target (Q.kappa (p.map f)).val j *
            MvPolynomial.eval w den ^ orders j = MvPolynomial.eval w (num j)) := by
  classical
  let A := diskLiftAffineOpen P source
  let D := P.Xbar_alg.basicOpen s
  let δ := diskLiftChartSpec Q.N target
  have hδ := diskLiftChartSpec_range Q.N target
  let k := IsOpenImmersion.lift i D.ι (by
    rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]
    exact fun _ hx ↦ let ⟨point, _, heq⟩ := hs hx; ⟨point, heq⟩)
  have hk : k ≫ i = D.ι := IsOpenImmersion.lift_fac ..
  letI := diskLift_over_of_fac k i D.ι hk
  let l := IsOpenImmersion.lift δ (k ≫ f ≫ Q.embedding) (by
    rintro _ ⟨x, rfl⟩
    rw [← Scheme.Hom.coe_opensRange δ, hδ]
    have hx : i (k x) ∈ D := by
      rw [← Scheme.Hom.comp_apply, hk]
      exact x.property
    have hh : k x ∈ f ⁻¹ᵁ diskLiftAffineOpen Q target :=
      (Scheme.Hom.apply_mem_image_iff i).1 (hs hx)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hh)
  have hl : l ≫ δ = k ≫ f ≫ Q.embedding := IsOpenImmersion.lift_fac ..
  letI := diskLift_over_of_fac l δ (k ≫ f ≫ Q.embedding) hl
  let coord (j : Fin Q.N) : Γ(D, ⊤) :=
    l.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X j))
  have hA : IsAffineOpen A := (diskLift_isAffineOpen P source).preimage P.embedding
  letI := hA.isLocalization_basicOpen s
  choose orders nums hnums using fun j : Fin Q.N ↦
    IsLocalization.Away.surj s (D.topIso.hom (coord j))
  obtain ⟨den, hden⟩ := diskLift_section_polynomial P source s
  choose num hnum using fun j : Fin Q.N ↦ diskLift_section_polynomial P source (nums j)
  refine ⟨den, num, orders, ?_⟩
  intro p hp
  let q := p.map i
  let qp := diskLiftAnPoint q
  have hqa : ⊤ ≤ q.val ⁻¹ᵁ A := Scheme.Analytification.top_le_preimage_iff_toScheme_mem.2 hp
  refine ⟨?_, ?_⟩
  · rw [← hden q hp]
    exact qp.toScheme_mem_basicOpen_iff hqa s
  intro hmem
  have hqd : ⊤ ≤ q.val ⁻¹ᵁ D := Scheme.Analytification.top_le_preimage_iff_toScheme_mem.2 hmem
  have hqr : q.point ∈ Set.range D.ι := ⟨⟨q.point, hmem⟩, rfl⟩
  let r := diskLiftPointFactor D.ι q hqr
  have hr := diskLiftPointFactor_map D.ι q hqr
  have hrk : r.val ≫ k = p.val := by
    rw [← cancel_mono i, Category.assoc, hk]
    exact congrArg Subtype.val hr
  let rp := diskLiftAnPoint (r.map l)
  have hrcomp : rp.hom ≫ δ = (p.map f).val ≫ Q.embedding := by
    change (r.val ≫ l) ≫ δ = (p.val ≫ f) ≫ Q.embedding
    rw [Category.assoc, hl, ← Category.assoc r.val k, hrk, Category.assoc]
  have hrcoord := diskLift_chart_coordinates Q (p.map f) target rp hrcomp
  have htarget : Q.embedding (p.map f).point ∈ projectiveSpaceBasicOpen ℂ Q.N target := by
    have heq := congrArg (fun u : Spec (.of ℂ) ⟶ projectiveSpace ℂ Q.N ↦
      u (IsLocalRing.closedPoint ℂ)) hrcomp
    change δ rp.toScheme = Q.embedding (p.map f).point at heq
    rw [← heq, ← diskLiftChartSpec_range]
    exact ⟨rp.toScheme, rfl⟩
  refine ⟨(diskLift_chart_mem Q _ target).mp htarget, ?_⟩
  intro j
  have hval : qp.evalSection D hqd (D.topIso.hom (coord j)) =
      Projectivization.affineChart target (Q.kappa (p.map f)).val j := by
    have hrD : ⊤ ≤ (r.map D.ι).val ⁻¹ᵁ D := by rw [hr]; exact hqd
    have hι := (diskLift_eval_eq hr hrD hqd (D.topIso.hom (coord j))).symm.trans
      (diskLift_eval_ι D r hrD (coord j))
    rw [hι, ← MvPolynomial.aeval_X (R := ℂ) (Projectivization.affineChart target
      (Q.kappa (p.map f)).val), ← hrcoord, Spec.analytificationEquivAlgHom_apply]
    simp only [coord, Scheme.Analytification.evalTop_apply, rp, diskLiftAnPoint,
      QPComplexPoint.map, Scheme.Analytification.hom, Scheme.Hom.comp_appTop,
      CategoryTheory.comp_apply]
    rfl
  have heq := congrArg (qp.evalSection D hqd) (hnums j)
  simp only [map_mul, map_pow, Scheme.algebra_section_section_basicOpen,
    RingHom.algebraMap_toAlgebra] at heq
  rw [hval, qp.evalSection_res (P.Xbar_alg.basicOpen_le s) hqd hqa,
    qp.evalSection_res (P.Xbar_alg.basicOpen_le s) hqd hqa, hden q hp, hnum j q hp] at heq
  exact heq
end

section
open Filter
open scoped BigOperators Topology

theorem diskLift_chart_ball {n : ℕ} (g : ℂ → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hg : ∀ t ∈ unitDiskOpen, MDifferentiableAt (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin n → ℂ)) g t)
    (z : unitDiskOpen) (i : Fin (n + 1)) (hi : g z.val ∈ Projectivization.affineOpen i) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z.val r ⊆ (unitDiskOpen : Set ℂ) ∧
      (∀ t ∈ Metric.ball z.val r, g t ∈ Projectivization.affineOpen i) ∧
      AnalyticOnNhd ℂ (Projectivization.affineChart i ∘ g) (Metric.ball z.val r) := by
  have hunit := unitDiskOpen.isOpen.mem_nhds z.property
  have hnear := (hg z.val z.property).continuousAt.preimage_mem_nhds
    ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hunit hnear)
  refine ⟨r, hr, fun t ht ↦ (hsub ht).1, fun t ht ↦ (hsub ht).2, ?_⟩
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro t ht
  have hc := Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i 1 (g t) (hsub ht).2
  have hm := (hc.contMDiffAt ((Projectivization.isOpen_affineOpen i).mem_nhds (hsub ht).2)).mdifferentiableAt
    one_ne_zero
  exact (mdifferentiableAt_iff_differentiableAt.mp (hm.comp t (hg t (hsub ht).1))).differentiableWithinAt

variable {E M E' M' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold (modelWithCornersSelf ℂ E') ⊤ M']
  [ConnectedSpace M'] {S' : SmoothQuasiProjectiveStructure E' M'}

set_option maxHeartbeats 1200000 in
theorem diskLift_local_model (P : QPCompactification S) (Q : QPCompactification S')
    {U : Scheme.{0}} [U.Over (Spec (.of ℂ))] (i : U ⟶ P.Xbar_alg)
    [IsOpenImmersion i] [i.IsOver (Spec (.of ℂ))] (f : U ⟶ Q.Xbar_alg)
    [f.IsOver (Spec (.of ℂ))] (p : ℂ → QPComplexPoint P.Xbar_alg)
    (hp : ∀ t ∈ unitDiskOpen, MDifferentiableAt (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin P.N → ℂ)) (fun x ↦ (P.kappa (p x)).val) t)
    {W : Set ℂ} (b : W → QPComplexPoint U) (hb : ∀ t : W, (b t).map i = p t.val)
    (z : unitDiskOpen) (hW : ∀ᶠ t in 𝓝[≠] z.val, t ∈ W) :
    ∃ g : ℂ → Projectivization ℂ (Fin (Q.N + 1) → ℂ),
      MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (Fin Q.N → ℂ)) g z.val ∧
      ∀ᶠ t in 𝓝 z.val, ∀ ht : t ∈ W, g t = (Q.kappa ((b ⟨t, ht⟩).map f)).val := by
  classical
  obtain ⟨source, hsource⟩ := Projectivization.exists_mem_affineOpen (P.kappa (p z.val)).val
  obtain ⟨r, hr, _, hChart, hcoords⟩ := diskLift_chart_ball _ hp z source hsource
  let ball := Metric.ball z.val r
  have hzball : z.val ∈ ball := Metric.mem_ball_self hr
  have hball : ∀ᶠ t in 𝓝 z.val, t ∈ ball := Metric.isOpen_ball.mem_nhds hzball
  have hnear : ∀ᶠ t in 𝓝[≠] z.val, t ∈ W ∧ t ∈ ball :=
    hW.and (hball.filter_mono nhdsWithin_le_nhds)
  obtain ⟨sample, hsW, hsBall, hsCenter⟩ : ∃ t : ℂ,
      t ∈ W ∧ t ∈ ball ∧ (z.val ∈ W → t = z.val) := by
    by_cases hzW : z.val ∈ W
    · exact ⟨z.val, hzW, hzball, fun _ ↦ rfl⟩
    · obtain ⟨t, htW, htBall⟩ := hnear.exists
      exact ⟨t, htW, htBall, fun hh ↦ (hzW hh).elim⟩
  let samplePoint := b ⟨sample, hsW⟩
  obtain ⟨target, htarget⟩ := Projectivization.exists_mem_affineOpen (Q.kappa (samplePoint.map f)).val
  let V := i ''ᵁ (f ⁻¹ᵁ diskLiftAffineOpen Q target)
  have hsV : (samplePoint.map i).point ∈ V :=
    ⟨samplePoint.point, (diskLift_chart_mem Q _ target).2 htarget, rfl⟩
  have hsA : (samplePoint.map i).point ∈ diskLiftAffineOpen P source := by
    rw [show samplePoint.map i = p sample from hb ⟨sample, hsW⟩]
    exact (diskLift_chart_mem P _ source).2 (hChart _ hsBall)
  obtain ⟨s, hs, hsMem⟩ := ((diskLift_isAffineOpen P source).preimage P.embedding).exists_basicOpen_le
    ⟨_, hsV⟩ hsA
  obtain ⟨den, num, orders, hrational⟩ := diskLift_rational_chart P Q i f source target s hs
  let w t := Projectivization.affineChart source (P.kappa (p t)).val
  let d t := MvPolynomial.eval (w t) den
  let numer j t := MvPolynomial.eval (w t) (num j)
  let order := ∑ j, orders j
  let v t : Fin (Q.N + 1) → ℂ := target.insertNth (d t ^ order)
    (fun j ↦ numer j t * d t ^ (order - orders j))
  have hpoly (pol : MvPolynomial (Fin P.N) ℂ) : AnalyticOnNhd ℂ (fun t ↦ MvPolynomial.eval (w t) pol) ball := by
    intro t ht
    exact (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Fin P.N → ℂ))
      pol (w t) (Set.mem_univ _)).comp (hcoords t ht)
  have hv : AnalyticAt ℂ v z.val := by
    apply analyticAt_pi_iff.2
    intro j
    refine Fin.succAboveCases target ?_ (fun k ↦ ?_) j
    · change AnalyticAt ℂ (fun t : ℂ ↦ v t target) z.val
      simp only [v, Fin.insertNth_apply_same]
      exact (hpoly den z.val hzball).fun_pow order
    · change AnalyticAt ℂ (fun t : ℂ ↦ v t (target.succAbove k)) z.val
      simp only [v, Fin.insertNth_apply_succAbove]
      exact (hpoly (num k) z.val hzball).fun_mul
        ((hpoly den z.val hzball).fun_pow (order - orders k))
  have hvnz {t : ℂ} (ht : d t ≠ 0) : v t ≠ 0 := by
    intro hv0
    have h := congrFun hv0 target
    exact pow_ne_zero order ht (by simpa only [v, Fin.insertNth_apply_same, Pi.zero_apply] using h)
  have hrAt {t : ℂ} (htW : t ∈ W) (htBall : t ∈ ball) :=
    hrational (b ⟨t, htW⟩) (by rw [hb ⟨t, htW⟩]; exact (diskLift_chart_mem P _ source).2 (hChart t htBall))
  have hdenSample : d sample ≠ 0 := by
    have hd := (hrAt hsW hsBall).1.mp hsMem
    rwa [hb ⟨sample, hsW⟩] at hd
  have hrep {t : ℂ} (htW : t ∈ W) (htBall : t ∈ ball) (htd : d t ≠ 0) :
      Projectivization.mk ℂ (v t) (hvnz htd) = (Q.kappa ((b ⟨t, htW⟩).map f)).val := by
    have hf := (hrAt htW htBall).2 ((hrAt htW htBall).1.mpr (by rwa [hb ⟨t, htW⟩]))
    let val := (Q.kappa ((b ⟨t, htW⟩).map f)).val
    let chart := Projectivization.affineChart (K := ℂ) target
    let vec : Fin (Q.N + 1) → ℂ := target.insertNth 1 (chart val)
    have hvec : vec ≠ 0 := fun hh ↦ by simpa [vec] using congrFun hh target
    have hpv : Projectivization.mk ℂ vec hvec = val :=
      (Projectivization.affineChart_symm_apply target _).symm.trans (chart.left_inv hf.1)
    change Projectivization.mk ℂ (v t) (hvnz htd) = val
    rw [← hpv, Projectivization.mk_eq_mk_iff']
    refine ⟨d t ^ order, funext fun j ↦ ?_⟩
    refine Fin.succAboveCases target ?_ (fun k ↦ ?_) j
    · simp [v, vec]
    · have hpow : orders k ≤ order := Finset.single_le_sum (f := orders) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have hc := hf.2 k
      rw [hb ⟨t, htW⟩] at hc
      change chart val k * d t ^ orders k = numer k t at hc
      simp only [v, vec, Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul]
      rw [← hc, mul_assoc, ← pow_add, Nat.add_sub_of_le hpow, mul_comm]
  by_cases hzW : z.val ∈ W
  · have hd : d z.val ≠ 0 := hsCenter hzW ▸ hdenSample
    obtain ⟨g, hg, heg⟩ := diskLift_analytic_projective_model hv (hvnz hd)
    refine ⟨g, hg, ?_⟩
    filter_upwards [heg, hball, (hpoly den z.val hzball).continuousAt.eventually_ne hd] with t ht htBall htd htW
    exact ht.2.trans (hrep htW htBall htd)
  · have hdn : ∀ᶠ t in 𝓝[≠] z.val, d t ≠ 0 := by
      rcases (hpoly den z.val hzball).eventually_eq_zero_or_eventually_ne_zero with heq | hne
      · exact (hdenSample ((hpoly den).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball _ _).isPreconnected hzball heq hsBall)).elim
      · exact hne
    have hfreq : ∃ᶠ t in 𝓝 z.val, v t ≠ 0 :=
      (hdn.mono fun _ ht ↦ hvnz ht).frequently.filter_mono nhdsWithin_le_nhds
    obtain ⟨m, reduced, hred, hredz, hredEq⟩ := diskLift_factor_vector hv hfreq
    obtain ⟨g, hg, hgEq⟩ := diskLift_analytic_projective_model hred hredz
    refine ⟨g, hg, ?_⟩
    rw [eventually_nhdsWithin_iff] at hdn
    filter_upwards [hball, hdn, hredEq, hgEq] with t htBall htden htRed hgRep htW
    have hnz : t ≠ z.val := fun hh ↦ hzW (hh ▸ htW)
    have htd := htden hnz
    rw [hgRep.2, ← hrep htW htBall htd, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨(t - z.val) ^ m, htRed.symm⟩
end

section
open Filter
open scoped Topology

noncomputable def diskLiftCenter : unitDiskOpen := ⟨0, Metric.mem_ball_self zero_lt_one⟩

theorem diskLift_punctured_eventually (z : unitDiskOpen) :
    ∀ᶠ t in 𝓝[≠] z.val, t ∈ puncturedUnitDiskOpen := by
  have hunit : ∀ᶠ t in 𝓝 z.val, t ∈ unitDiskOpen := unitDiskOpen.isOpen.mem_nhds z.property
  have hnz : ∀ᶠ t in 𝓝[≠] z.val, t ≠ (0 : ℂ) := by
    by_cases hz : z.val = 0
    · rw [hz]
      exact self_mem_nhdsWithin
    · have hnear : ∀ᶠ t in 𝓝 z.val, t ≠ (0 : ℂ) := isOpen_compl_singleton.mem_nhds hz
      exact hnear.filter_mono nhdsWithin_le_nhds
  exact (hunit.filter_mono nhdsWithin_le_nhds).and hnz

theorem diskLift_punctured_dense : DenseRange puncturedUnitDiskPoint := by
  rw [DenseRange, dense_iff_inter_open]
  intro V hV hne
  have hOpen : IsOpen (Subtype.val '' V : Set ℂ) := unitDiskOpen.isOpen.isOpenMap_subtype_val _ hV
  obtain ⟨t, ht, htz⟩ := (dense_iff_inter_open.mp (dense_compl_singleton (0 : ℂ))) _ hOpen
    (hne.image Subtype.val)
  obtain ⟨z, hzV, rfl⟩ := ht
  exact ⟨z, hzV, ⟨⟨z.val, ⟨z.property, htz⟩⟩, rfl⟩⟩

theorem diskLift_restrict_mdiffAt {n : ℕ} {g : ℂ → Projectivization ℂ (Fin (n + 1) → ℂ)}
    {z : unitDiskOpen} (hg : MDifferentiableAt (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin n → ℂ)) g z.val) :
    MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (Fin n → ℂ))
      (g ∘ (Subtype.val : unitDiskOpen → ℂ)) z :=
  TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mpr hg

variable {E M E' M' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold (modelWithCornersSelf ℂ E') ⊤ M']
  [ConnectedSpace M'] {S' : SmoothQuasiProjectiveStructure E' M'}

theorem diskLift_extend_mdiff (P : QPCompactification S) (a : unitDiskOpen → P.analyticSpace)
    (ha : P.IsHolomorphic (F := ℂ) a) :
    ∀ t ∈ unitDiskOpen, MDifferentiableAt (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin P.N → ℂ))
      (fun x ↦ (P.kappa (diskLiftExtend (P.kappa.symm ∘ a) diskLiftCenter x)).val) t := by
  intro t ht
  apply (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (x := ⟨t, ht⟩)).mp
  have heq : (fun x ↦ (P.kappa (diskLiftExtend (P.kappa.symm ∘ a) diskLiftCenter x)).val) ∘
      (Subtype.val : unitDiskOpen → ℂ) = P.ambientMap ∘ a := by
    funext z
    change (P.kappa (diskLiftExtend (P.kappa.symm ∘ a) diskLiftCenter z.val)).val = (a z).val
    rw [diskLiftExtend_coe, Function.comp_apply, Equiv.apply_symm_apply]
  rw [heq]
  exact ha ⟨t, ht⟩

theorem diskLift_scheme_comp (P : QPCompactification S) (Q : QPCompactification S')
    (f : P.Xbar_alg ⟶ Q.Xbar_alg) [f.IsOver (Spec (.of ℂ))]
    (a : unitDiskOpen → P.analyticSpace) (ha : P.IsHolomorphic (F := ℂ) a) :
    Q.IsHolomorphic (F := ℂ) (fun z ↦ Q.kappa ((P.kappa.symm (a z)).map f)) := by
  let p := diskLiftExtend (P.kappa.symm ∘ a) diskLiftCenter
  have hb (t : unitDiskOpen) : (P.kappa.symm (a t)).map (𝟙 P.Xbar_alg) = p t.val := by
    rw [show p t.val = P.kappa.symm (a t) from diskLiftExtend_coe _ _ t]
    exact Subtype.ext (Category.comp_id _)
  intro z
  have hW : ∀ᶠ t in 𝓝[≠] z.val, t ∈ (unitDiskOpen : Set ℂ) :=
    (show ∀ᶠ t in 𝓝 z.val, t ∈ unitDiskOpen from
      unitDiskOpen.isOpen.mem_nhds z.property).filter_mono nhdsWithin_le_nhds
  obtain ⟨g, hg, heq⟩ := diskLift_local_model P Q (𝟙 _) f p (diskLift_extend_mdiff P a ha)
    (fun t : unitDiskOpen ↦ P.kappa.symm (a t)) hb z hW
  apply (diskLift_restrict_mdiffAt hg).congr_of_eventuallyEq
  filter_upwards [(continuous_subtype_val.tendsto z).eventually heq] with t ht
  exact (ht t.property).symm

theorem diskLift_extend_open_morphism (P : QPCompactification S) (Q : QPCompactification S')
    {U : Scheme.{0}} [U.Over (Spec (.of ℂ))] (i : U ⟶ P.Xbar_alg)
    [IsOpenImmersion i] [i.IsOver (Spec (.of ℂ))] (f : U ⟶ Q.Xbar_alg)
    [f.IsOver (Spec (.of ℂ))] (a : unitDiskOpen → P.analyticSpace)
    (ha : P.IsHolomorphic (F := ℂ) a) (b : puncturedUnitDiskOpen → QPComplexPoint U)
    (hb : ∀ t : puncturedUnitDiskOpen, (b t).map i = P.kappa.symm (a (puncturedUnitDiskPoint t))) :
    ∃ c : unitDiskOpen → Q.analyticSpace, Q.IsHolomorphic (F := ℂ) c ∧
      ∀ t : puncturedUnitDiskOpen, c (puncturedUnitDiskPoint t) = Q.kappa ((b t).map f) := by
  classical
  let p := diskLiftExtend (P.kappa.symm ∘ a) diskLiftCenter
  have hp : ∀ t : puncturedUnitDiskOpen, (b t).map i = p t.val := by
    intro t
    exact (hb t).trans (diskLiftExtend_coe (P.kappa.symm ∘ a) diskLiftCenter
      (puncturedUnitDiskPoint t)).symm
  have hlocal (z : unitDiskOpen) := diskLift_local_model P Q i f p
    (diskLift_extend_mdiff P a ha) b hp z (diskLift_punctured_eventually z)
  obtain ⟨g, hg, heq⟩ := hlocal diskLiftCenter
  have hmem : g 0 ∈ qpProjectiveZeroLocus Q.equations := by
    have hlim : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      hg.continuousAt.mono_left nhdsWithin_le_nhds
    have hpunct0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ puncturedUnitDiskOpen :=
      diskLift_punctured_eventually diskLiftCenter
    apply Q.zeroLocusClosed.mem_of_tendsto hlim
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hpunct0]
      with t ht htp
    rw [ht htp]
    exact (Q.kappa ((b ⟨t, htp⟩).map f)).property
  let c (z : unitDiskOpen) : Q.analyticSpace :=
    if hz : z.val = 0 then ⟨g 0, hmem⟩ else Q.kappa ((b ⟨z.val, ⟨z.property, hz⟩⟩).map f)
  have hpunct (z : puncturedUnitDiskOpen) : c (puncturedUnitDiskPoint z) = Q.kappa ((b z).map f) :=
    dite_eq_right z.property.2
  refine ⟨c, ?_, hpunct⟩
  intro z
  by_cases hz : z.val = 0
  · have hz' : z = diskLiftCenter := Subtype.ext hz
    subst z
    apply (diskLift_restrict_mdiffAt hg).congr_of_eventuallyEq
    filter_upwards [(continuous_subtype_val.tendsto diskLiftCenter).eventually heq] with t ht
    by_cases htz : t.val = 0
    · change (c t).val = g t.val
      simp only [c, dite_eq_left htz, htz]
    · exact congrArg Subtype.val (hpunct ⟨t.val, ⟨t.property, htz⟩⟩) |>.trans
        (ht ⟨t.property, htz⟩).symm
  · obtain ⟨g', hg', heq'⟩ := hlocal z
    apply (diskLift_restrict_mdiffAt hg').congr_of_eventuallyEq
    have hzne : ∀ᶠ t : unitDiskOpen in 𝓝 z, t.val ≠ (0 : ℂ) :=
      continuous_subtype_val.continuousAt.eventually_ne hz
    filter_upwards [(continuous_subtype_val.tendsto z).eventually heq', hzne] with t ht htz
    exact congrArg Subtype.val (hpunct ⟨t.val, ⟨t.property, htz⟩⟩) |>.trans
      (ht ⟨t.property, htz⟩).symm
end

theorem diskLift_injective_over_open {A B : Scheme.{0}} [A.Over (Spec (.of ℂ))]
    [B.Over (Spec (.of ℂ))] (f : A ⟶ B) [f.IsOver (Spec (.of ℂ))] (V : B.Opens)
    [IsIso (f ∣_ V)] (p q : QPComplexPoint A) (hp : (p.map f).point ∈ V)
    (hq : (q.map f).point ∈ V) (heq : p.map f = q.map f) : p = q := by
  let U := f ⁻¹ᵁ V
  let pp := diskLiftPointFactor U.ι p ⟨⟨p.point, hp⟩, rfl⟩
  let qq := diskLiftPointFactor U.ι q ⟨⟨q.point, hq⟩, rfl⟩
  have hpp : pp.val ≫ U.ι = p.val := congrArg Subtype.val (diskLiftPointFactor_map ..)
  have hqq : qq.val ≫ U.ι = q.val := congrArg Subtype.val (diskLiftPointFactor_map ..)
  have h : pp.val = qq.val := by
    rw [← cancel_mono (f ∣_ V), ← cancel_mono V.ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, hpp, hqq]
    exact congrArg Subtype.val heq
  exact Subtype.ext (by rw [← hpp, ← hqq, h])

/-- A holomorphic disk with punctured image in the open variety has a unique
holomorphic lift through a finite composite of boundary blow-ups. Holomorphicity
for a possibly singular compactification is tested in its ambient projective space. -/
theorem holomorphic_disk_boundary_blowup_lift
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ X] [ConnectedSpace X]
    (S : SmoothQuasiProjectiveStructure E X) (P₁ P : QPCompactification S)
    (μ : P₁.Xbar_alg ⟶ P.Xbar_alg)
    (hμ : P₁.IsBoundaryBlowup P μ)
    (a : unitDiskOpen → P.analyticSpace) (haHol : P.IsHolomorphic (F := ℂ) a)
    (ha : ∀ z : puncturedUnitDiskOpen,
      a (puncturedUnitDiskPoint z) ∈ Set.range P.inclusion) :
    letI := hμ.isOver
    ∃! a₁ : unitDiskOpen → P₁.analyticSpace,
      P₁.IsHolomorphic (F := ℂ) a₁ ∧ P₁.boundaryBlowupAnalyticMap P μ ∘ a₁ = a := by
  classical
  letI := hμ.isOver
  letI := hμ.proper_and_isIso_restrict.2
  choose b hb using ha
  have hb' (z : puncturedUnitDiskOpen) :
      (S.iota (b z)).map P.j = P.kappa.symm (a (puncturedUnitDiskPoint z)) := by
    apply P.kappa.injective
    rw [Equiv.apply_symm_apply]
    exact hb z
  obtain ⟨a₁, ha₁, ha₁punct⟩ := diskLift_extend_open_morphism P P₁ P.j P₁.j a haHol
    (fun z ↦ S.iota (b z)) hb'
  have hlift : P₁.boundaryBlowupAnalyticMap P μ ∘ a₁ = a := by
    apply diskLift_punctured_dense.equalizer
    · exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr (diskLift_scheme_comp P₁ P μ a₁ ha₁).continuous
    · exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr haHol.continuous
    · funext z
      change P₁.boundaryBlowupAnalyticMap P μ (a₁ (puncturedUnitDiskPoint z)) = a (puncturedUnitDiskPoint z)
      rw [ha₁punct z, show P₁.kappa ((S.iota (b z)).map P₁.j) = P₁.inclusion (b z) from rfl,
        hμ.analyticMap_inclusion, hb]
  refine ⟨a₁, ⟨ha₁, hlift⟩, ?_⟩
  rintro other ⟨hother, hproj⟩
  apply diskLift_punctured_dense.equalizer
  · exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr hother.continuous
  · exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr ha₁.continuous
  funext z
  let p := P₁.kappa.symm (other (puncturedUnitDiskPoint z))
  let q := P₁.kappa.symm (a₁ (puncturedUnitDiskPoint z))
  have hp : p.map μ = (S.iota (b z)).map P.j := P.kappa.injective (by
    change (P₁.boundaryBlowupAnalyticMap P μ ∘ other) (puncturedUnitDiskPoint z) = P.inclusion (b z)
    rw [hproj, hb])
  have hq : q.map μ = (S.iota (b z)).map P.j := P.kappa.injective (by
    change (P₁.boundaryBlowupAnalyticMap P μ ∘ a₁) (puncturedUnitDiskPoint z) = P.inclusion (b z)
    rw [hlift, hb])
  have hmem : ((S.iota (b z)).map P.j).point ∈ P.j.opensRange := ⟨(S.iota (b z)).point, rfl⟩
  exact P₁.kappa.symm.injective (diskLift_injective_over_open μ P.j.opensRange p q
    (hp.symm ▸ hmem) (hq.symm ▸ hmem) (hp.trans hq.symm))

/-- An algebraic morphism preserves the property of a punctured holomorphic disk
extending to a projective compactification. The compactifications need not be smooth. -/
theorem algebraic_map_extends_holomorphic_punctured_disk
    {E E' X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [ConnectedSpace X] [TopologicalSpace Y] [ChartedSpace E' Y]
    [IsManifold (modelWithCornersSelf ℂ E') ⊤ Y] [ConnectedSpace Y]
    (qX : SmoothQuasiProjectiveStructure E X) (qY : SmoothQuasiProjectiveStructure E' Y)
    (P : QPCompactification qX)
    (F : X → Y) (hF : IsAlgebraicMap (ComplexAlgebraicModel.ofQuasiProjective qX)
      (ComplexAlgebraicModel.ofQuasiProjective qY) F)
    (b : puncturedUnitDiskOpen → X)
    (hb : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) b)
    (a : unitDiskOpen → P.analyticSpace) (haHol : P.IsHolomorphic (F := ℂ) a)
    (ha : ∀ z : puncturedUnitDiskOpen,
      a (puncturedUnitDiskPoint z) = P.inclusion (b z)) :
    ∃ (Q : QPCompactification qY) (c : unitDiskOpen → Q.analyticSpace),
      Q.IsHolomorphic (F := ℂ) c ∧ ∀ z : puncturedUnitDiskOpen,
        c (puncturedUnitDiskPoint z) = Q.inclusion (F (b z)) := by
  obtain ⟨Q, _, _⟩ := qY.exists_smooth_snc_compactification
  let L := hF.schemeLift
  let morphism : qX.X_alg ⟶ qY.X_alg := L.hom
  let f : qX.X_alg ⟶ Q.Xbar_alg := morphism ≫ Q.j
  have hL : morphism ≫ (qY.X_alg ↘ Spec (.of ℂ)) = (qX.X_alg ↘ Spec (.of ℂ)) :=
    (Scheme.Hom.isOver_iff _).mp L.isOver
  letI : f.IsOver (Spec (.of ℂ)) := (Scheme.Hom.isOver_iff _).mpr (by
    change (morphism ≫ Q.j) ≫ (Q.Xbar_alg ↘ Spec (.of ℂ)) = _
    rw [Category.assoc, (Scheme.Hom.isOver_iff _).mp Q.jOver, hL])
  have hpt (z : puncturedUnitDiskOpen) :
      (qX.iota (b z)).map P.j = P.kappa.symm (a (puncturedUnitDiskPoint z)) := by
    apply P.kappa.injective
    rw [Equiv.apply_symm_apply]
    exact (ha z).symm
  obtain ⟨c, hc, hpunc⟩ := diskLift_extend_open_morphism P Q P.j f a haHol
    (fun z ↦ qX.iota (b z)) hpt
  refine ⟨Q, c, hc, fun z ↦ (hpunc z).trans ?_⟩
  apply congrArg Q.kappa
  apply Subtype.ext
  have hpoint : (qX.iota (b z)).val ≫ morphism = (qY.iota (F (b z))).val :=
    congrArg Subtype.val (L.onPoints (b z))
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun hom ↦ hom ≫ Q.j) hpoint)