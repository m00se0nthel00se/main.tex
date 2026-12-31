-- fact_disk_germ_comparison: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_disk_germ_comparison_9bb95994) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter ComplexAnalyticSpace
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
open scoped Manifold ContDiff

/-- The convergent series ring at the centre of a complex disk. -/
abbrev DiskConvergentRing := TauCeti.analyticGerms ℂ (0 : ℂ)

noncomputable abbrev diskConvergentSpec : Scheme := Spec (CommRingCat.of DiskConvergentRing)

noncomputable instance diskConvergentSpecOver : diskConvergentSpec.Over (Spec (.of ℂ)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ DiskConvergentRing))⟩

/-- Analytification represents maps of locally ringed spaces over `Spec ℂ`. -/
theorem disk_analytification_universal (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] :
    IsUniversalAnalytification V (analytifyScheme V) (analytifySchemeι V) := by
  sorry

/-- Analytification preserves identities and composition. -/
theorem disk_analytification_functorial {U V W : Scheme.{0}} [U.Over (Spec (.of ℂ))]
    [V.Over (Spec (.of ℂ))] [W.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (U ↘ Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (W ↘ Spec (.of ℂ))]
    (f : U ⟶ V) (g : V ⟶ W) [f.IsOver (Spec (.of ℂ))] [g.IsOver (Spec (.of ℂ))] :
    analytifySchemeMap (𝟙 V) = 𝟙 (analytifyScheme V) ∧
      analytifySchemeMap (f ≫ g) = analytifySchemeMap f ≫ analytifySchemeMap g := by
  sorry

/-- An affine polynomial presentation analytifies to the analytic zero locus with its
quotient sheaf, formed using the equations themselves, not their radical. -/
theorem disk_analytification_affine {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ)
    (hQ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range p)))))) :
    let Q := Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range p)))
    letI : Q.Over (Spec (.of ℂ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ _))⟩
    letI : LocallyOfFiniteType (Q ↘ Spec (.of ℂ)) := hQ
    ∃ e : (LocalModelSpace.ofMvPolynomials p).toComplexAnalyticSpace ≅ analytifyScheme Q,
      e.hom.toLRSHom ≫ analytifySchemeι Q = LocalModelSpace.toSpecQuotient p := by
  sorry

/-- A principal open analytifies to the locus where the pullback of its defining
section has nonzero value. -/
theorem disk_analytification_basicOpen (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] (U : V.Opens) (h : Γ(V, U))
    (z : analytifyScheme V) (hz : (analytifySchemeι V).base z ∈ U) :
    (analytifySchemeι V).base z ∈ V.basicOpen h ↔
      (analytifyScheme V).evalAt ((Opens.map (analytifySchemeι V).base).obj U) z hz
        ((analytifySchemeι V).c.app (Opposite.op U) h) ≠ 0 := by
  sorry

/-- A representative of a holomorphic germ, defined on a positive-radius subdisk. -/
def HolomorphicDiskRepresentative (Y : ComplexAnalyticSpace) :=
  Σ r : {r : ℝ // 0 < r ∧ r ≤ 1}, curveGermDiskSpace r.1 ⟶ Y

noncomputable def HolomorphicDiskRepresentative.center {Y : ComplexAnalyticSpace}
    (a : HolomorphicDiskRepresentative Y) : curveGermDiskSpace a.1.1 :=
  curveGermDiskCenter a.1.2.1

/-- Extension by the centre value outside the representative disk; only its germ is used. -/
noncomputable def HolomorphicDiskRepresentative.eval {Y : ComplexAnalyticSpace}
    (a : HolomorphicDiskRepresentative Y) (z : ℂ) : Y := by
  classical
  exact if h : z ∈ curveGermDisk a.1.1 then a.2.toLRSHom.base ⟨z, h⟩
    else a.2.toLRSHom.base a.center

/-- Extend a scalar section by zero away from its open domain before taking its germ. -/
noncomputable def diskSectionFunction {r : ℝ} (U : Opens (curveGermDiskSpace r).carrier)
    (s : (curveGermDiskSpace r).presheaf.obj (Opposite.op U)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ curveGermDisk r then
    if hzU : (⟨z, hz⟩ : curveGermDiskSpace r) ∈ U then
      (curveGermDiskSpace r).evalAt U ⟨z, hz⟩ hzU s else 0 else 0

/-- The canonical identification of the analytic stalk of a disk with scalar analytic germs,
characterized on sections by their germs as functions. -/
structure DiskStalkComparison (r : ℝ) (hr : 0 < r) where
  iso : (curveGermDiskSpace r).presheaf.stalk (curveGermDiskCenter hr) ≃+* DiskConvergentRing
  onSections (U : Opens (curveGermDiskSpace r).carrier)
      (hU : curveGermDiskCenter hr ∈ U)
      (s : (curveGermDiskSpace r).presheaf.obj (Opposite.op U)) :
    (iso ((curveGermDiskSpace r).presheaf.germ U (curveGermDiskCenter hr) hU s) :
      Germ (𝓝 (0 : ℂ)) ℂ) = (diskSectionFunction U s : Germ (𝓝 (0 : ℂ)) ℂ)

theorem disk_stalk_comparison (r : ℝ) (hr : 0 < r) : Nonempty (DiskStalkComparison r hr) := by
  sorry

/-- The scheme arc induced by pulling the algebraic stalk back to the disk centre. -/
noncomputable def HolomorphicDiskRepresentative.schemeArc (V : Scheme.{0})
    [V.Over (Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    (a : HolomorphicDiskRepresentative (analytifyScheme V))
    (e : DiskStalkComparison a.1.1 a.1.2.1) : diskConvergentSpec ⟶ V :=
  let f := a.2.toLRSHom ≫ analytifySchemeι V
  Spec.map (f.stalkMap a.center ≫ CommRingCat.ofHom e.iso.toRingHom) ≫
    V.fromSpecStalk (f.base a.center)

/-- The map on representatives is over ℂ. -/
theorem disk_germ_comparison_over (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    (a : HolomorphicDiskRepresentative (analytifyScheme V))
    (e : DiskStalkComparison a.1.1 a.1.2.1) :
    (a.schemeArc V e).IsOver (Spec (.of ℂ)) := by
  sorry

/-- On disk representatives, equality of scheme arcs is precisely agreement as germs. -/
theorem disk_germ_comparison_injective (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    (a b : HolomorphicDiskRepresentative (analytifyScheme V))
    (ea : DiskStalkComparison a.1.1 a.1.2.1) (eb : DiskStalkComparison b.1.1 b.1.2.1) :
    a.schemeArc V ea = b.schemeArc V eb ↔ a.eval =ᶠ[𝓝 (0 : ℂ)] b.eval := by
  sorry

/-- Disk germs identify representatives when their underlying maps agree near zero.
The stalk certificate is auxiliary and is ignored by the relation. -/
def holomorphicDiskSetoid (Y : ComplexAnalyticSpace) :
    Setoid (Σ a : HolomorphicDiskRepresentative Y, DiskStalkComparison a.1.1 a.1.2.1) where
  r a b := a.1.eval =ᶠ[𝓝 (0 : ℂ)] b.1.eval
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev HolomorphicDiskGerm (Y : ComplexAnalyticSpace) := Quotient (holomorphicDiskSetoid Y)

/-- The canonical comparison map, descended to the quotient of disk representatives. -/
noncomputable def diskGermToArc (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] :
    HolomorphicDiskGerm (analytifyScheme V) →
      {f : diskConvergentSpec ⟶ V // f.IsOver (Spec (.of ℂ))} :=
  Quotient.lift (fun a => ⟨a.1.schemeArc V a.2, disk_germ_comparison_over V a.1 a.2⟩)
    (fun a b h => Subtype.ext ((disk_germ_comparison_injective V a.1 b.1 a.2 b.2).2 h))

/-- Holomorphic germs at the centre of the disk correspond bijectively to convergent scheme arcs. -/
theorem disk_germ_comparison (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [QuasiCompact (V ↘ Spec (.of ℂ))] :
    Function.Bijective (diskGermToArc V) := by
  sorry

/-- In a polynomial presentation of an affine chart, the convergent coordinate germs
are the images of the polynomial variables and satisfy the defining equations. -/
theorem disk_germ_comparison_affine (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ))
    (hQ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)))))
    (a : let Q := Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ I))
         letI : Q.Over (Spec (.of ℂ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ _))⟩
         letI : LocallyOfFiniteType (Q ↘ Spec (.of ℂ)) := hQ
         HolomorphicDiskRepresentative (analytifyScheme Q))
    (e : DiskStalkComparison a.1.1 a.1.2.1) :
    let R := CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ I)
    let Q := Spec R
    letI : Q.Over (Spec (.of ℂ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ _))⟩
    letI : LocallyOfFiniteType (Q ↘ Spec (.of ℂ)) := hQ
    let f := a.2.toLRSHom ≫ analytifySchemeι Q
    let q := f.base a.center
    let x := fun i : Fin n => (Scheme.ΓSpecIso R).inv (Ideal.Quotient.mk I (MvPolynomial.X i))
    let g := fun i => e.iso (f.stalkMap a.center (Q.presheaf.germ ⊤ q (Opens.mem_top q) (x i)))
    (∀ p ∈ I, MvPolynomial.aeval g p = 0) ∧
      ∀ i, ((a.schemeArc Q e).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of DiskConvergentRing)).hom) (x i) = g i := by
  sorry

/-- The comparison commutes with postcomposition by a morphism of complex schemes. -/
theorem disk_germ_comparison_comp {V W : Scheme.{0}} [V.Over (Spec (.of ℂ))]
    [W.Over (Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (W ↘ Spec (.of ℂ))] (f : V ⟶ W) [f.IsOver (Spec (.of ℂ))]
    (a : HolomorphicDiskRepresentative (analytifyScheme V))
    (e : DiskStalkComparison a.1.1 a.1.2.1) :
    (HolomorphicDiskRepresentative.schemeArc W ⟨a.1, a.2 ≫ analytifySchemeMap f⟩ e) =
      a.schemeArc V e ≫ f := by
  sorry

/-- The punctured germ lies in an open subvariety exactly when the generic point does. -/
theorem disk_germ_comparison_punctured (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] (U : V.Opens)
    (a : HolomorphicDiskRepresentative (analytifyScheme V))
    (e : DiskStalkComparison a.1.1 a.1.2.1) :
    (∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), (analytifySchemeι V).base (a.eval z) ∈ U) ↔
      (a.schemeArc V e).toLRSHom.base (genericPoint diskConvergentSpec) ∈ U := by
  sorry

/-- The Taylor homomorphism gives the map from the formal disk to the convergent disk. -/
noncomputable def diskTaylorSpecMap : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ diskConvergentSpec :=
  Spec.map (CommRingCat.ofHom (TauCeti.analyticGerms.taylorSeriesAlgHom (0 : ℂ)).toRingHom)

/-- Formalization of a holomorphic germ by Taylor expansion of its algebraic stalk pullback. -/
noncomputable def HolomorphicDiskRepresentative.formalArc (V : Scheme.{0})
    [V.Over (Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    (a : HolomorphicDiskRepresentative (analytifyScheme V))
    (e : DiskStalkComparison a.1.1 a.1.2.1) : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ V :=
  let f := a.2.toLRSHom ≫ analytifySchemeι V
  Spec.map (f.stalkMap a.center ≫ CommRingCat.ofHom
    ((TauCeti.analyticGerms.taylorSeriesAlgHom (0 : ℂ)).toRingHom.comp e.iso.toRingHom)) ≫
      V.fromSpecStalk (f.base a.center)

theorem disk_germ_comparison_formal (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    (a : HolomorphicDiskRepresentative (analytifyScheme V))
    (e : DiskStalkComparison a.1.1 a.1.2.1) :
    diskTaylorSpecMap ≫ a.schemeArc V e = a.formalArc V e := by
  sorry

/-- Inverting the coordinate on the convergent disk gives its meromorphic fraction field. -/
theorem disk_convergent_isFractionRing :
    IsFractionRing DiskConvergentRing (Localization.Away (TauCeti.analyticGerms.uniformizer (0 : ℂ))) := by
  sorry

/-- A closed projective embedding with the same complex-point comparison convention
as `QPCompactification`. The equations present the reduced image for the complex
point carrier; the scheme itself need not be reduced. -/
structure DiskProjectiveTarget where
  V : Scheme.{0}
  [overComplex : V.Over (Spec (.of ℂ))]
  N : ℕ
  embedding : V ⟶ projectiveSpace ℂ N
  [embeddingOver : embedding.IsOver (Spec (.of ℂ))]
  [embeddingClosed : IsClosedImmersion embedding]
  equationCount : ℕ
  equations : Fin equationCount → MvPolynomial (Fin (N + 1)) ℂ
  equationDegrees : Fin equationCount → ℕ
  equations_homogeneous : ∀ j, (equations j).IsHomogeneous (equationDegrees j)
  equations_generate : Ideal.span (Set.range equations) = qpEmbeddingIdeal embedding
  kappa : QPComplexPoint V ≃ qpProjectiveZeroLocus equations
  kappa_coordinates : ∀ (q : QPComplexPoint V) (v : Fin (N + 1) → ℂ)
    (hv : v ≠ 0), Projectivization.mk ℂ v hv = (kappa q).val →
    ∀ (d : ℕ) (f : MvPolynomial (Fin (N + 1)) ℂ), f.IsHomogeneous d →
      (f ∈ qpProjectivePointIdeal (embedding q.point) ↔ MvPolynomial.eval v f = 0)

attribute [instance] DiskProjectiveTarget.overComplex DiskProjectiveTarget.embeddingOver
  DiskProjectiveTarget.embeddingClosed

noncomputable def QPCompactification.diskProjectiveTarget
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S) :
    DiskProjectiveTarget where
  V := C.Xbar_alg
  overComplex := C.overComplex
  N := C.N
  embedding := C.embedding
  equationCount := C.equationCount
  equations := C.equations
  equationDegrees := C.equationDegrees
  equations_homogeneous := C.equations_homogeneous
  equations_generate := C.equations_generate
  kappa := C.kappa
  kappa_coordinates := C.kappa_coordinates

abbrev DiskProjectiveTarget.complexPoints (P : DiskProjectiveTarget) :=
  qpProjectiveZeroLocus P.equations

/-- The underlying space of the scheme-theoretic analytification is the prescribed
projective zero locus, with its identification of complex points. -/
theorem disk_analytification_projective_points (P : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))] :
    ∃ e : (analytifyScheme P.V : Type) ≃ₜ P.complexPoints,
      ∀ z : analytifyScheme P.V,
        (P.kappa.symm (e z)).point = (analytifySchemeι P.V).base z := by
  sorry

/-- A holomorphic representative in the projective zero locus, extended arbitrarily
outside a sufficiently small subdisk. -/
def DiskProjectiveTarget.IsHolomorphicRepresentative (P : DiskProjectiveTarget)
    (a : ℂ → P.complexPoints) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    MDifferentiableOn (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin P.N → ℂ)) (fun z => (a z).val) (Metric.ball 0 r)

abbrev ProjectiveDiskGerm (P : DiskProjectiveTarget) :=
  {a : Germ (𝓝 (0 : ℂ)) P.complexPoints //
    ∃ b : ℂ → P.complexPoints, P.IsHolomorphicRepresentative b ∧ a = (b : Germ (𝓝 (0 : ℂ)) P.complexPoints)}

abbrev DiskProjectiveTarget.Arc (P : DiskProjectiveTarget) :=
  {f : diskConvergentSpec ⟶ P.V // f.IsOver (Spec (.of ℂ))}

/-- Matching via the algebraic stalk pullback and the prescribed projective point comparison. -/
def DiskProjectiveTarget.Matches (P : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))]
    (a : ℂ → P.complexPoints) (f : P.Arc) : Prop :=
  ∃ (b : HolomorphicDiskRepresentative (analytifyScheme P.V))
    (e : DiskStalkComparison b.1.1 b.1.2.1),
    b.schemeArc P.V e = f.val ∧
    (∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      (P.kappa.symm (a z)).point = (analytifySchemeι P.V).base (b.eval z))

/-- The graph of the comparison is a bijection between projective holomorphic germs and arcs. -/
theorem disk_germ_comparison_projective (P : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))] :
    (∀ a : ℂ → P.complexPoints, P.IsHolomorphicRepresentative a →
      ∃! f : P.Arc, P.Matches a f) ∧
    (∀ f : P.Arc, ∃! g : ProjectiveDiskGerm P,
      ∃ a : ℂ → P.complexPoints, g.val = (a : Germ (𝓝 (0 : ℂ)) P.complexPoints) ∧ P.Matches a f) := by
  sorry

/-- The complex point at the closed end of a convergent arc is its centre value. -/
theorem disk_germ_comparison_center (P : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))]
    (a : ℂ → P.complexPoints) (f : P.Arc) (h : P.Matches a f) :
    ∃ q : QPComplexPoint P.V,
      q.point = f.val (IsLocalRing.closedPoint DiskConvergentRing) ∧ P.kappa q = a 0 := by
  sorry

/-- Postcomposition is the pointwise map transported by the two projective comparisons. -/
theorem disk_germ_comparison_projective_comp (P Q : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Q.V ↘ Spec (.of ℂ))]
    (F : P.V ⟶ Q.V) [F.IsOver (Spec (.of ℂ))]
    (a : ℂ → P.complexPoints) (ha : P.IsHolomorphicRepresentative a)
    (f : P.Arc) (h : P.Matches a f) :
    letI : f.val.IsOver (Spec (.of ℂ)) := f.property
    let b := fun z => Q.kappa ((P.kappa.symm (a z)).map F)
    Q.IsHolomorphicRepresentative b ∧ Q.Matches b ⟨f.val ≫ F, inferInstance⟩ := by
  sorry

/-- Eventual membership on the punctured disk, expressed in the given projective zero locus. -/
theorem disk_germ_comparison_projective_punctured (P : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))] (U : P.V.Opens)
    (a : ℂ → P.complexPoints) (f : P.Arc) (h : P.Matches a f) :
    (∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), (P.kappa.symm (a z)).point ∈ U) ↔
      f.val (genericPoint diskConvergentSpec) ∈ U := by
  sorry

/-- Taylor expansion of a matching projective germ gives the base-changed arc. -/
theorem disk_germ_comparison_projective_formal (P : DiskProjectiveTarget)
    [LocallyOfFiniteType (P.V ↘ Spec (.of ℂ))]
    (a : ℂ → P.complexPoints) (f : P.Arc)
    (b : HolomorphicDiskRepresentative (analytifyScheme P.V))
    (e : DiskStalkComparison b.1.1 b.1.2.1)
    (hf : b.schemeArc P.V e = f.val)
    (hb : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      (P.kappa.symm (a z)).point = (analytifySchemeι P.V).base (b.eval z)) :
    b.formalArc P.V e = diskTaylorSpecMap ≫ f.val := by
  sorry