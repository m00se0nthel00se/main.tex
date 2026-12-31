-- introtheorem_hr: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_hr_0369ab77) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson

open scoped Manifold ContDiff

/-- The restricted action supplies the freeness instance for the orbit manifold. -/
theorem hrSourceRestrictedFree {g : ℕ} {X : Type} [TopologicalSpace X]
    [MulAction (MappingClassGroup g) X] [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] : IsCancelSMul H X := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun a x ha => ?_
  let b : MulAction.stabilizer H x := ⟨a, ha⟩
  letI : Finite (MulAction.stabilizer H x) := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  obtain ⟨n, hn, hb⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite b)
  have hp : a ^ n = 1 := congrArg Subtype.val hb
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right a) (by simpa using hp)

theorem hrRigGrowIsoBefore {Z : Type} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A B : Z ≃ᵢ Z} (s : DiskSection 1 A) (t : DiskSection 1 B) (i : Z ≃ᵢ Z)
    (h : A = i * B * i⁻¹) (he : ∀ w, s.toFun w = i (t.toFun w))
    (ht : t.HasLogarithmicEnergyGrowth) : s.HasLogarithmicEnergyGrowth := by
  have eq : s.ambient = i ∘ t.ambient := by
    funext w
    unfold DiskSection.ambient
    simp only [Function.comp_apply]
    split <;> exact he _
  obtain ⟨h₁, C, hc⟩ := (DiskSection.hasLogarithmicEnergyGrowth_iff t).mp ht
  obtain ⟨h₂, heq⟩ := pbn_energy_transform h₁ i 0 (U' := diskHalfCylinder 1) (by simp)
  simp only [add_zero] at h₂ heq
  have ce := circleEnergy_eq_of_translationLength_eq A B (h ▸ Metric.translationLength_conj i B)
  apply (DiskSection.hasLogarithmicEnergyGrowth_iff s).mpr
  rw [ce, eq]
  refine ⟨h₂, C, fun r R hr hrr hR => ?_⟩
  have he₂ : ksEnergy 𝓘(ℝ, ℂ) h₂ (diskAnnulusRect r R) = ksEnergy 𝓘(ℝ, ℂ) h₁ (diskAnnulusRect r R) :=
    heq (diskAnnulusRect r R) (diskAnnulusRect r R) rfl (pbn_rect_half (shellAux_f_log_pos (hr.trans hrr) hR).le)
  rw [he₂]
  exact hc r R hr hrr hR

section HrRig
open UniformSpace Bundle
open scoped TauCeti.ComplexManifold
attribute [local instance] hrTeichComplex hrTeichMetricOne hrTeichCompletionCAT hrTeichSimplyConnected
  hrTeichProper hrTeichContinuous hrTeichFree hrTeichLocallyCompact hrTeichComplexAction
  hrTeichQuotientComplex IsometryEquiv.instMulAction
set_option maxHeartbeats 1800000

variable {g : ℕ} [hg : Fact (2 ≤ g)] (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [H.FiniteIndex]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)

abbrev hrRigGrowth (f : X → TeichmullerSpace g) : Prop :=
  ∃ h : IsRhoEquivariant
      (growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x))
      (fun y => Completion.coe' (f y)),
    IsRhoEquivariant.HasLogarithmicEnergyGrowth
      (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) S (hrSemisimpleMonodromy H x S) h

theorem hrRigDeck (a : H) :
    growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) a =
    mcgCompletionAction g a.val := by
  exact congrArg (mcgCompletionAction g) (hrDescentAux_based_deck H x a)

theorem hrRigUnique {u v : X → TeichmullerSpace g}
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hv : ∀ (a : H) y, v (a • y) = a • v y)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (pv : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) v)
    (gu : hrRigGrowth H S x u) (gv : hrRigGrowth H S x v) : u = v := by
  let r := growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩
    ((mcgWPIsometryHom g).comp (hrBasedRepresentation H x))
  have hr (a : H) : r a = mcgWPIsometryHom g a.val :=
    congrArg (mcgWPIsometryHom g) (hrDescentAux_based_deck H x a)
  let U : MulActionHom (⇑r) X (TeichmullerSpace g) := ⟨u, fun a y => by rw [hr]; exact hu a y⟩
  let V : MulActionHom (⇑r) X (TeichmullerSpace g) := ⟨v, fun a y => by rw [hr]; exact hv a y⟩
  have eq : U = V := by
    refine wp_pluriharmonic_eq_of_logarithmic_growth (hrSourceCovering H) S _ ⟨x, rfl⟩
      (hrBasedRepresentation H x) (hrBasedRepresentation_isSufficientlyLarge H x) U V pu pv ?_
    intro w hw
    rcases (Set.mem_insert_iff.mp hw) with h|h
    · subst w; exact gu.choose_spec
    · have h' := Set.mem_singleton_iff.mp h
      subst w; exact gv.choose_spec
  exact congrArg (fun f : MulActionHom (⇑r) X (TeichmullerSpace g) => (f : X → TeichmullerSpace g)) eq

theorem hrRigMax (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x)))) :
    C.IsMaximal (hrBasedRepresentation H x) := by
  intro b δ he
  let e := ((hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩).trans (MulEquiv.inv' H).symm
  apply h b δ
  apply e.injective
  rw [map_one]
  exact Subtype.ext he

theorem hrRigDescentHol {A B D F : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace E A] [ChartedSpace E B] [ChartedSpace F D]
    {p : A → B} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p)
    (hs : Function.Surjective p) {f : B → D}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) (f ∘ p)) : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f := by
  intro y
  obtain ⟨s, ds, eq⟩ := maxproper_local_section hp hs y
  apply ((hf (s y)).comp y ds).congr_of_eventuallyEq
  filter_upwards [eq] with t ht using congrArg f ht.symm

theorem hrRigLiftBihol (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u)
    (e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (GrowthQuotient H X) (hrTeichQuotient H) ⊤)
    (he : ∀ y, e (growthProjection H X y) = hrTeichProjection H (u y)) :
    ∃ d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤, ⇑d = u := by
  have hi : Function.Injective u := by
    intro y z h
    have eq : growthProjection H X y = growthProjection H X z := e.injective ((he y).trans ((congrArg (hrTeichProjection H) h).trans (he z).symm))
    obtain ⟨a, ha⟩ := (hrSourceCovering H).apply_eq_iff_mem_orbit.mp eq
    have h1 : a = 1 := protoAux_smul_cancel (hrTeichCovering H)
      ((hu a z).symm.trans ((congrArg u ha).trans (h.trans (one_smul H (u z)).symm)))
    subst a
    exact ha.symm.trans (one_smul H z)
  have hs : Function.Surjective u := by
    intro t
    obtain ⟨y, hy⟩ := e.surjective (hrTeichProjection H t)
    obtain ⟨z, rfl⟩ := (hrSourceCovering H).toIsQuotientMap.surjective y
    obtain ⟨a, ha⟩ := (hrTeichCovering H).apply_eq_iff_mem_orbit.mp (hy.symm.trans (he z))
    exact ⟨a • z, (hu a z).trans ha⟩
  let d := Equiv.ofBijective u ⟨hi, hs⟩
  refine ⟨⟨d, hd.contMDiff, ?_⟩, rfl⟩
  apply MDifferentiable.contMDiff
  intro t
  obtain ⟨y, rfl⟩ := d.surjective t
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection H X) := TauCeti.isLocalDiffeomorph_quotientMk
  let q := hrTeichProjection H
  let v := e.symm ∘ q
  have dv : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) v :=
    (e.symm.contMDiff.mdifferentiable (by simp)).comp ((hrTeichProjection_localBiholomorphism H).mdifferentiable (by simp))
  obtain ⟨s, ds, heq⟩ := maxproper_local_section hp (hrSourceCovering H).toIsQuotientMap.surjective (v (d y))
  have hq : ∀ᶠ t in 𝓝 (d y), q (u (s (v t))) = q t := by
    filter_upwards [(dv (d y)).continuousAt.eventually heq] with t ht
    exact (he _).symm.trans ((congrArg e ht).trans (e.apply_symm_apply (q t)))
  obtain ⟨a, ha⟩ := (hrTeichCovering H).apply_eq_iff_mem_orbit.mp hq.self_of_nhds.symm
  let f := fun t => a • s (v t)
  have df : MDifferentiableAt 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) f (d y) :=
    ((contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ⊤) a).mdifferentiable (by simp) _).comp _
      (ds.comp _ (dv _))
  have he0 : u (f (d y)) = d y := (hu _ _).trans ha
  obtain ⟨p, hy, hpe⟩ := hrTeichProjection_localBiholomorphism H (d y)
  apply df.congr_of_eventuallyEq
  have hn := p.open_source.mem_nhds hy
  filter_upwards [hn, ((hd _).comp _ df).continuousAt (he0.symm ▸ hn : p.source ∈ 𝓝 (u (f (d y)))), hq] with t ht ht' htq
  apply d.symm_apply_eq.mpr
  apply p.toPartialEquiv.injOn ht ht'
  exact (hpe ht).symm.trans ((htq.symm.trans (((hrTeichCovering H).map_smul a).symm.trans
    (congrArg q (hu _ _).symm))).trans (hpe ht'))

open AlgebraicGeometry CategoryTheory in
theorem hrRigDisk {F Y D W : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y] [ConnectedSpace Y]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [TopologicalSpace W] [ChartedSpace D W] [IsManifold 𝓘(ℂ, D) ⊤ W] [ConnectedSpace W]
    (P : SmoothQuasiProjectiveStructure F Y) (T : SmoothQuasiProjectiveStructure D W)
    (ht : IsBorelHyperbolic T) (m : GrowthQuotient H X → W)
    (ha : IsAlgebraicMap (.ofQuasiProjective S) (.ofQuasiProjective T) m)
    (hi : IsIso ha.schemeLift.hom)
    (k : Y → GrowthQuotient H X) (hk : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, D) (m ∘ k))
    (f : LocalMonodromyDisc 1 → Y) (hf : HasNoEssentialSingularity P f) :
    HasNoEssentialSingularity S (k ∘ f) := by
  obtain ⟨A, -, a, h₁, h₂⟩ := hf
  obtain ⟨B, hB, -⟩ := S.exists_smooth_snc_compactification
  obtain ⟨l, hl, he⟩ := ht.isAlgebraicMap P hk
  let j : S.X_alg ⟶ T.X_alg := ha.schemeLift.hom
  letI : IsIso j := hi
  letI : j.IsOver (Spec (.of ℂ)) := ha.schemeLift.isOver
  letI : (inv j).IsOver (Spec (.of ℂ)) := diskLift_over_of_fac (inv j) j (𝟙 _) (IsIso.inv_hom_id _)
  let b : puncturedUnitDiskOpen → QPComplexPoint P.X_alg := P.iota ∘ f
  have hb : ∀ t : puncturedUnitDiskOpen, (b t).map A.j = A.kappa.symm (a (puncturedUnitDiskPoint t)) := by
    intro t
    rw [show a (puncturedUnitDiskPoint t) = A.inclusion (f t) from h₂ t]
    exact (A.kappa.symm_apply_apply _).symm
  obtain ⟨c, hc, hc'⟩ := diskLift_extend_open_morphism A B A.j (l ≫ inv j ≫ B.j) a h₁ b hb
  refine ⟨B, hB, c, hc, fun t => (hc' t).trans ?_⟩
  apply congrArg B.kappa
  apply Subtype.ext
  have hpt : (S.iota (k (f t))).val ≫ j = (T.iota (m (k (f t)))).val :=
    congrArg Subtype.val (ha.schemeLift_spec _)
  change (P.iota (f t)).val ≫ l ≫ inv j ≫ B.j = (S.iota (k (f t))).val ≫ B.j
  rw [← Category.assoc, he, Function.comp_apply, ← hpt, Category.assoc, IsIso.hom_inv_id_assoc]

theorem hrRigLocalIsom (a : MappingClassGroup g) :
    IsLocalRiemannianIsometry (teichmullerRealModel g) (teichmullerRealModel g)
      (fun t : TeichmullerSpace g => a • t) := by
  constructor
  · exact (wp_smul_contMDiff a).of_le le_top
  · let d : Diffeomorph (teichmullerRealModel g) (teichmullerRealModel g)
        (TeichmullerSpace g) (TeichmullerSpace g) ⊤ :=
      ⟨MulAction.toPerm a, wp_smul_contMDiff a, wp_smul_contMDiff a⁻¹⟩
    intro y
    exact d.isInvertible_mfderiv (by simp)
  · exact wp_smul_preserves_metric a

theorem hrRigNorm {Γ : Type} [Group Γ] (A : Subgroup Γ) [IsMulTorsionFree A]
    (K : Subgroup Γ) (hle : K ≤ A) : IsMulTorsionFree K := by
  constructor
  intro n hn a b hab he
  let i := Subgroup.inclusion hle
  apply Subgroup.inclusion_injective hle
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map i)
    (by rw [← map_pow, ← map_pow, he])

theorem hrRigChosen (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (gu : hrRigGrowth H S x u) :
    ∃ d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤, ⇑d = u := by
  let w := hrPluriharmonicDescent H S x
  have hw : w.lift = u := hrRigUnique H S x w.equivariant hu w.lift_pluriharmonic pu
    ⟨w.completion_equivariant, w.logarithmic_growth⟩ gu
  have comm : ⇑w.map ∘ growthProjection H X = hrTeichProjection H ∘ u := hw ▸ w.commutes
  have hm : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (⇑w.map) := by
    refine hrRigDescentHol (p := growthProjection H X) TauCeti.isLocalDiffeomorph_quotientMk
      Quotient.mk_surjective ?_
    rw [comm]
    exact ((hrTeichProjection_localBiholomorphism H).mdifferentiable (by simp)).comp hd
  obtain ⟨e, he⟩ := hrPluriharmonicDescent_exists_biholomorphism H S x C (hrRigMax H S x C h) dim hm
  exact hrRigLiftBihol H u hu hd e (fun y => (congrFun he _).trans (congrFun comm y))

theorem hrRigPluriComp {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    {u : X → TeichmullerSpace g}
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    {f : Y → X} (hf : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f) :
    IsKahlerPluriharmonicMap (E := F) (F := TeichmullerComplexModel g) (u ∘ f) := by
  refine ⟨pu.1.comp (hf.contMDiff.restrictScalars ℝ), ?_⟩
  exact fun V φ hφ => pu.2 V (f ∘ φ) (hf.comp hφ)

theorem hrRigCompletionEquiv {u : X → TeichmullerSpace g}
    (hu : ∀ (a : H) y, u (a • y) = a • u y) :
    IsRhoEquivariant (growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x))
      (fun y => Completion.coe' (u y)) := by
  intro a y
  simp only [hu, hrRigDeck, mcgCompletionAction_coe, Subgroup.smul_def]

local instance hrRigContract : ContractibleSpace (TeichmullerSpace g) :=
  (teichmuller_contractible g hg.out).some.contractibleSpace

theorem hrRigTranslate (K : Subgroup (MappingClassGroup g)) [IsMulTorsionFree K] [K.FiniteIndex]
    (P : SmoothQuasiProjectiveStructure (TeichmullerComplexModel g) (GrowthQuotient K (TeichmullerSpace g)))
    (z : TeichmullerSpace g) (a : MappingClassGroup g)
    (l : TeichmullerSpace g → X) (dl : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) l)
    (ha : ∀ b : K, a * b.val * a⁻¹ ∈ H)
    (hl : ∀ (b : K) t, l (b • t) = (⟨a * b.val * a⁻¹, ha b⟩ : H) • l t)
    {u : X → TeichmullerSpace g} (hu : ∀ (b : H) y, u (b • y) = b • u y)
    (gu : hrRigGrowth H S x u)
    (hdisk : ∀ (k : GrowthQuotient K (TeichmullerSpace g) → GrowthQuotient H X),
      MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) k →
      ∀ f : LocalMonodromyDisc 1 → GrowthQuotient K (TeichmullerSpace g),
        HasNoEssentialSingularity P f → HasNoEssentialSingularity S (k ∘ f)) :
    let v := fun t => a⁻¹ • u (l t)
    (∀ (b : K) y, v (b • y) = b • v y) ∧ hrRigGrowth K P z v := by
  let v := fun t => a⁻¹ • u (l t)
  let i (b : K) : H := ⟨a * b.val * a⁻¹, ha b⟩
  have hv (b : K) (t : TeichmullerSpace g) : v (b • t) = b • v t := by
    dsimp [v]
    rw [hl, hu]
    simp [Subgroup.smul_def, mul_smul]
  refine ⟨hv, hrRigCompletionEquiv K z hv, ?_⟩
  intro f hf hf' F
  let k : GrowthQuotient K (TeichmullerSpace g) → GrowthQuotient H X :=
    Quotient.map l (by
      rintro _ t ⟨b, rfl⟩
      exact ⟨i b, (hl b t).symm⟩)
  have dk : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) k := by
    refine hrRigDescentHol (hrTeichProjection_localBiholomorphism K) Quotient.mk_surjective ?_
    have dp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection H X) := TauCeti.isLocalDiffeomorph_quotientMk
    exact (dp.mdifferentiable (by simp)).comp dl
  let f' : C(LocalMonodromyDisc 1, GrowthQuotient H X) := ⟨k ∘ f, dk.continuous.comp f.continuous⟩
  let L : PuncturedDiskLift f' :=
    ⟨⟨l ∘ F.toContinuousMap, dl.continuous.comp F.toContinuousMap.continuous⟩,
     funext fun w => congrArg k (congrFun F.projects w)⟩
  letI := growthPuncturedDiscCharts
  have df : IsHolomorphicPuncturedGrowthDisc (E := E) f' := dk.comp hf
  have hlift := gu.choose_spec f' df (hdisk k dk f hf') L
  let b := localMonodromy (hrTeichCovering K) zero_lt_one f F.baseLift
  have hmon : localMonodromy (hrSourceCovering H) zero_lt_one f' L.baseLift = i b := by
    apply (localMonodromy_eq_iff_shift _ _ f' L.baseLift L.toContinuousMap L.projects rfl _).mpr
    intro w
    change l (F.toContinuousMap (localMonodromyShift w)) = i b • l (F.toContinuousMap w)
    have hshift := (localMonodromy_eq_iff_shift (hrTeichCovering K) zero_lt_one f F.baseLift
      F.toContinuousMap F.projects rfl b).mp rfl
    rw [hshift]
    exact hl b _
  refine hrRigGrowIsoBefore _ _ (mcgCompletionAction g a⁻¹) ?_ ?_ hlift
  · rw [hrRigDeck, hrRigDeck, hmon]
    change mcgCompletionAction g b.val = mcgCompletionAction g a⁻¹ *
      mcgCompletionAction g (a * b.val * a⁻¹) * (mcgCompletionAction g a⁻¹)⁻¹
    simp [map_mul, mul_assoc]
  · intro w
    exact (mcgCompletionAction_coe _ _).symm

theorem hrRigExtend (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (hrPluriharmonicDescent H S x).lift)
    (a : MappingClassGroup g) (A : X → X) (dA : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) A)
    (K : Subgroup (MappingClassGroup g)) [IsMulTorsionFree K] [K.FiniteIndex]
    (hle : K ≤ H) (ha : ∀ b : K, a * b.val * a⁻¹ ∈ H)
    (hA : ∀ (b : K) y, A ((Subgroup.inclusion hle b) • y) = (⟨a * b.val * a⁻¹, ha b⟩ : H) • A y) :
    let u := (hrPluriharmonicDescent H S x).lift
    ∀ y, u (A y) = a • u y := by
  let w := hrPluriharmonicDescent H S x
  have gu : hrRigGrowth H S x w.lift := ⟨w.completion_equivariant, w.logarithmic_growth⟩
  obtain ⟨d, he⟩ := hrRigChosen H S x C h dim w.lift w.equivariant hd w.lift_pluriharmonic gu
  have hm : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (⇑w.map) := by
    refine hrRigDescentHol (p := growthProjection H X) TauCeti.isLocalDiffeomorph_quotientMk
      Quotient.mk_surjective ?_
    rw [w.commutes]
    exact ((hrTeichProjection_localBiholomorphism H).mdifferentiable (by simp)).comp hd
  obtain ⟨halg, hiso⟩ := hrPluriharmonicDescent_isAlgebraicIso H S x C (hrRigMax H S x C h) dim hm
  let P := moduliQuasiProjectiveStructure K
  have hdisk (k : GrowthQuotient K (TeichmullerSpace g) → GrowthQuotient H X)
      (hk : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) k)
      (f : LocalMonodromyDisc 1 → GrowthQuotient K (TeichmullerSpace g))
      (hf : HasNoEssentialSingularity P f) : HasNoEssentialSingularity S (k ∘ f) :=
    hrRigDisk H S P (moduliQuasiProjectiveStructure H) (moduliCover_isBorelHyperbolic H)
      w.map halg hiso k (hm.comp hk) f hf
  have hs (b : K) (t : TeichmullerSpace g) : d.symm (b • t) = Subgroup.inclusion hle b • d.symm t := by
    apply d.injective
    change d (d.symm (b • t)) = d _
    rw [d.apply_symm_apply]
    exact (congrArg (fun r : TeichmullerSpace g => b • r) (d.apply_symm_apply t).symm).trans (by
      change (Subgroup.inclusion hle b) • d (d.symm t) = d _
      simpa only [← he] using (w.equivariant (Subgroup.inclusion hle b) (d.symm t)).symm)
  have ds := d.symm.contMDiff.mdifferentiable (by simp)
  obtain ⟨h₁, g₁⟩ := hrRigTranslate H S x K P (d x) 1 d.symm ds
    (fun b => by simp [hle b.property]) (by intro b t; simp only [one_mul, inv_one, mul_one]; exact hs b t) w.equivariant gu hdisk
  obtain ⟨h₂, g₂⟩ := hrRigTranslate H S x K P (d x) a (A ∘ d.symm) (dA.comp ds) ha
    (by intro b t; simp only [Function.comp_apply, hs, hA]) w.equivariant gu hdisk
  have p₁ := wpExist_isKahlerPluriharmonicMap_isometry_comp (E := TeichmullerComplexModel g)
    (F := TeichmullerComplexModel g) (F' := TeichmullerComplexModel g) (hrRigLocalIsom (1 : MappingClassGroup g)⁻¹)
    (hrRigPluriComp w.lift_pluriharmonic ds)
  have p₂ := wpExist_isKahlerPluriharmonicMap_isometry_comp (E := TeichmullerComplexModel g)
    (F := TeichmullerComplexModel g) (F' := TeichmullerComplexModel g) (hrRigLocalIsom a⁻¹)
    (hrRigPluriComp w.lift_pluriharmonic (dA.comp ds))
  have eq := hrRigUnique K P (d x) h₁ h₂ p₁ p₂ g₁ g₂
  intro u y
  have h' := congrFun eq (d y)
  change (1 : MappingClassGroup g)⁻¹ • w.lift (d.symm (d y)) = a⁻¹ • w.lift (A (d.symm (d y))) at h'
  simp only [d.symm_apply_apply, inv_one, one_smul] at h'
  exact (smul_inv_smul a _).symm.trans (congrArg (a • ·) h'.symm)

theorem hrRigHol (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (gu : hrRigGrowth H S x u)
    [MulAction (MappingClassGroup g) X]
    (act : ∀ (a : H) (y : X), a • y = a.val • y)
    (hHol : ∀ a : MappingClassGroup g, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : X => a • y)) :
    ∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤,
      ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y := by
  let w := hrPluriharmonicDescent H S x
  have he : u = w.lift := hrRigUnique H S x hu w.equivariant pu w.lift_pluriharmonic gu
    ⟨w.completion_equivariant, w.logarithmic_growth⟩
  subst u
  obtain ⟨e, he⟩ := hrRigChosen H S x C h dim w.lift hu hd pu gu
  refine ⟨e, fun a y => ?_⟩
  rw [he]
  let K := H.normalCore
  have hle : K ≤ H := H.normalCore_le
  letI : IsMulTorsionFree K := hrRigNorm H K hle
  letI : K.FiniteIndex := H.finiteIndex_normalCore
  have ha (b : K) : a * b.val * a⁻¹ ∈ H := hle (Subgroup.Normal.conj_mem _ b.property a)
  refine hrRigExtend H S x C h dim hd a _ (hHol a) K hle ha ?_ y
  intro b t
  rw [act, act]
  simp [mul_smul]

theorem hrRigReflect {U V : TopologicalSpace.Opens ℂ} (f : U → V)
    (hf : ∀ z, (f z).val = star z.val) : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f := by
  let c := Complex.conjCLE
  have he : (Subtype.val : V → ℂ) ∘ f = c ∘ (Subtype.val : U → ℂ) := funext hf
  have hd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
    intro z
    apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
    rw [he]
    exact (c.contDiff.contMDiff.comp contMDiff_subtype_val) z
  have de (z : U) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ) = c.toContinuousLinearMap := by
    have eq := congrArg (β := ℂ →L[ℝ] ℂ) (fun r : U → ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z : ℂ →L[ℝ] ℂ)) he
    have dv := (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := 1) (U := V)).mdifferentiable one_ne_zero
    have du := (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := 1) (U := U)).mdifferentiable one_ne_zero
    rw [mfderiv_comp z (dv _) (hd.mdifferentiable (by simp) _),
        mfderiv_comp z (c.differentiable.mdifferentiable _) (du _)] at eq
    simp [mfderiv_eq_fderiv, c.hasFDerivAt.fderiv] at eq
    exact eq
  refine ⟨hd, ?_, ?_⟩
  · intro z
    exact ⟨c, (de z).symm⟩
  · intro z v w
    change inner ℝ ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ) v)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ) w) = inner ℝ (v : ℂ) (w : ℂ)
    rw [de]
    exact Complex.conjLIE.inner_map_map _ _

theorem hrRigReflectMap {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]
    (u : Y → X) (hu : Complex.IsAntiholomorphic E Y E X u)
    {U V : TopologicalSpace.Opens ℂ} (f : V → U) (hf : ∀ z, (f z).val = star z.val)
    (φ : U → Y) (hφ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (u ∘ φ ∘ f) := by
  intro z
  classical
  let p : ℂ → Y := fun t => if h : t ∈ U then φ ⟨t, h⟩ else φ (f z)
  have ep (t : U) : p t.val = φ t := by simp [p]
  have dp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) p (star z.val) := by
    rw [← hf]
    let r : ℂ → U := fun t => if h : t ∈ U then ⟨t,h⟩ else f z
    have dr : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) r (f z).val := by
      suffices hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ r (f z).val from hh.mdifferentiableAt (by simp)
      apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds (f z).property] with t ht
      change t ∈ U at ht
      simp [r, ht]
    have eq : p = φ ∘ r := by funext t; simp [p,r]; split <;> rfl
    rw [eq]
    exact (hφ _).comp _ dr
  have hh := maxproper_antiholo_comp (z := z.val) (φ := p) (hu _) dp
  have e : u ∘ φ ∘ f = (fun t : ℂ => u (p (star t))) ∘ (Subtype.val : V → ℂ) := by
    funext t
    simp only [Function.comp_apply, ← hf t, ep]
  rw [e]
  exact hh.comp z ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1)).mdifferentiableAt one_ne_zero)

theorem hrRigPluriAnti {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ⊤ Y]
    {v : X → TeichmullerSpace g}
    (pv : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) v)
    (u : Y → X) (hu : Complex.IsAntiholomorphic E Y E X u)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (v ∘ u)) :
    IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (v ∘ u) := by
  refine ⟨hd.contMDiff.restrictScalars ℝ, ?_⟩
  intro U φ hφ
  let V : TopologicalSpace.Opens ℂ := ⟨star ⁻¹' (U : Set ℂ), U.isOpen.preimage continuous_star⟩
  let f : V → U := fun z => ⟨star z.val, z.property⟩
  let r : U → V := fun z => ⟨star z.val, show star (star z.val) ∈ U by rw [star_star]; exact z.property⟩
  have hrf : f ∘ r = id := funext fun z => Subtype.ext (star_star z.val)
  have hdf := hrRigReflectMap u hu f (fun _ => rfl) φ hφ
  have hh := pv.2 V (u ∘ φ ∘ f) hdf
  have hr := hrRigReflect r (fun _ => rfl)
  have he : ((v ∘ u) ∘ φ) = (v ∘ (u ∘ φ ∘ f)) ∘ r := by simp only [Function.comp_assoc, hrf, Function.comp_id]
  rw [he]
  constructor
  · exact hh.1.comp (hr.contMDiff.of_le cw_two_le)
  · intro t
    exact (hrDescentAux_tensionField_precomp hr (hh.1 (r t))).trans (hh.2 (r t))

theorem hrRigAnti (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) u)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (gu : hrRigGrowth H S x u)
    [MulAction (MappingClassGroup g) X]
    (act : ∀ (a : H) (y : X), a • y = a.val • y)
    (hHol : ∀ a : MappingClassGroup g, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : X => a • y)) :
    ∃ e : X ≃ₜ TeichmullerSpace g,
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) (⇑e) ∧
        Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E X (⇑e.symm) ∧
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y := by
  let c := conjugateComplexStructure E X
  have hd' := (mdifferentiable_conjugate_source_iff (E := E) (F := TeichmullerComplexModel g) u).mpr hd
  have hb := conjugate_source_biholomorph_is_anti (E := E) (M := X)
    (F := TeichmullerComplexModel g) (N := TeichmullerSpace g)
  have hc := conjugate_deck_action (G := H) (E := E) (X := X)
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ (MappingClassGroup g) X := ⟨fun a => (hHol a).contMDiff⟩
  have hc' := conjugate_deck_action (G := MappingClassGroup g) (E := E) (X := X)
  have hdata := conjugate_source_maximality_and_growth S C x (hrCompletionRepresentation H x) (hrSemisimpleMonodromy H x S)
  let old := (inferInstance : ChartedSpace E X)
  have hm' := c.isManifold
  have hr : @Complex.IsAntiholomorphic E X E X _ _ _ c.chartedSpace _ _ _ old id := by
    have hi := @conjugate_source_biholomorph_is_anti E E X X _ _ _ _ _ _ _ old inferInstance _ c.chartedSpace hm'
    letI := c.chartedSpace
    exact (hi (Diffeomorph.refl 𝓘(ℂ, E) X ⊤)).2
  have pu' := @hrRigPluriAnti g hg E X _ _ _ _ old inferInstance _ _ _ X _ c.chartedSpace hm' u pu id hr hd'
  letI : ChartedSpace E X := c.chartedSpace
  letI : IsManifold 𝓘(ℂ, E) ⊤ X := hm'
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := hc
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ (MappingClassGroup g) X := hc'
  obtain ⟨Sb, Cb, _, _, _, hm, hs, hh⟩ := hdata.2
  obtain ⟨e, he⟩ := hrRigHol H Sb x Cb (hm.mpr h) dim u hu hd' pu'
    ⟨gu.choose, (hh _ gu.choose).mpr gu.choose_spec⟩ act (fun a =>
      (contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ⊤) a).mdifferentiable (by simp))
  exact ⟨e.toHomeomorph, (hb e).1, (hb e).2, he⟩

end HrRig

/-- A maximal smooth quasiprojective quotient of the contractible Kähler source, in
complex dimension at least that of Teichmüller space, gives equivariant rigidity. -/
theorem hauptRigidity {g : ℕ} (hg : 2 ≤ g)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [ContractibleSpace X] [MulAction (MappingClassGroup g) X]
    [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (hHol : ∀ a : MappingClassGroup g,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : X => a • x))
    (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H]
    (hKahler : letI := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ⊤ X)
      ∃ form : SmoothTwoForm 𝓘(ℝ, E) X,
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E) :
    letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun a => (hHol a.val).contMDiff⟩
    letI : ContinuousConstSMul H X := ⟨fun a => (hHol a.val).continuous⟩
    letI : IsCancelSMul H X := hrSourceRestrictedFree H
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    letI : IsManifold 𝓘(ℂ, E) ⊤ (GrowthQuotient H X) := TauCeti.instIsManifoldQuotient
    ∀ (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X))
      (C : QPCompactification S) (x : X),
      C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))) →
      letI := teichmullerChartedSpace g hg
      letI := teichmullerIsManifold g hg
      (∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤,
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) ∨
      (∃ e : X ≃ₜ TeichmullerSpace g,
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) (⇑e) ∧
        Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E X (⇑e.symm) ∧
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) := by
  letI : Fact (2 ≤ g) := ⟨hg⟩
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun a => (hHol a.val).contMDiff⟩
  letI : ContinuousConstSMul H X := ⟨fun a => (hHol a.val).continuous⟩
  letI : IsCancelSMul H X := hrSourceRestrictedFree H
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  letI := teichmullerIsManifold g hg
  letI := hrTeichMetricOne (g := g)
  letI := wpCompletion_isCATZeroSpace g
  intro S C x hmax
  let w := hrPluriharmonicDescent H S x
  have hw : hrRigGrowth H S x w.lift := ⟨w.completion_equivariant, w.logarithmic_growth⟩
  rcases (hrPluriharmonicDescent_holomorphic_or_antiholomorphic H S x).2 with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl (hrRigHol H S x C hmax hDim w.lift w.equivariant h w.lift_pluriharmonic hw
      (fun _ _ => rfl) hHol)
  · exact Or.inr (hrRigAnti H S x C hmax hDim w.lift w.equivariant h w.lift_pluriharmonic hw
      (fun _ _ => rfl) hHol)

/-


#check IsLocalDiffeomorph.toDiffeomorph
#check IsLocalDiffeomorph.toDiffeomorphOfBijective
#check IsLocalDiffeomorph.of_comp
#check IsLocalDiffeomorph.comp
#check IsLocalDiffeomorph.mdifferentiable_iff
#check IsLocalDiffeomorph.contMDiff_iff
#check IsLocalDiffeomorph.contMDiff_iff_of_comp
#check IsLocalDiffeomorph.mdifferentiable_iff_of_comp
#check IsLocalDiffeomorphAt
#check Diffeomorph.isLocalDiffeomorph
#print IsLocalRiemannianIsometry
#check hrDescentAux_tensionField_precomp
#check hrDescentAux_based_deck
#check Subgroup.normalCore
#check Subgroup.normalCore_le
#check Subgroup.finiteIndex_normalCore
#check Subgroup.isMulTorsionFree_of_le
#check IsMulTorsionFree.of_injective
#check Metric.translationLength_conj
#check Metric.translationLength_conjugate
#check hrTeichComplex
#check hrTeichMetricOne
#check hrTeichSimplyConnected
#check hrTeichProper
#check hrTeichFree
#check hrTeichComplexAction
#check hrSourceCovering
#check hrTeichProjection_localBiholomorphism

theorem hrRigGrowIso {Z : Type} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A B : Z ≃ᵢ Z} (s : DiskSection 1 A) (t : DiskSection 1 B) (i : Z ≃ᵢ Z)
    (h : A = i * B * i⁻¹) (he : ∀ w, s.toFun w = i (t.toFun w))
    (ht : t.HasLogarithmicEnergyGrowth) : s.HasLogarithmicEnergyGrowth := by
  have eq : s.ambient = i ∘ t.ambient := by
    funext w
    unfold DiskSection.ambient
    simp only [Function.comp_apply]
    split <;> exact he _
  obtain ⟨h₁, C, hc⟩ := (DiskSection.hasLogarithmicEnergyGrowth_iff t).mp ht
  obtain ⟨h₂, heq⟩ := pbn_energy_transform h₁ i 0 (U' := diskHalfCylinder 1) (by simp)
  simp only [add_zero] at h₂ heq
  have ce := circleEnergy_eq_of_translationLength_eq A B (h ▸ Metric.translationLength_conj i B)
  apply (DiskSection.hasLogarithmicEnergyGrowth_iff s).mpr
  rw [ce, eq]
  refine ⟨h₂, C, fun r R hr hrr hR => ?_⟩
  have he₂ : ksEnergy 𝓘(ℝ, ℂ) h₂ (diskAnnulusRect r R) = ksEnergy 𝓘(ℝ, ℂ) h₁ (diskAnnulusRect r R) :=
    heq (diskAnnulusRect r R) (diskAnnulusRect r R) rfl (pbn_rect_half (shellAux_f_log_pos (hr.trans hrr) hR).le)
  rw [he₂]
  exact hc r R hr hrr hR

-/