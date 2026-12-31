-- lemma_prose_1bbe43ac30: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_1bbe43ac30_69fee7b1) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Function MulAction MulOpposite TauCeti Bundle WeilPetersson UniformSpace AlgebraicGeometry Topology
open scoped Manifold ContDiff Bundle

/-- The inclusion of the analytic point set, with its subtype topology. -/
def subvarietyInclusion {M : Type*} [TopologicalSpace M] (Y : Set M) : C(Y, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The restricted monodromy in the left deck-action convention. -/
def subvarietyRepresentation {G H Z : Type*} [Group G] [Group H] [PseudoEMetricSpace Z]
    (ρ : H →* (Z ≃ᵢ Z)) (φ : G →* H) : G →* (Z ≃ᵢ Z) := ρ.comp φ

/-- Restrict the isometry evaluation action along the monodromy. -/
@[instance_reducible]
def pullbackCoverRepresentationAction {H Z : Type*} [Group H] [PseudoEMetricSpace Z]
    (ρ : H →* (Z ≃ᵢ Z)) : MulAction H Z := MulAction.compHom Z ρ

/-- The fibre coordinate of a frame map over the given base map. -/
def pullbackCoverFrameMap {Y M G H : Type*} {P : M → Type*} {Q : Y → Type*}
    (i : Y → M) (L : TotalSpace G Q → TotalSpace H P)
    (hL : ∀ z, (L z).proj = i z.proj) (y : Y) (a : Q y) : P (i y) :=
  hL ⟨y, a⟩ ▸ (L ⟨y, a⟩).2

/-- Translation by `a : G` on the quotient of `U` by the kernel of `φ`. -/
def subvarietyKerTranslate {G H U : Type*} [Group G] [Group H] [MulAction G U]
    (φ : G →* H) (a : G) :
    orbitRel.Quotient φ.ker U → orbitRel.Quotient φ.ker U :=
  Quotient.map' (fun x => a • x) (by
    rintro x y ⟨⟨n, hn⟩, rfl⟩
    refine ⟨⟨a * n * a⁻¹, ?_⟩, ?_⟩
    · exact (MonoidHom.normal_ker φ).conj_mem n hn a
    · simp [Subgroup.smul_def, mul_smul])

theorem subvarietyKerTranslate_mk {G H U : Type*} [Group G] [Group H] [MulAction G U]
    (φ : G →* H) (a : G) (x : U) :
    subvarietyKerTranslate φ a (Quotient.mk _ x) = Quotient.mk _ (a • x) := rfl

theorem subvarietyKerTranslate_congr {G H U : Type*} [Group G] [Group H] [MulAction G U]
    (φ : G →* H) {a a' : G} (h : φ a = φ a')
    (x : orbitRel.Quotient φ.ker U) :
    subvarietyKerTranslate φ a x = subvarietyKerTranslate φ a' x := by
  induction x using Quotient.inductionOn with
  | h x =>
    apply Quotient.sound
    refine ⟨⟨a * a'⁻¹, ?_⟩, ?_⟩
    · simp [MonoidHom.mem_ker, h]
    · simp [Subgroup.smul_def, mul_smul]

/-- The action of `H` on `U / ker φ` for a surjective `φ : G →* H`. -/
@[implicit_reducible]
def subvarietyKerMulAction {G H U : Type*} [Group G] [Group H] [MulAction G U]
    (φ : G →* H) (hφ : Surjective φ) :
    MulAction H (orbitRel.Quotient φ.ker U) where
  smul h x := subvarietyKerTranslate φ (surjInv hφ h) x
  one_smul x := by
    show subvarietyKerTranslate φ (surjInv hφ 1) x = x
    rw [subvarietyKerTranslate_congr φ (a' := 1) (by simp [surjInv_eq hφ])]
    induction x using Quotient.inductionOn with
    | h x => simp [subvarietyKerTranslate_mk]
  mul_smul h h' x := by
    show subvarietyKerTranslate φ (surjInv hφ (h * h')) x =
      subvarietyKerTranslate φ (surjInv hφ h) (subvarietyKerTranslate φ (surjInv hφ h') x)
    rw [subvarietyKerTranslate_congr φ (a' := surjInv hφ h * surjInv hφ h')
      (by simp [surjInv_eq hφ])]
    induction x using Quotient.inductionOn with
    | h x => simp [subvarietyKerTranslate_mk, mul_smul]

theorem subvarietyKer_smul_mk {G H U : Type*} [Group G] [Group H] [MulAction G U]
    (φ : G →* H) (hφ : Surjective φ) (a : G) (x : U) :
    letI := subvarietyKerMulAction (U := U) φ hφ
    φ a • (Quotient.mk _ x : orbitRel.Quotient φ.ker U) = Quotient.mk _ (a • x) := by
  show subvarietyKerTranslate φ (surjInv hφ (φ a)) _ = _
  rw [subvarietyKerTranslate_congr φ (surjInv_eq hφ (φ a))]
  rfl

theorem continuous_subvarietyKerTranslate {G H U : Type*} [Group G] [Group H] [MulAction G U]
    [TopologicalSpace U] [ContinuousConstSMul G U] (φ : G →* H) (a : G) :
    Continuous (subvarietyKerTranslate (U := U) φ a) :=
  Continuous.quotient_map' (continuous_const_smul a) _

theorem subvarietyKer_continuousConstSMul {G H U : Type*} [Group G] [Group H] [MulAction G U]
    [TopologicalSpace U] [ContinuousConstSMul G U] (φ : G →* H) (hφ : Surjective φ) :
    letI := subvarietyKerMulAction (U := U) φ hφ
    ContinuousConstSMul H (orbitRel.Quotient φ.ker U) :=
  letI := subvarietyKerMulAction (U := U) φ hφ
  ⟨fun h => continuous_subvarietyKerTranslate φ (surjInv hφ h)⟩

theorem subvarietyKer_pullback_data {M : Type*} [TopologicalSpace M] {Y : Set M}
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [Group G] [Group H] [MulAction G U] [MulAction H V]
    {p : U → Y} {q : V → M} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (hφ : ∀ g x, F (g • x) = φ g • F x) (hsurj : Surjective φ) :
    let X := orbitRel.Quotient φ.ker U
    let m : U → X := Quotient.mk _
    ∃ act : MulAction H X,
      letI := act
      (∀ a x, φ a • m x = m (a • x)) ∧
      ∃ (_ : ContinuousConstSMul H X) (k : X →[H] V) (hk : Continuous k)
        (b : orbitRel.Quotient H X ≃ₜ Y)
        (hb : ∀ x : X, subvarietyInclusion Y (b (Quotient.mk _ x)) = q (k x)),
        (∀ x, k (m x) = F x ∧ b (Quotient.mk _ (m x)) = p x) ∧
        ∃ e : orbitRel.Quotient φ.ker U ≃ₜ q.Pullback (subvarietyInclusion Y),
          (∀ x : X, (e x).val =
            let w := k.orbitRelQuotientPullbackHomeomorph q
              (subvarietyInclusion Y ∘ b) hb hk hq
              ((subvarietyInclusion Y).continuous.comp b.continuous) x
            (w.val.1, b w.val.2)) ∧
          (∀ x : U, (e (Quotient.mk _ x)).val = (F x, p x)) ∧
          IsCoveringMap (fun a : orbitRel.Quotient φ.ker U => (e a).val.2) := by
  intro X m
  let act : MulAction H X := subvarietyKerMulAction φ hsurj
  have hact : ∀ a x, φ a • m x = m (a • x) := fun a x => subvarietyKer_smul_mk φ hsurj a x
  have := hp.toContinuousConstSMul
  have hcs : ContinuousConstSMul H X := subvarietyKer_continuousConstSMul φ hsurj
  refine ⟨act, hact, hcs, ?_⟩
  -- the equivariant map `k`
  have hFwd : ∀ a b : U, (orbitRel φ.ker U) a b → F a = F b := by
    rintro x y ⟨⟨n, hn⟩, rfl⟩
    show F (n • y) = F y
    rw [hφ, MonoidHom.mem_ker.mp hn, one_smul]
  let k₀ : X → V := Quotient.lift F hFwd
  have hk₀ : ∀ (h : H) (x : X), k₀ (h • x) = h • k₀ x := by
    intro h x
    obtain ⟨a, rfl⟩ := hsurj h
    induction x using Quotient.inductionOn with
    | h x =>
      have h1 := hact a x
      rw [show (Quotient.mk _ x : X) = m x from rfl, h1]
      exact hφ a x
  let k : X →[H] V := ⟨k₀, hk₀⟩
  have hk : Continuous k := Continuous.quotient_lift F.continuous _
  -- the homeomorphism `b`
  have hpwd : ∀ a b : U, (orbitRel φ.ker U) a b → p a = p b := by
    rintro x y ⟨⟨n, hn⟩, rfl⟩
    exact hp.map_smul n
  let b₁ : X → Y := Quotient.lift p hpwd
  have hb₁ : ∀ (h : H) (x : X), b₁ (h • x) = b₁ x := by
    intro h x
    obtain ⟨a, rfl⟩ := hsurj h
    induction x using Quotient.inductionOn with
    | h x =>
      have h1 := hact a x
      rw [show (Quotient.mk _ x : X) = m x from rfl, h1]
      exact hp.map_smul a
  let b₀ : orbitRel.Quotient H X → Y := Quotient.lift b₁ (by
    rintro x y ⟨h, rfl⟩
    exact hb₁ h y)
  have hb₀c : Continuous b₀ :=
    Continuous.quotient_lift (Continuous.quotient_lift hp.continuous _) _
  have hb₀inj : Injective b₀ := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
    induction x using Quotient.inductionOn with
    | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
    obtain ⟨a, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hxy
    apply Quotient.sound
    exact ⟨φ a, hact a y⟩
  have hb₀surj : Surjective b₀ := by
    intro y
    obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨Quotient.mk _ (m x), rfl⟩
  have hb₀open : IsOpenMap b₀ := by
    have h1 : IsOpenMap (b₀ ∘ (Quotient.mk (orbitRel H X) ∘ m)) := hp.isOpenQuotientMap.isOpenMap
    exact IsOpenMap.of_comp (continuous_quotient_mk'.comp continuous_quotient_mk')
      (Quotient.mk_surjective.comp Quotient.mk_surjective) h1
  let b : orbitRel.Quotient H X ≃ₜ Y :=
    (Equiv.ofBijective b₀ ⟨hb₀inj, hb₀surj⟩).toHomeomorphOfContinuousOpen hb₀c hb₀open
  have hb : ∀ x : X, subvarietyInclusion Y (b (Quotient.mk _ x)) = q (k x) := by
    intro x
    induction x using Quotient.inductionOn with
    | h x => exact (congrFun hF x).symm
  refine ⟨k, hk, b, hb, fun x => ⟨rfl, rfl⟩, ?_⟩
  let e₁ := k.orbitRelQuotientPullbackHomeomorph q (subvarietyInclusion Y ∘ b) hb hk hq
    ((subvarietyInclusion Y).continuous.comp b.continuous)
  let e₂ : q.Pullback (subvarietyInclusion Y ∘ b) ≃ₜ q.Pullback (subvarietyInclusion Y) :=
    Homeomorph.subtype ((Homeomorph.refl V).prodCongr b) (fun x => Iff.rfl)
  refine ⟨e₁.trans e₂, fun x => rfl, fun x => rfl, ?_⟩
  have hmk : IsQuotientCoveringMap (Quotient.mk (orbitRel H X)) H :=
    k.isQuotientCoveringMap_orbitRelQuotientMk q hk hq
  exact (hmk.homeomorph_comp b).isCoveringMap

theorem subvariety_fundamentalGroupEquiv_comp {M : Type*} [TopologicalSpace M] {Y : Set M}
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V] [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] [Group G] [Group H] [MulAction G U] [MulAction H V]
    {p : U → Y} {q : V → M} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (hφ : ∀ g x, F (g • x) = φ g • F x) (u : U) :
    (hq.fundamentalGroupEquiv ⟨F u, congrFun hF u⟩).toMonoidHom.comp
        (FundamentalGroup.map (subvarietyInclusion Y) (p u)) =
      (MonoidHom.op φ).comp (hp.fundamentalGroupEquiv ⟨u, rfl⟩).toMonoidHom := by
  have key : ∀ γ' : Path (p u) (p u),
      hq.fundamentalGroupToMulOpposite ⟨F u, congrFun hF u⟩
        (FundamentalGroup.map (subvarietyInclusion Y) (p u) (.of (.mk γ'))) =
      MonoidHom.op φ (hp.fundamentalGroupToMulOpposite ⟨u, rfl⟩ (.of (.mk γ'))) := by
    intro γ'
    have cov := hp.isCoveringMap
    have hγ0 : (γ' : C(unitInterval, Y)) 0 = p u := γ'.source
    set Γ := cov.liftPath (γ' : C(unitInterval, Y)) u hγ0 with hΓ
    have hΓl : p ∘ Γ = γ' := cov.liftPath_lifts _ u hγ0
    have hΓ0 : Γ 0 = u := cov.liftPath_zero _ u hγ0
    have hΓ1 : p (Γ 1) = p u := by
      have := congrFun hΓl 1
      simpa using this
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hΓ1
    have h1 : hp.fundamentalGroupToMulOpposite ⟨u, rfl⟩ (.of (.mk γ')) = op g :=
      hp.fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨u, rfl⟩) hΓl hΓ0 hg.symm
    have h2 : hq.fundamentalGroupToMulOpposite ⟨F u, congrFun hF u⟩
        (.of (.mk (γ'.map (subvarietyInclusion Y).continuous))) = op (φ g) := by
      refine hq.fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨F u, congrFun hF u⟩)
        (Γ := F.comp Γ) ?_ ?_ ?_
      · funext t
        have h3 := congrFun hF (Γ t)
        have h4 := congrFun hΓl t
        simp only [Function.comp_apply] at h3 h4
        simp only [ContinuousMap.coe_comp, Function.comp_apply, Path.map_coe]
        rw [h3, h4]
      · simp [hΓ0]
      · simp only [ContinuousMap.comp_apply]
        rw [← hg, hφ]
    rw [h1]
    exact h2
  ext γ
  obtain ⟨γq⟩ := γ
  induction γq using Quotient.inductionOn with
  | h γ' => exact key γ'

theorem subvariety_surjective_of_fundamentalGroup {M : Type*} [TopologicalSpace M] {Y : Set M}
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V] [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] [Group G] [Group H] [MulAction G U] [MulAction H V]
    {p : U → Y} {q : V → M} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (hφ : ∀ g x, F (g • x) = φ g • F x) (u : U)
    (hi : Function.Surjective (FundamentalGroup.map (subvarietyInclusion Y) (p u))) :
    Function.Surjective φ := by
  intro h
  have key := subvariety_fundamentalGroupEquiv_comp hp hq F hF φ hφ u
  obtain ⟨γM, hγM⟩ := (hq.fundamentalGroupEquiv ⟨F u, congrFun hF u⟩).surjective (op h)
  obtain ⟨γY, rfl⟩ := hi γM
  have h1 := DFunLike.congr_fun key γY
  refine ⟨(hp.fundamentalGroupEquiv ⟨u, rfl⟩ γY).unop, ?_⟩
  apply MulOpposite.op_injective
  rw [← hγM]
  exact h1.symm

theorem subvariety_pullback_universalCover_aux {M : Type*} [TopologicalSpace M] {Y : Set M}
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V] [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] [Group G] [Group H] [MulAction G U] [MulAction H V]
    {p : U → Y} {q : V → M} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (hφ : ∀ g x, F (g • x) = φ g • F x) (u : U)
    (hi : Function.Surjective (FundamentalGroup.map (subvarietyInclusion Y) (p u))) :
    (hq.fundamentalGroupEquiv ⟨F u, congrFun hF u⟩).toMonoidHom.comp
        (FundamentalGroup.map (subvarietyInclusion Y) (p u)) =
      (MonoidHom.op φ).comp (hp.fundamentalGroupEquiv ⟨u, rfl⟩).toMonoidHom ∧
    Function.Surjective φ ∧
    ConnectedSpace (q.Pullback (subvarietyInclusion Y)) ∧
    let X := orbitRel.Quotient φ.ker U
    let m : U → X := Quotient.mk _
    ∃ act : MulAction H X,
      letI := act
      (∀ a x, φ a • m x = m (a • x)) ∧
      ∃ (_ : ContinuousConstSMul H X) (k : X →[H] V) (hk : Continuous k)
        (b : orbitRel.Quotient H X ≃ₜ Y)
        (hb : ∀ x : X, subvarietyInclusion Y (b (Quotient.mk _ x)) = q (k x)),
        (∀ x, k (m x) = F x ∧ b (Quotient.mk _ (m x)) = p x) ∧
        ∃ e : orbitRel.Quotient φ.ker U ≃ₜ q.Pullback (subvarietyInclusion Y),
          (∀ x : X, (e x).val =
            let w := k.orbitRelQuotientPullbackHomeomorph q
              (subvarietyInclusion Y ∘ b) hb hk hq
              ((subvarietyInclusion Y).continuous.comp b.continuous) x
            (w.val.1, b w.val.2)) ∧
          (∀ x : U, (e (Quotient.mk _ x)).val = (F x, p x)) ∧
          IsCoveringMap (fun a : orbitRel.Quotient φ.ker U => (e a).val.2) := by
  have hsurj := subvariety_surjective_of_fundamentalGroup hp hq F hF φ hφ u hi
  have hdata := subvarietyKer_pullback_data hp hq F hF φ hφ hsurj
  refine ⟨subvariety_fundamentalGroupEquiv_comp hp hq F hF φ hφ u, hsurj, ?_, hdata⟩
  obtain ⟨act, -, -, k, hk, b, hb, -, e, -, -, -⟩ := hdata
  have hconn : ConnectedSpace (orbitRel.Quotient φ.ker U) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  exact e.surjective.connectedSpace e.continuous

theorem IsClosedSubvariety.pullback_universalCover
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [ConnectedSpace M] (S : SmoothQuasiProjectiveStructure E M) {Y : Set M}
    (_hY : IsClosedSubvariety (V := S.X_alg) (S.iota '' Y)) (_hc : IsConnected Y)
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V] [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] [Group G] [Group H] [MulAction G U] [MulAction H V]
    {p : U → Y} {q : V → M} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (_hφ : ∀ g x, F (g • x) = φ g • F x) (u : U)
    (_hi : Function.Surjective (FundamentalGroup.map (subvarietyInclusion Y) (p u))) :
    (hq.fundamentalGroupEquiv ⟨F u, congrFun hF u⟩).toMonoidHom.comp
        (FundamentalGroup.map (subvarietyInclusion Y) (p u)) =
      (MonoidHom.op φ).comp (hp.fundamentalGroupEquiv ⟨u, rfl⟩).toMonoidHom ∧
    Function.Surjective φ ∧
    ConnectedSpace (q.Pullback (subvarietyInclusion Y)) ∧
    let X := orbitRel.Quotient φ.ker U
    let m : U → X := Quotient.mk _
    ∃ act : MulAction H X,
      letI := act
      (∀ a x, φ a • m x = m (a • x)) ∧
      ∃ (_ : ContinuousConstSMul H X) (k : X →[H] V) (hk : Continuous k)
        (b : orbitRel.Quotient H X ≃ₜ Y)
        (hb : ∀ x : X, subvarietyInclusion Y (b (Quotient.mk _ x)) = q (k x)),
        (∀ x, k (m x) = F x ∧ b (Quotient.mk _ (m x)) = p x) ∧
        ∃ e : orbitRel.Quotient φ.ker U ≃ₜ q.Pullback (subvarietyInclusion Y),
          (∀ x : X, (e x).val =
            let w := k.orbitRelQuotientPullbackHomeomorph q
              (subvarietyInclusion Y ∘ b) hb hk hq
              ((subvarietyInclusion Y).continuous.comp b.continuous) x
            (w.val.1, b w.val.2)) ∧
          (∀ x : U, (e (Quotient.mk _ x)).val = (F x, p x)) ∧
          IsCoveringMap (fun a : orbitRel.Quotient φ.ker U => (e a).val.2) := by
  exact subvariety_pullback_universalCover_aux hp hq F hF φ _hφ u _hi

theorem subvariety_generatorDisplacement_comp_le {G H X : Type*} [Group G] [Group H]
    [MetricSpace X] (ρ : H →* (X ≃ᵢ X)) (φ : G →* H) (hφ : Function.Surjective φ)
    (Λ : Finset H) (ΛY : Finset G) (hΛY : Subgroup.closure (ΛY : Set G) = ⊤) :
    ∃ N : ℕ, ∀ P : X,
      generatorDisplacement ρ Λ P ≤ N * generatorDisplacement (ρ.comp φ) ΛY P := by
  have step : ∀ g : G, ∃ n : ℕ, ∀ P : X,
      nndist (ρ (φ g) P) P ≤ n * ΛY.sup (fun a => nndist ((ρ.comp φ) a P) P) := by
    intro g
    have hg : g ∈ Subgroup.closure (ΛY : Set G) := hΛY ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨1, fun P => ?_⟩
      rw [Nat.cast_one, one_mul]
      exact Finset.le_sup (f := fun a => nndist ((ρ.comp φ) a P) P) hx
    | one => exact ⟨0, fun P => by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨nx, hnx⟩ := hx
      obtain ⟨ny, hny⟩ := hy
      refine ⟨nx + ny, fun P => ?_⟩
      calc nndist (ρ (φ (x * y)) P) P
          ≤ nndist (ρ (φ (x * y)) P) (ρ (φ x) P) + nndist (ρ (φ x) P) P :=
            nndist_triangle _ _ _
        _ = nndist (ρ (φ y) P) P + nndist (ρ (φ x) P) P := by
            rw [map_mul, map_mul]
            congr 1
            exact (ρ (φ x)).isometry.nndist_eq _ _
        _ ≤ ny * ΛY.sup (fun a => nndist ((ρ.comp φ) a P) P) +
              nx * ΛY.sup (fun a => nndist ((ρ.comp φ) a P) P) := add_le_add (hny P) (hnx P)
        _ = ((nx + ny : ℕ) : NNReal) * ΛY.sup (fun a => nndist ((ρ.comp φ) a P) P) := by
            push_cast
            ring
    | inv x _ hx =>
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, fun P => ?_⟩
      calc nndist (ρ (φ x⁻¹) P) P
          = nndist (ρ (φ x) (ρ (φ x⁻¹) P)) (ρ (φ x) P) :=
            ((ρ (φ x)).isometry.nndist_eq _ _).symm
        _ = nndist P (ρ (φ x) P) := by
            rw [map_inv, map_inv]
            simp
        _ = nndist (ρ (φ x) P) P := nndist_comm _ _
        _ ≤ _ := hn P
  choose n hn using step
  refine ⟨∑ h ∈ Λ, n (Function.surjInv hφ h), fun P => ?_⟩
  unfold generatorDisplacement
  have key : Λ.sup (fun g => nndist (ρ g P) P) ≤
      ((∑ h ∈ Λ, n (Function.surjInv hφ h) : ℕ) : NNReal) *
        ΛY.sup (fun a => nndist ((ρ.comp φ) a P) P) := by
    apply Finset.sup_le
    intro h hh
    have h1 := hn (Function.surjInv hφ h) P
    rw [Function.surjInv_eq hφ h] at h1
    refine h1.trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun h => n (Function.surjInv hφ h))
      (fun _ _ => Nat.zero_le _) hh
  exact_mod_cast key

theorem subvariety_isProperNPCRepresentation_comp {G H X : Type*} [Group G] [Group H]
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    (ρ : H →* (X ≃ᵢ X)) (φ : G →* H) (hφ : Function.Surjective φ) (Λ : Finset H)
    (hΛ : Subgroup.closure (Λ : Set H) = ⊤) (h : IsProperNPCRepresentation ρ Λ hΛ)
    (ΛY : Finset G) (hΛY : Subgroup.closure (ΛY : Set G) = ⊤) :
    IsProperNPCRepresentation (ρ.comp φ) ΛY hΛY := by
  obtain ⟨N, hN⟩ := subvariety_generatorDisplacement_comp_le ρ φ hφ Λ ΛY hΛY
  apply IsProperNPCRepresentation.of_bounded_sublevels
  intro c
  refine (h.bounded_sublevel (N * c)).subset ?_
  intro P hP
  exact (hN P).trans (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg N))

theorem IsClosedSubvariety.proper_pullback_representation
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [ConnectedSpace M] (S : SmoothQuasiProjectiveStructure E M) {Y : Set M}
    (_hY : IsClosedSubvariety (V := S.X_alg) (S.iota '' Y)) (_hc : IsConnected Y)
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V] [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] [Group G] [Group H] [MulAction G U] [MulAction H V]
    {p : U → Y} {q : V → M} (_hp : IsQuotientCoveringMap p G)
    (_hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (_hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (_hφ : ∀ g x, F (g • x) = φ g • F x) (u : U)
    (_hi : Function.Surjective (FundamentalGroup.map (subvarietyInclusion Y) (p u)))
    {g : ℕ} [Fact (2 ≤ g)] :
    let Z := Completion (TeichmullerSpace g)
    letI : IsCATZeroSpace Z := wpCompletion_isCATZeroSpace g
    ∀ (ρ : H →* (Z ≃ᵢ Z)) (Λ : Finset H) (hΛ : Subgroup.closure (Λ : Set H) = ⊤),
      IsProperNPCRepresentation ρ Λ hΛ →
      Group.FG (FundamentalGroup Y (p u)) ∧
      Set.range (subvarietyRepresentation ρ φ) = Set.range ρ ∧
      ∀ (ΛY : Finset G) (hΛY : Subgroup.closure (ΛY : Set G) = ⊤),
        IsProperNPCRepresentation (subvarietyRepresentation ρ φ) ΛY hΛY := by
  intro Z ρ Λ hΛ hproper
  have : IsCATZeroSpace Z := wpCompletion_isCATZeroSpace g
  have hsurj : Function.Surjective φ :=
    subvariety_surjective_of_fundamentalGroup _hp _hq F _hF φ _hφ u _hi
  refine ⟨IsClosedSubvariety.fundamentalGroup_fg S _hY _hc (p u), ?_, ?_⟩
  · show Set.range (ρ.comp φ) = Set.range ρ
    rw [MonoidHom.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
  · intro ΛY hΛY
    exact subvariety_isProperNPCRepresentation_comp ρ φ hsurj Λ hΛ hproper ΛY hΛY

theorem subvarietyLift_equivariant_comp {G H U V : Type*}
    [Group G] [Group H] [MulAction G U] [MulAction H V]
    {g : ℕ} [Fact (2 ≤ g)]
    {ρ : H →* (Completion (TeichmullerSpace g) ≃ᵢ Completion (TeichmullerSpace g))}
    (f : MulActionHom (⇑ρ) V (Completion (TeichmullerSpace g)))
    {φ : G →* H} {F : U → V} (_hφ : ∀ g x, F (g • x) = φ g • F x) :
    ∃ fY : MulActionHom (⇑(subvarietyRepresentation ρ φ)) U (Completion (TeichmullerSpace g)),
      ∀ x, fY x = f (F x) := by
  refine ⟨⟨fun x => f (F x), fun a x => ?_⟩, fun x => rfl⟩
  show f (F (a • x)) = (subvarietyRepresentation ρ φ) a • f (F x)
  rw [_hφ, map_smulₛₗ]
  rfl

/-- The total space of a pullback bundle is the literal fibre product. -/
def subvarietyPullbackTotalHomeomorph {B B' F : Type*} {E : B → Type*} [TopologicalSpace B']
    [TopologicalSpace (TotalSpace F E)] (f : B' → B) :
    TotalSpace F (f *ᵖ E) ≃ₜ Function.Pullback (fun b : TotalSpace F E => b.proj) f where
  toFun w := ⟨((⟨f w.proj, w.2⟩ : TotalSpace F E), w.proj), rfl⟩
  invFun x := ⟨x.val.2, cast (congrArg E x.property) x.val.1.2⟩
  left_inv w := rfl
  right_inv x := by
    obtain ⟨⟨⟨b, v⟩, y⟩, h⟩ := x
    dsimp only at h
    subst h
    rfl
  continuous_toFun :=
    ((Pullback.continuous_lift F E f).prodMk (Pullback.continuous_proj F E f)).subtype_mk _
  continuous_invFun := by
    apply Bundle.Pullback.continuous_iff.mpr
    refine ⟨continuous_snd.comp continuous_subtype_val, ?_⟩
    have h1 : (fun x : Function.Pullback (fun b : TotalSpace F E => b.proj) f =>
        Pullback.lift f ⟨x.val.2, cast (congrArg E x.property) x.val.1.2⟩) =
        fun x => x.val.1 := by
      funext x
      obtain ⟨⟨⟨b, v⟩, y⟩, h⟩ := x
      dsimp only at h
      subst h
      rfl
    rw [h1]
    exact continuous_fst.comp continuous_subtype_val

theorem pullbackCoverFrameMap_mk {Y M G H : Type*} {P : M → Type*} {Q : Y → Type*}
    (i : Y → M) (L : TotalSpace G Q → TotalSpace H P)
    (hL : ∀ z, (L z).proj = i z.proj) (y : Y) (a : Q y) :
    (⟨i y, pullbackCoverFrameMap i L hL y a⟩ : TotalSpace H P) = L ⟨y, a⟩ := by
  have key : ∀ (w : TotalSpace H P) (b : M) (h : w.proj = b),
      (⟨b, h ▸ w.2⟩ : TotalSpace H P) = w := by
    intro w b h
    subst h
    rfl
  exact key (L ⟨y, a⟩) (i y) (hL ⟨y, a⟩)

theorem subvariety_associatedBundle_aux
    {M Y G H Z : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [Group G] [Group H] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace H] [DiscreteTopology H]
    {P : M → Type*} {Q : Y → Type*}
    [TopologicalSpace (TotalSpace H P)] [(b : M) → TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, Nonempty (P b)] [(b : M) → MulAction Hᵐᵒᵖ (P b)]
    [PrincipalBundle H P]
    [TopologicalSpace (TotalSpace G Q)] [(b : Y) → TopologicalSpace (Q b)]
    [FiberBundle G Q] [(b : Y) → MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    [TopologicalSpace Z] [MulAction H Z] [MulAction G Z] [ContinuousSMul H Z]
    [ContinuousSMul G Z]
    (i : C(Y, M)) (φ : G →* H) (hGZ : ∀ (g : G) (z : Z), g • z = φ g • z)
    (L : TotalSpace G Q → TotalSpace H P) (hLc : Continuous L)
    (hL : ∀ z, (L z).proj = i z.proj)
    (hLs : ∀ (y : Y) (a : Q y) (g : G),
      pullbackCoverFrameMap i L hL y (op g • a) = op (φ g) • pullbackCoverFrameMap i L hL y a) :
    let l := pullbackCoverFrameMap i L hL
    let A := TotalSpace Z (AssociatedBundle G Q Z)
    let B := TotalSpace Z (AssociatedBundle H P Z)
    let proj : B → M := fun b => b.proj
    ∃ d : A ≃ₜ TotalSpace Z (AssociatedBundle H ((i : Y → M) *ᵖ P) Z),
      (∀ y (a : Q y) z, d ⟨y, AssociatedBundle.mk G a z⟩ =
        ⟨y, AssociatedBundle.mk H (P := (i : Y → M) *ᵖ P) (l y a) z⟩) ∧
    ∃ e : A ≃ₜ proj.Pullback i,
      (∀ a : A, (e a).val =
        let w := AssociatedBundle.pullbackHomeomorph (G := H) (P := P) (F := Z) i (d a)
        ((⟨i w.proj, w.2⟩ : B), w.proj)) ∧
      (∀ y (a : Q y) z, (e ⟨y, AssociatedBundle.mk G a z⟩).val =
        ((⟨i y, AssociatedBundle.mk H (l y a) z⟩ : B), y)) ∧
      (∀ a : A, (e a).val.2 = a.proj) ∧
      (∀ b : C(Y, B), (∀ y, (b y).proj = i y) ↔
        ∃! t : C(Y, A), (∀ y, (t y).proj = y) ∧ (∀ y, (e (t y)).val.1 = b y)) ∧
      (∀ s : C(M, B), (∀ x, (s x).proj = x) →
        ∃ t : C(Y, A), (∀ y, (t y).proj = y) ∧
          ∀ y, (e (t y)).val.1 = s (i y)) ∧
      ∀ (s : ∀ x, AssociatedBundle H P Z x) (t : ∀ y, AssociatedBundle G Q Z y),
        (∀ y, (e ⟨y, t y⟩).val.1 = (⟨i y, s (i y)⟩ : B)) →
        ∀ a : TotalSpace G Q,
          (AssociatedBundle.sectionEquiv t).val a = (AssociatedBundle.sectionEquiv s).val (L a) := by
  intro l A B proj
  -- the bundle map covering the identity of `Y`
  let l' : (y : Y) → Q y → ((i : Y → M) *ᵖ P) y := l
  let lam : TotalSpace G Q → TotalSpace H ((i : Y → M) *ᵖ P) := fun z => ⟨z.proj, l' z.proj z.2⟩
  have hlift : ∀ z, Pullback.lift (i : Y → M) (lam z) = L z :=
    fun z => pullbackCoverFrameMap_mk i L hL z.proj z.2
  have hlamc : Continuous lam := by
    apply Bundle.Pullback.continuous_iff.mpr
    refine ⟨FiberBundle.continuous_proj G Q, ?_⟩
    simpa only [hlift] using hLc
  have hlam_open : IsOpenMap lam := by
    have h1 : IsLocalHomeomorph (π G Q) :=
      (FiberBundle.isCoveringMap (F := G) (E := Q)).isLocalHomeomorph
    have h2 : IsLocalHomeomorph (π H ((i : Y → M) *ᵖ P)) :=
      (FiberBundle.isCoveringMap (F := H) (E := (i : Y → M) *ᵖ P)).isLocalHomeomorph
    exact (IsLocalHomeomorph.of_comp (f := lam) (g := π H ((i : Y → M) *ᵖ P)) h1 h2
      hlamc).isOpenMap
  -- the two open quotient maps from pairs (frame, vector)
  let A' := TotalSpace Z (AssociatedBundle H ((i : Y → M) *ᵖ P) Z)
  let ΦQ : TotalSpace G Q × Z → A := fun x => ⟨x.1.proj, AssociatedBundle.mk G x.1.2 x.2⟩
  let ΦP : TotalSpace H ((i : Y → M) *ᵖ P) × Z → A' :=
    fun x => ⟨x.1.proj, AssociatedBundle.mk H x.1.2 x.2⟩
  have hΦQ : IsOpenQuotientMap ΦQ := AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk G Q Z
  have hΦP : IsOpenQuotientMap ΦP :=
    AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk H ((i : Y → M) *ᵖ P) Z
  let Lam : TotalSpace G Q × Z → TotalSpace H ((i : Y → M) *ᵖ P) × Z := Prod.map lam id
  have hLamc : Continuous Lam := hlamc.prodMap continuous_id
  have hLam_open : IsOpenMap Lam := hlam_open.prodMap IsOpenMap.id
  have hls : ∀ (y : Y) (a : Q y) (g : G), l' y (op g • a) = op (φ g) • l' y a :=
    fun y a g => hLs y a g
  have hfac : Function.FactorsThrough (ΦP ∘ Lam) ΦQ := by
    intro x x' hxx'
    obtain ⟨g, rfl⟩ := AssociatedBundle.totalSpaceMk_mk_eq_iff.mp hxx'
    obtain ⟨⟨y, a⟩, z⟩ := x
    show (⟨y, AssociatedBundle.mk H (l' y a) z⟩ : A') =
      ⟨y, AssociatedBundle.mk H (l' y (op g • a)) (g⁻¹ • z)⟩
    rw [hls, AssociatedBundle.mk_smul, hGZ, map_inv, smul_inv_smul]
  let fQ : C(TotalSpace G Q × Z, A) := ⟨ΦQ, hΦQ.continuous⟩
  let gP : C(TotalSpace G Q × Z, A') := ⟨ΦP ∘ Lam, hΦP.continuous.comp hLamc⟩
  have hfQ : IsQuotientMap fQ := hΦQ.isQuotientMap
  let d₀ : C(A, A') := hfQ.lift gP hfac
  have hd₀ : ∀ x, d₀ (ΦQ x) = ΦP (Lam x) :=
    fun x => DFunLike.congr_fun (hfQ.lift_comp gP hfac) x
  have hd₀inj : Function.Injective d₀ := by
    intro a₁ a₂ h12
    obtain ⟨x, rfl⟩ := hΦQ.surjective a₁
    obtain ⟨x', rfl⟩ := hΦQ.surjective a₂
    rw [hd₀, hd₀] at h12
    obtain ⟨h, hh⟩ := AssociatedBundle.totalSpaceMk_mk_eq_iff.mp h12
    obtain ⟨⟨y, a⟩, z⟩ := x
    obtain ⟨⟨y', a'⟩, z'⟩ := x'
    have hy : y' = y := congrArg (fun w => w.1.proj) hh
    subst hy
    have h1 : l' y' a' = op h • l' y' a :=
      TotalSpace.mk_injective y' (congrArg Prod.fst hh)
    have h2 : z' = h⁻¹ • z := congrArg Prod.snd hh
    have h3 : op (PrincipalBundle.division G a a') • a = a' := PrincipalBundle.smul_division a a'
    rw [← h3, hls] at h1
    have h4 : φ (PrincipalBundle.division G a a') = h := PrincipalBundle.smul_eq_smul_iff.mp h1
    apply AssociatedBundle.totalSpaceMk_mk_eq_iff.mpr
    refine ⟨PrincipalBundle.division G a a', ?_⟩
    show ((⟨y', a'⟩ : TotalSpace G Q), z') =
      (⟨y', op (PrincipalBundle.division G a a') • a⟩, (PrincipalBundle.division G a a')⁻¹ • z)
    rw [h3, h2, hGZ, map_inv, h4]
  have hd₀surj : Function.Surjective d₀ := by
    intro a'
    obtain ⟨⟨⟨y, b⟩, z⟩, rfl⟩ := hΦP.surjective a'
    let a : Q y := (FiberBundle.homeomorphAt G Q y).symm 1
    refine ⟨ΦQ (⟨y, a⟩, PrincipalBundle.division H (l' y a) b • z), ?_⟩
    rw [hd₀]
    show (⟨y, AssociatedBundle.mk H (l' y a) (PrincipalBundle.division H (l' y a) b • z)⟩ : A') =
      ⟨y, AssociatedBundle.mk H b z⟩
    rw [← AssociatedBundle.mk_smul, PrincipalBundle.smul_division]
  have hd₀open : IsOpenMap d₀ := by
    have h1 : IsOpenMap (d₀ ∘ ΦQ) := by
      have h2 : (d₀ ∘ ΦQ) = ΦP ∘ Lam := funext hd₀
      rw [h2]
      exact hΦP.isOpenMap.comp hLam_open
    exact IsOpenMap.of_comp hΦQ.continuous hΦQ.surjective h1
  let d : A ≃ₜ A' :=
    (Equiv.ofBijective d₀ ⟨hd₀inj, hd₀surj⟩).toHomeomorphOfContinuousOpen d₀.continuous hd₀open
  have hd : ∀ y (a : Q y) z, d ⟨y, AssociatedBundle.mk G a z⟩ =
      ⟨y, AssociatedBundle.mk H (P := (i : Y → M) *ᵖ P) (l y a) z⟩ :=
    fun y a z => hd₀ (⟨y, a⟩, z)
  refine ⟨d, hd, ?_⟩
  let τ := subvarietyPullbackTotalHomeomorph (F := Z) (E := AssociatedBundle H P Z) (i : Y → M)
  let e : A ≃ₜ proj.Pullback i :=
    (d.trans (AssociatedBundle.pullbackHomeomorph (G := H) (P := P) (F := Z) i)).trans τ
  have he2 : ∀ y (a : Q y) z, (e ⟨y, AssociatedBundle.mk G a z⟩).val =
      ((⟨i y, AssociatedBundle.mk H (l y a) z⟩ : B), y) := by
    intro y a z
    show (τ (AssociatedBundle.pullbackHomeomorph (G := H) (P := P) (F := Z) i
      (d ⟨y, AssociatedBundle.mk G a z⟩))).val = _
    rw [hd, AssociatedBundle.pullbackHomeomorph_mk]
    rfl
  have he3 : ∀ a : A, (e a).val.2 = a.proj := by
    intro a
    obtain ⟨x, rfl⟩ := hΦQ.surjective a
    obtain ⟨⟨y, q⟩, z⟩ := x
    exact congrArg Prod.snd (he2 y q z)
  have he4 : ∀ b : C(Y, B), (∀ y, (b y).proj = i y) ↔
      ∃! t : C(Y, A), (∀ y, (t y).proj = y) ∧ (∀ y, (e (t y)).val.1 = b y) := by
    intro b
    constructor
    · intro hb
      let t : C(Y, A) := ⟨fun y => e.symm ⟨(b y, y), hb y⟩,
        e.symm.continuous.comp ((b.continuous.prodMk continuous_id).subtype_mk _)⟩
      have ht : ∀ y, e (t y) = ⟨(b y, y), hb y⟩ := fun y => e.apply_symm_apply _
      refine ⟨t, ⟨fun y => ?_, fun y => ?_⟩, ?_⟩
      · rw [← he3, ht]
      · rw [ht]
      · rintro t' ⟨h1, h2⟩
        refine ContinuousMap.ext fun y => ?_
        apply e.injective
        rw [ht]
        apply Subtype.ext
        exact Prod.ext (h2 y) ((he3 (t' y)).trans (h1 y))
    · rintro ⟨t, ⟨h1, h2⟩, -⟩ y
      rw [← h2 y]
      have h3 := (e (t y)).property
      rw [he3, h1] at h3
      exact h3
  have he5 : ∀ s : C(M, B), (∀ x, (s x).proj = x) →
      ∃ t : C(Y, A), (∀ y, (t y).proj = y) ∧ ∀ y, (e (t y)).val.1 = s (i y) := by
    intro s hs
    obtain ⟨t, ⟨h1, h2⟩, -⟩ := (he4 (s.comp i)).mp (fun y => hs (i y))
    exact ⟨t, h1, h2⟩
  refine ⟨e, fun a => rfl, he2, he3, he4, he5, ?_⟩
  intro s t hst a
  obtain ⟨y, a'⟩ := a
  show AssociatedBundle.sectionFunction t ⟨y, a'⟩ = AssociatedBundle.sectionFunction s (L ⟨y, a'⟩)
  rw [← pullbackCoverFrameMap_mk i L hL y a']
  symm
  rw [AssociatedBundle.sectionFunction_eq_iff]
  have h1 := hst y
  have h2 := congrArg Prod.fst (he2 y a' (AssociatedBundle.sectionFunction t ⟨y, a'⟩))
  rw [AssociatedBundle.mk_sectionFunction] at h2
  exact TotalSpace.mk_injective (i y) (h2.symm.trans h1)

theorem associatedBundle_subvariety_sections
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [ConnectedSpace M] (S : SmoothQuasiProjectiveStructure E M) {Y : Set M}
    (_hY : IsClosedSubvariety (V := S.X_alg) (S.iota '' Y)) (_hc : IsConnected Y)
    {U V G H : Type*} [TopologicalSpace U] [TopologicalSpace V] [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] [Group G] [Group H] [MulAction G U] [MulAction H V]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H] [DiscreteTopology H]
    {p : U → Y} {q : V → M} (_hp : IsQuotientCoveringMap p G)
    (_hq : IsQuotientCoveringMap q H) (F : C(U, V))
    (_hF : q ∘ F = subvarietyInclusion Y ∘ p) (φ : G →* H)
    (_hφ : ∀ g x, F (g • x) = φ g • F x)
    {P : M → Type*} {Q : Y → Type*}
    [TopologicalSpace (TotalSpace H P)] [(b : M) → TopologicalSpace (P b)]
    [FiberBundle H P] (hneP : ∀ b, Nonempty (P b)) [(b : M) → MulAction Hᵐᵒᵖ (P b)]
    [PrincipalBundle H P]
    [TopologicalSpace (TotalSpace G Q)] [(b : Y) → TopologicalSpace (Q b)]
    [FiberBundle G Q] [(b : Y) → MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (eP : TotalSpace H P ≃ₜ V) (eQ : TotalSpace G Q ≃ₜ U)
    (_heP : ∀ z, q (eP z) = z.proj) (_heQ : ∀ z, p (eQ z) = z.proj)
    (_haP : ∀ b (a : P b) (h : H), eP ⟨b, op h • a⟩ = h⁻¹ • eP ⟨b, a⟩)
    (_haQ : ∀ b (a : Q b) (h : G), eQ ⟨b, op h • a⟩ = h⁻¹ • eQ ⟨b, a⟩)
    {g : ℕ} [Fact (2 ≤ g)]
    (ρ : H →* (Completion (TeichmullerSpace g) ≃ᵢ Completion (TeichmullerSpace g))) :
    let Z := Completion (TeichmullerSpace g)
    let i := subvarietyInclusion Y
    letI := hneP
    letI : MulAction H Z := pullbackCoverRepresentationAction ρ
    letI : MulAction G Z := pullbackCoverRepresentationAction (subvarietyRepresentation ρ φ)
    letI : ContinuousSMul H Z := ⟨continuous_prod_of_discrete_left.mpr
      (fun h => (ρ h).isometry.continuous)⟩
    letI : ContinuousSMul G Z := ⟨continuous_prod_of_discrete_left.mpr
      (fun h => (ρ (φ h)).isometry.continuous)⟩
    let L : TotalSpace G Q → TotalSpace H P := eP.symm ∘ F ∘ eQ
    ∃ hL : ∀ z, (L z).proj = i z.proj,
    let l := pullbackCoverFrameMap i L hL
    let A := TotalSpace Z (AssociatedBundle G Q Z)
    let B := TotalSpace Z (AssociatedBundle H P Z)
    let proj : B → M := fun b => b.proj
    ∃ d : A ≃ₜ TotalSpace Z (AssociatedBundle H ((i : Y → M) *ᵖ P) Z),
      (∀ y (a : Q y) z, d ⟨y, AssociatedBundle.mk G a z⟩ =
        ⟨y, AssociatedBundle.mk H (P := (i : Y → M) *ᵖ P) (l y a) z⟩) ∧
    ∃ e : A ≃ₜ proj.Pullback i,
      (∀ a : A, (e a).val =
        let w := AssociatedBundle.pullbackHomeomorph (G := H) (P := P) (F := Z) i (d a)
        ((⟨i w.proj, w.2⟩ : B), w.proj)) ∧
      (∀ y (a : Q y) z, (e ⟨y, AssociatedBundle.mk G a z⟩).val =
        ((⟨i y, AssociatedBundle.mk H (l y a) z⟩ : B), y)) ∧
      (∀ a : A, (e a).val.2 = a.proj) ∧
      (∀ b : C(Y, B), (∀ y, (b y).proj = i y) ↔
        ∃! t : C(Y, A), (∀ y, (t y).proj = y) ∧ (∀ y, (e (t y)).val.1 = b y)) ∧
      (∀ s : C(M, B), (∀ x, (s x).proj = x) →
        ∃ t : C(Y, A), (∀ y, (t y).proj = y) ∧
          ∀ y, (e (t y)).val.1 = s (i y)) ∧
      ∀ (s : ∀ x, AssociatedBundle H P Z x) (t : ∀ y, AssociatedBundle G Q Z y),
        (∀ y, (e ⟨y, t y⟩).val.1 = (⟨i y, s (i y)⟩ : B)) →
        ∀ a : TotalSpace G Q,
          (AssociatedBundle.sectionEquiv t).val a = (AssociatedBundle.sectionEquiv s).val (L a) := by
  intro Z i
  let := hneP
  let : MulAction H Z := pullbackCoverRepresentationAction ρ
  let : MulAction G Z := pullbackCoverRepresentationAction (subvarietyRepresentation ρ φ)
  let : ContinuousSMul H Z := ⟨continuous_prod_of_discrete_left.mpr
    (fun h => (ρ h).isometry.continuous)⟩
  let : ContinuousSMul G Z := ⟨continuous_prod_of_discrete_left.mpr
    (fun h => (ρ (φ h)).isometry.continuous)⟩
  intro L
  have hL : ∀ z, (L z).proj = i z.proj := by
    intro z
    have h1 := _heP (L z)
    have h2 : eP (L z) = F (eQ z) := eP.apply_symm_apply _
    rw [h2] at h1
    have h3 : q (F (eQ z)) = i (p (eQ z)) := congrFun _hF (eQ z)
    rw [← h1, h3, _heQ]
  have hLc : Continuous L := eP.symm.continuous.comp (F.continuous.comp eQ.continuous)
  have hLs : ∀ (y : Y) (a : Q y) (g : G),
      pullbackCoverFrameMap i L hL y (op g • a) =
        op (φ g) • pullbackCoverFrameMap i L hL y a := by
    intro y a g
    apply TotalSpace.mk_injective (F := H) (i y)
    rw [pullbackCoverFrameMap_mk]
    apply eP.injective
    rw [_haP, pullbackCoverFrameMap_mk]
    show eP (eP.symm (F (eQ ⟨y, op g • a⟩))) = (φ g)⁻¹ • eP (eP.symm (F (eQ ⟨y, a⟩)))
    rw [eP.apply_symm_apply, eP.apply_symm_apply, _haQ, _hφ, map_inv]
  refine ⟨hL, ?_⟩
  exact subvariety_associatedBundle_aux (Z := Z) i φ (fun _ _ => rfl) L hLc hL hLs