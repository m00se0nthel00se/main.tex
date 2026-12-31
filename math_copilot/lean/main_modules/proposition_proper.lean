-- proposition_proper: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_proper_6c69a10f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson Topology
open scoped Manifold

section
variable {E' Yt Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace Yt] [ChartedSpace E' Yt] [TopologicalSpace Y] [ChartedSpace E' Y]

/-- Holomorphic discs lift through a covering that is a local biholomorphism. -/
theorem properDescent_disc_lift {q : Yt → Y} (hq : IsCoveringMap q)
    (hqHol : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E') ⊤ q)
    {Φ : ℂ → Y} (hΦ : Φ ∈ Complex.holomorphicDiscs E' Y) {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) {y₀ : Yt} (hy₀ : q y₀ = Φ a) :
    ∃ Ψ ∈ Complex.holomorphicDiscs E' Yt, Ψ a = y₀ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, q (Ψ z) = Φ z := by
  classical
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
  have : LocallyPathConnectedSpace (Metric.ball (0 : ℂ) 1) :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  have hc : ContinuousOn Φ (Metric.ball (0 : ℂ) 1) :=
    Complex.continuousOn_of_mem_holomorphicDiscs hΦ
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    (⟨fun z : Metric.ball (0 : ℂ) 1 => Φ z, hc.domRestrict⟩ : C(Metric.ball (0 : ℂ) 1, Y))
    ⟨a, ha⟩ y₀ hy₀
  let Ψ : ℂ → Yt := fun z => if hz : z ∈ Metric.ball (0 : ℂ) 1 then F ⟨z, hz⟩ else y₀
  have hΨ : ∀ (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1), Ψ z = F ⟨z, hz⟩ :=
    fun z hz => dite_eq_left hz
  have hqΨ : ∀ z ∈ Metric.ball (0 : ℂ) 1, q (Ψ z) = Φ z := by
    intro z hz
    rw [hΨ z hz]
    exact congrFun hF ⟨z, hz⟩
  have hΨc : ContinuousOn Ψ (Metric.ball (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Metric.ball (0 : ℂ) 1).domRestrict Ψ = F := by
      ext z
      exact hΨ z z.2
    rw [hres]
    exact F.continuous
  refine ⟨Ψ, ?_, by rw [hΨ a ha, hF0], hqΨ⟩
  intro z hz
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  have hzn : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  obtain ⟨e, he, heq⟩ := hqHol (Ψ z)
  have hsrc : ∀ᶠ w in 𝓝 z, Ψ w ∈ e.source :=
    (hΨc.continuousAt hzn).preimage_mem_nhds (e.open_source.mem_nhds he)
  have htgt : Φ z ∈ e.target := by
    rw [← hqΨ z hz, heq he]
    exact e.map_source he
  have hsymm : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E') e.symm (Φ z) :=
    ((e.contMDiffOn_invFun.mdifferentiableOn (by simp)) (Φ z) htgt).mdifferentiableAt
      (e.open_target.mem_nhds htgt)
  have hcomp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E') (e.symm ∘ Φ) z :=
    hsymm.comp z (hΦ.mdifferentiableAt hzn)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hsrc, hzn] with w hw hwb
  have h1 : Φ w = e (Ψ w) := by rw [← hqΨ w hwb, heq hw]
  show Ψ w = e.symm (Φ w)
  rw [h1]
  exact (e.left_inv hw).symm

/-- Finite chains of holomorphic discs lift through the covering without changing length. -/
theorem properDescent_chain_lift {q : Yt → Y} (hq : IsCoveringMap q)
    (hqHol : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E') ⊤ q) (n : ℕ) :
    ∀ (p : Fin (n + 1) → Y) (φ : Fin n → ℂ → Y) (a b : Fin n → ℂ),
      (∀ j : Fin n, φ j ∈ Complex.holomorphicDiscs E' Y ∧ a j ∈ Metric.ball (0 : ℂ) 1 ∧
        b j ∈ Metric.ball (0 : ℂ) 1 ∧ φ j (a j) = p j.castSucc ∧ φ j (b j) = p j.succ) →
      ∀ x : Yt, q x = p 0 → ∃ y : Yt, q y = p (Fin.last n) ∧
        Complex.kobayashiManifoldDist E' Yt x y ≤
          ∑ j : Fin n, ENNReal.ofReal (TauCeti.hyperbolicDist (a j) (b j)) := by
  induction n with
  | zero =>
    intro p φ a b _ x hx
    exact ⟨x, hx, by simp⟩
  | succ n ih =>
    intro p φ a b hchain x hx
    obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain 0
    obtain ⟨Ψ, hΨ, hΨa, hqΨ⟩ := properDescent_disc_lift hq hqHol hφ ha
      (y₀ := x) (by rw [hx, hpa]; rfl)
    obtain ⟨y, hy, hle⟩ := ih (fun j => p j.succ) (fun j => φ j.succ) (fun j => a j.succ)
      (fun j => b j.succ) (fun j => hchain j.succ) (Ψ (b 0)) (by rw [hqΨ _ hb, hpb])
    refine ⟨y, hy, ?_⟩
    rw [Fin.sum_univ_succ]
    refine (Complex.kobayashiManifoldDist_triangle x (Ψ (b 0)) y).trans (add_le_add ?_ hle)
    have := Complex.kobayashiDist_le_hyperbolicDist hΨ ha hb
    rwa [hΨa] at this

/-- The Kobayashi distance downstairs is approximated by distances to the fibre upstairs. -/
theorem properDescent_exists_fiber_dist_lt {q : Yt → Y} (hq : IsCoveringMap q)
    (hqHol : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E') ⊤ q) (x : Yt) (y' : Y) {r : ENNReal}
    (h : Complex.kobayashiManifoldDist E' Y (q x) y' < r) :
    ∃ y : Yt, q y = y' ∧ Complex.kobayashiManifoldDist E' Yt x y < r := by
  rw [Complex.kobayashiManifoldDist_def, Complex.kobayashiDist_def, sInf_lt_iff] at h
  obtain ⟨_, ⟨n, p, φ, a, b, hp0, hpn, hchain, rfl⟩, hlt⟩ := h
  obtain ⟨y, hy, hle⟩ := properDescent_chain_lift hq hqHol n p φ a b hchain x hp0.symm
  exact ⟨y, hy.trans hpn, hle.trans_lt hlt⟩

/-- Kobayashi hyperbolicity descends along a holomorphic covering onto a space with closed
points: the Kobayashi distance upstairs induces the topology and fibres are closed. -/
theorem properDescent_hyperbolic_of_covering [FiniteDimensional ℂ E'] [IsManifold 𝓘(ℂ, E') ⊤ Yt]
    [T1Space Y] {q : Yt → Y} (hq : IsCoveringMap q) (hqs : Function.Surjective q)
    (hqHol : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E') ⊤ q)
    (hYt : Complex.IsKobayashiHyperbolic E' Yt) : Complex.IsKobayashiHyperbolic E' Y := by
  intro x' y' h
  obtain ⟨x, rfl⟩ := hqs x'
  have hcl : IsClosed (q ⁻¹' {y'}) := isClosed_singleton.preimage hq.continuous
  have hx : x ∈ closure (q ⁻¹' {y'}) := by
    rw [mem_closure_iff_nhds_basis (kobayashiManifoldDist_nhds_hasBasis E' Yt hYt x)]
    intro r hr
    obtain ⟨y, hy, hd⟩ := properDescent_exists_fiber_dist_lt hq hqHol x y' (h.trans_lt hr)
    exact ⟨y, hy, hd⟩
  rw [hcl.closure_eq] at hx
  exact hx

end

/-- The standing holomorphic homotopy equivalence is proper. Properness uses the
same topology in the antiholomorphic case, after conjugating the source.
The configuration-space `liftDeckHom` API does not apply to this target;
the lift and its deck equivariance are already bundled in `HRPluriharmonicDescent`. -/
theorem hrPluriharmonicDescent_isProperMap {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S) (hMax : C.IsMaximal (hrBasedRepresentation H x)) :
    IsProperMap (⇑(hrPluriharmonicDescent H S x).map) := by
  have hg : 2 ≤ g := Fact.out
  have : IsManifold 𝓘(ℂ, TeichmullerComplexModel g) ⊤ (TeichmullerSpace g) := hrTeichComplex
  have : SimplyConnectedSpace (TeichmullerSpace g) := hrTeichSimplyConnected
  have : ProperlyDiscontinuousSMul H (TeichmullerSpace g) := hrTeichProper H
  have : ContinuousConstSMul H (TeichmullerSpace g) := hrTeichContinuous H
  have : IsCancelSMul H (TeichmullerSpace g) := hrTeichFree H
  have : LocallyCompactSpace (TeichmullerSpace g) := hrTeichLocallyCompact
  have : ContMDiffConstSMul 𝓘(ℂ, TeichmullerComplexModel g) ⊤ H (TeichmullerSpace g) :=
    hrTeichComplexAction H
  have : IsManifold 𝓘(ℂ, TeichmullerComplexModel g) ⊤ (hrTeichQuotient H) :=
    hrTeichQuotientComplex H
  -- Royden: Teichmüller space is Kobayashi hyperbolic; this descends to `𝓜' = 𝒯 / Γ'`.
  have hT : Complex.IsKobayashiHyperbolic (TeichmullerComplexModel g) (TeichmullerSpace g) :=
    teichmuller_isKobayashiHyperbolic g hg (teichmullerComplexStructure g hg)
  have hY : Complex.IsKobayashiHyperbolic (TeichmullerComplexModel g) (hrTeichQuotient H) :=
    properDescent_hyperbolic_of_covering (hrTeichCovering H).isCoveringMap
      Quotient.mk_surjective (hrTeichProjection_localBiholomorphism H) hT
  refine isProperMap_of_maximal_equivariant_lift (hrSourceCovering H) (hrTeichCovering H)
    TauCeti.isLocalDiffeomorph_quotientMk (hrTeichProjection_localBiholomorphism H) C
    (MonoidHom.id H) x ?_ hY (hrPluriharmonicDescent H S x).lift _ ?_ ?_ ?_
  · -- `hrBasedRepresentation` is the deck identification followed by the inclusion `Γ' ≤ Γ`.
    intro a δ h1
    exact hMax a δ (congrArg H.subtype h1)
  · exact (hrPluriharmonicDescent_holomorphic_or_antiholomorphic H S x).2.imp And.right And.right
  · exact fun a y => hrPluriharmonicDescent_equivariant H S x a y
  · exact (hrPluriharmonicDescent_commutes H S x).symm