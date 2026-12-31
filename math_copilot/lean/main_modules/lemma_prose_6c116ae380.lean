-- lemma_prose_6c116ae380: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_6c116ae380_dc61e84c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- An independent pseudo-Anosov pair in `K` has positive powers in the finite-index
subgroup `H` that are still independent and have the same respective fixed sets in PMF.
Power membership is supplied in `K` by `Subgroup.exists_pow_mem_of_index_ne_zero`. -/
theorem IsIndependentPseudoAnosovPair.exists_powers_mem_of_finiteIndex
    {g : ℕ} [Fact (2 ≤ g)] {H K : Subgroup (MappingClassGroup g)} (hHK : H ≤ K)
    [Subgroup.FiniteIndex (H.subgroupOf K)]
    {a b : MappingClassGroup g} (ha : a ∈ K) (hb : b ∈ K)
    (hab : IsIndependentPseudoAnosovPair (g := g) a b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a ^ m ∈ H ∧ b ^ n ∈ H ∧
      IsIndependentPseudoAnosovPair (g := g) (a ^ m) (b ^ n) ∧
      mcgPMFFixedPoints (g := g) (a ^ m) = mcgPMFFixedPoints (g := g) a ∧
      mcgPMFFixedPoints (g := g) (b ^ n) = mcgPMFFixedPoints (g := g) b := by
  have hpow (f : MappingClassGroup g) (hf : IsPseudoAnosov f) (k : ℕ) (hk : 0 < k) :
      IsPseudoAnosov (f ^ k) := by
    let L (t : ℝ) (z : ℂ) := Complex.mk (t * z.re) (t⁻¹ * z.im)
    have affineComp {c d e : OpenPartialHomeomorph UpperHalfPlane ℂ}
        {F U : UpperHalfPlane → UpperHalfPlane} {x : UpperHalfPlane} {r t : ℝ}
        (hcont : ContinuousAt U x) (hU : IsPseudoAnosovAffineIn c d U (L r) x)
        (hF : IsPseudoAnosovAffineIn d e F (L t) (U x)) :
        IsPseudoAnosovAffineIn c e (F ∘ U) (L (r * t)) x := by
      obtain ⟨s, b, hs, hU⟩ := hU
      obtain ⟨u, a, hu, hF⟩ := hF
      refine ⟨u * s, u * L t b + a, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;> simp
      · filter_upwards [hU, hcont.eventually hF] with y hy hy'
        change e (F (U y)) = _
        rw [hy', hy]
        rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
          apply Complex.ext <;>
          simp [L, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, mul_inv_rev] <;> ring
    obtain ⟨hg, φ, F, S, A, r, hφ, hF, heq, hA, hr, hdeck, hdeckaff, hS, haff⟩ :=
      isPseudoAnosov_iff.mp hf
    let E := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv hg
    have hiter (j : ℕ) : ∃ U : UpperHalfPlane ≃ₜ UpperHalfPlane,
        IsOrientationPreservingHomeomorph U ∧
        (∀ (δ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) (x : UpperHalfPlane),
          U (δ.val • x) = (E.symm ((φ ^ (j + 1)).val (E δ))).val • U x) ∧
        (∀ x, U x ∈ S ↔ x ∈ S) ∧
        (∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source, U x ∈ d.source →
          IsPseudoAnosovAffineIn c d U (L (r ^ (j + 1))) x) := by
      induction j with
      | zero =>
        exact ⟨F, hF, by simpa only [Nat.zero_add, pow_one, E] using heq, hS,
          by simpa only [Nat.zero_add, pow_one, L] using haff⟩
      | succ j ih =>
        obtain ⟨U, hU, heqU, hSU, haffU⟩ := ih
        refine ⟨U.trans F, hU.trans hF, ?_, ?_, ?_⟩
        · intro δ x
          simp only [Homeomorph.trans_apply]
          rw [heqU, heq]
          simp only [← show TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv hg = E from rfl,
            MulEquiv.apply_symm_apply, pow_succ' φ (j + 1), Subgroup.coe_mul, MulAut.mul_apply]
        · intro x
          exact (hS (U x)).trans (hSU x)
        · intro c hc d hd x hx hdx
          have hxS : x ∉ S := fun hs => Set.disjoint_left.mp (hA.1 c hc) hx hs
          obtain ⟨e, he, hxe⟩ := hA.2.1 (U x) (fun hs => hxS ((hSU x).mp hs))
          have h := affineComp U.continuous.continuousAt (haffU c hc e he x hx hxe)
            (haff e he d hd (U x) hxe hdx)
          change IsPseudoAnosovAffineIn c d (⇑F ∘ ⇑U) (L (r ^ ((j + 1) + 1))) x
          simpa only [pow_succ r (j + 1)] using h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨U, hU, heqU, hSU, haffU⟩ := hiter j
    apply isPseudoAnosov_iff.mpr
    refine ⟨hg, φ ^ (j + 1), U, S, A, r ^ (j + 1), ?_, hU, heqU, hA,
      one_lt_pow₀ hr (Nat.succ_ne_zero j), hdeck, hdeckaff, hSU, haffU⟩
    rw [map_pow, hφ]
  have hfixed (f : MappingClassGroup g) (hf : IsPseudoAnosov f) (k : ℕ) (hk : 0 < k) :
      mcgPMFFixedPoints (f ^ k) = mcgPMFFixedPoints f := by
    have h₁ : (mcgPMFFixedPoints f).ncard = 2 := hf.ncard_fixedBy
    have h₂ : (mcgPMFFixedPoints (f ^ k)).ncard = 2 := (hpow f hf k hk).ncard_fixedBy
    symm
    apply Set.eq_of_subset_of_ncard_le _ (by rw [h₁, h₂])
      (Set.finite_of_ncard_ne_zero (h₂.trans_ne (by decide)))
    intro x hx
    change x ∈ MulAction.fixedBy (ProjectiveMeasuredFoliation g) (f ^ k)
    simpa only [zpow_natCast] using MulAction.mem_fixedBy_zpow hx (k : ℤ)
  obtain ⟨m, hm, _, hma⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := H.subgroupOf K) Subgroup.index_ne_zero (⟨a, ha⟩ : K)
  obtain ⟨n, hn, _, hnb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := H.subgroupOf K) Subgroup.index_ne_zero (⟨b, hb⟩ : K)
  obtain ⟨hpa, hpb, hca, hcb, hne⟩ := hab
  have hfa := hfixed a hpa m hm
  have hfb := hfixed b hpb n hn
  refine ⟨m, n, hm, hn, hma, hnb, ?_, hfa, hfb⟩
  refine ⟨hpow a hpa m hm, hpow b hpb n hn, ?_, ?_, ?_⟩
  · rwa [hfa]
  · rwa [hfb]
  · rwa [hfa, hfb]

/-- A finite-index subgroup of a sufficiently large subgroup is sufficiently large. -/
theorem Subgroup.IsSufficientlyLarge.of_finiteIndex
    {g : ℕ} [Fact (2 ≤ g)] {H K : Subgroup (MappingClassGroup g)}
    (hK : Subgroup.IsSufficientlyLarge (g := g) K) (hHK : H ≤ K)
    [Subgroup.FiniteIndex (H.subgroupOf K)] : Subgroup.IsSufficientlyLarge (g := g) H := by
  obtain ⟨a, ha, b, hb, hab⟩ := hK
  obtain ⟨m, n, _, _, hm, hn, hpair, _, _⟩ := hab.exists_powers_mem_of_finiteIndex hHK ha hb
  exact ⟨a ^ m, hm, b ^ n, hn, hpair⟩

/-- Every finite-index subgroup of the mapping class group in genus at least two
is sufficiently large. -/
theorem mcg_finiteIndex_isSufficientlyLarge {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [Subgroup.FiniteIndex H] :
    Subgroup.IsSufficientlyLarge (g := g) H := by
  exact Subgroup.IsSufficientlyLarge.of_finiteIndex mcg_top_isSufficientlyLarge le_top