-- lemma_flat_torus: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_flat_torus_da62c50f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Metric TauCeti

theorem ft_shift {Z : Type*} [MetricSpace Z] (f : ℝ → Z) (g : Z ≃ᵢ Z) (T : ℝ)
    (hf : ∀ θ, f (θ + T) = g (f θ)) : ∀ (n : ℤ) (θ : ℝ), f (θ + T * n) = (g ^ n) (f θ) := by
  intro n
  induction n using Int.induction_on with
  | zero => intro θ; simp
  | succ k ih =>
    intro θ
    rw [show θ + T * (((k:ℤ) + 1 : ℤ) : ℝ) = (θ + T * ((k:ℤ):ℝ)) + T by push_cast; ring, hf, ih,
      add_comm (k : ℤ) 1, zpow_one_add]
    rfl
  | pred k ih =>
    intro θ
    apply g.injective
    rw [← hf, show θ + T * ((-(k:ℤ) - 1 : ℤ) : ℝ) + T = θ + T * ((-(k:ℤ) : ℤ) : ℝ) by push_cast; ring,
      ih]
    show _ = (g * g ^ (-(k:ℤ) - 1)) (f θ)
    rw [← zpow_one_add, show (1:ℤ) + (-(k:ℤ) - 1) = -(k:ℤ) by ring]

theorem ft_tl_le {Z : Type*} [MetricSpace Z] (g : Z ≃ᵢ Z) (z : Z) :
    translationLength g ≤ dist z (g z) := by
  unfold translationLength
  exact csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩ ⟨z, rfl⟩

theorem ft_seg {Z : Type*} [MetricSpace Z] (c : ℝ → Z) (k u v : ℝ) (huv : u ≤ v)
    (hc : ∀ θ ∈ Set.Icc u v, ∀ φ ∈ Set.Icc u v, dist (c θ) (c φ) = k * |θ - φ|) :
    IsGeodesicSegment (fun t => c (u + t * (v - u))) (c u) (c v) := by
  have mem : ∀ s ∈ Set.Icc (0:ℝ) 1, u + s * (v - u) ∈ Set.Icc u v := by
    rintro s ⟨hs0, hs1⟩
    constructor <;> nlinarith
  refine ⟨by simp, by simp, ?_⟩
  intro s hs t ht
  rw [hc _ (mem s hs) _ (mem t ht), hc u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩,
    show u + s * (v - u) - (u + t * (v - u)) = (s - t) * (v - u) by ring, abs_mul,
    abs_sub_comm u v]
  ring

theorem ft_seg_global {Z : Type*} [MetricSpace Z] (c : ℝ → Z) (k u v : ℝ)
    (hc : ∀ θ φ, dist (c θ) (c φ) = k * |θ - φ|) :
    IsGeodesicSegment (fun t => c (u + t * (v - u))) (c u) (c v) := by
  refine ⟨by simp, by simp, ?_⟩
  intro s _ t _
  rw [hc, hc u v, show u + s * (v - u) - (u + t * (v - u)) = (s - t) * (v - u) by ring, abs_mul,
    abs_sub_comm u v]
  ring

theorem ft_mid_unique {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (A B M M' : Z) (r : ℝ)
    (hAB : dist A B = 2 * r) (h1 : dist A M ≤ r) (h2 : dist M B ≤ r)
    (h3 : dist A M' ≤ r) (h4 : dist M' B ≤ r) : M = M' := by
  have t1 := dist_triangle A M B
  have t2 := dist_triangle A M' B
  have e1 : dist A M' = dist A B / 2 := by linarith
  have e2 : dist M' B = dist A B / 2 := by linarith
  have hMA : dist M A = r := by rw [dist_comm]; linarith
  have hMB : dist M B = r := by linarith
  have key := IsCATZeroSpace.dist_sq_le_of_dist_eq_half e1 e2 M
  rw [hMA, hMB, hAB] at key
  have h5 : dist M M' ^ 2 ≤ 0 := by nlinarith
  have h6 : dist M M' = 0 := by nlinarith [dist_nonneg (x := M) (y := M')]
  exact dist_eq_zero.mp h6

theorem ft_line_conv {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (c c' : ℝ → Z) (k k' : ℝ)
    (hc : ∀ θ φ, dist (c θ) (c φ) = k * |θ - φ|) (hc' : ∀ θ φ, dist (c' θ) (c' φ) = k' * |θ - φ|)
    (u v θ : ℝ) (huv : u < v) (hθ : θ ∈ Set.Icc u v) (B : ℝ)
    (hu : dist (c u) (c' u) ≤ B) (hv : dist (c v) (c' v) ≤ B) : dist (c θ) (c' θ) ≤ B := by
  have hvu : 0 < v - u := by linarith
  set t := (θ - u) / (v - u) with ht
  have ht01 : t ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [hθ.1]) hvu.le
    · rw [ht, div_le_one hvu]; linarith [hθ.2]
  have hθ' : u + t * (v - u) = θ := by rw [ht, div_mul_cancel₀ _ hvu.ne']; ring
  have key := IsGeodesicSegment.dist_le_add (ft_seg_global c k u v hc)
    (ft_seg_global c' k' u v hc') ht01
  simp only [hθ'] at key
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht01.2),
    mul_le_mul_of_nonneg_left hv ht01.1]

theorem ft_axis_eq {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (g : Z ≃ᵢ Z) (c c' : ℝ → Z)
    (k : ℝ)
    (hc : ∀ θ, c (θ + 2 * Real.pi) = g (c θ)) (hc' : ∀ θ, c' (θ + 2 * Real.pi) = g (c' θ))
    (hd : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      dist (c θ) (c φ) = k * |θ - φ|)
    (hd' : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      dist (c' θ) (c' φ) = k * |θ - φ|)
    (h0 : c 0 = c' 0) : ∀ θ, c θ = c' θ := by
  have hpi := Real.pi_pos
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by linarith
  have s1 := ft_seg c k 0 (2 * Real.pi) h2pi hd
  have s2 := ft_seg c' k 0 (2 * Real.pi) h2pi hd'
  have e2 : c (2 * Real.pi) = c' (2 * Real.pi) := by
    have a := hc 0
    have b := hc' 0
    simp only [zero_add] at a b
    rw [a, b, h0]
  rw [← h0, ← e2] at s2
  have base : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), c θ = c' θ := by
    intro θ hθ
    have ht : θ / (2 * Real.pi) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg hθ.1 h2pi
      · rw [div_le_one (by linarith)]; exact hθ.2.le
    have q1 := s1.eq_catZeroGeodesic ht
    have q2 := s2.eq_catZeroGeodesic ht
    have e : 0 + θ / (2 * Real.pi) * (2 * Real.pi - 0) = θ := by
      have := Real.pi_pos.ne'
      field_simp
      ring
    simp only [e] at q1 q2
    rw [q1, q2]
  intro θ
  have hf1 := Int.floor_le (θ / (2 * Real.pi))
  have hf2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
  set n := ⌊θ / (2 * Real.pi)⌋ with hn
  have l1 : 2 * Real.pi * n ≤ θ := by
    rw [le_div_iff₀ (by linarith)] at hf1; linarith
  have l2 : θ < 2 * Real.pi * n + 2 * Real.pi := by
    rw [div_lt_iff₀ (by linarith)] at hf2; linarith
  have hθ0 : θ - 2 * Real.pi * n ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
  have r1 := ft_shift c g (2 * Real.pi) hc n (θ - 2 * Real.pi * n)
  have r2 := ft_shift c' g (2 * Real.pi) hc' n (θ - 2 * Real.pi * n)
  rw [sub_add_cancel] at r1 r2
  rw [r1, r2, base _ hθ0]

theorem ft_row {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (g : Z ≃ᵢ Z) (f : ℝ → Z)
    (hf : ∀ x, f (x + 2 * Real.pi) = g (f x))
    (hlip : ∀ x x', dist (f x) (f x') ≤ translationLength g / (2 * Real.pi) * |x - x'|) :
    ∀ x x', dist (f x) (f x') = translationLength g / (2 * Real.pi) * |x - x'| := by
  have hpi := Real.pi_pos
  set k := translationLength g / (2 * Real.pi) with hk
  have hℓ : translationLength g = 2 * Real.pi * k := by
    rw [hk]; field_simp
  have win : ∀ u θ φ, u ≤ θ → θ ≤ φ → φ ≤ u + 2 * Real.pi →
      dist (f θ) (f φ) = k * |θ - φ| := by
    intro u θ φ h1 h2 h3
    apply le_antisymm (hlip θ φ)
    have a1 := ft_tl_le g (f u)
    rw [← hf u] at a1
    have t1 := dist_triangle4 (f u) (f θ) (f φ) (f (u + 2 * Real.pi))
    have b1 := hlip u θ
    have b2 := hlip φ (u + 2 * Real.pi)
    rw [abs_of_nonpos (show u - θ ≤ 0 by linarith)] at b1
    rw [abs_of_nonpos (show φ - (u + 2 * Real.pi) ≤ 0 by linarith)] at b2
    rw [abs_of_nonpos (show θ - φ ≤ 0 by linarith)]
    nlinarith
  have win' : ∀ u, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      dist (f (u + θ)) (f (u + φ)) = k * |θ - φ| := by
    intro u θ hθ φ hφ
    rcases le_total θ φ with h | h
    · rw [win u (u + θ) (u + φ) (by linarith [hθ.1]) (by linarith) (by linarith [hφ.2])]
      congr 2; ring
    · rw [dist_comm, win u (u + φ) (u + θ) (by linarith [hφ.1]) (by linarith)
        (by linarith [hθ.2]), abs_sub_comm]
      congr 2; ring
  intro x x'
  have hmin : f x ∈ minSet g := by
    show dist (f x) (g (f x)) = translationLength g
    rw [← hf x]
    have := win' x 0 ⟨le_rfl, by linarith⟩ (2 * Real.pi) ⟨by linarith, le_rfl⟩
    simp only [add_zero] at this
    rw [this, hℓ, zero_sub, abs_neg, abs_of_pos (by linarith)]
    ring
  obtain ⟨γ, hγ, hsh, hdist⟩ := diskProto_angular hmin
  have eq := ft_axis_eq g (circleReparametrize γ) (fun θ => f (x + θ)) k hsh
    (fun θ => by
      show f (x + (θ + 2 * Real.pi)) = g (f (x + θ))
      rw [← add_assoc, hf])
    (fun θ _ φ _ => hdist θ φ) (fun θ hθ φ hφ => win' x θ hθ φ hφ)
    (by
      show circleReparametrize γ 0 = f (x + 0)
      simp [circleReparametrize, hγ.source])
  have := hdist 0 (x' - x)
  rw [eq 0, eq (x' - x)] at this
  simp only [add_zero] at this
  rw [show x + (x' - x) = x' by ring] at this
  rw [this, show (0:ℝ) - (x' - x) = x - x' by ring]

theorem ft_affine {Z : Type*} [MetricSpace Z] (f : ℝ → Z)
    (hmid : ∀ a b, dist (f a) (f ((a + b) / 2)) = dist (f a) (f b) / 2 ∧
      dist (f ((a + b) / 2)) (f b) = dist (f a) (f b) / 2)
    (L : ℝ) (hL : ∀ a b, dist (f a) (f b) ≤ L * |a - b|) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      dist (f s) (f t) = |s - t| * dist (f 0) (f 1) := by
  set c := dist (f 0) (f 1) with hc
  have hc0 : 0 ≤ c := dist_nonneg
  have adj : ∀ k : ℕ, ∀ i : ℕ, i < 2 ^ k →
      dist (f ((i:ℝ) / 2 ^ k)) (f (((i:ℝ) + 1) / 2 ^ k)) = c / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = 0 := by simpa using hi
      subst this
      simp [hc]
    | succ k ih =>
      intro i hi
      have hi' : i < 2 ^ k * 2 := by rwa [pow_succ] at hi
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · have hm : m < 2 ^ k := by omega
        have := (hmid ((m:ℝ) / 2 ^ k) (((m:ℝ) + 1) / 2 ^ k)).1
        rw [ih m hm] at this
        have e1 : ((2 * m : ℕ) : ℝ) / 2 ^ (k + 1) = (m:ℝ) / 2 ^ k := by
          push_cast; rw [pow_succ]; field_simp; try ring
        have e2 : (((2 * m : ℕ) : ℝ) + 1) / 2 ^ (k + 1) =
            ((m:ℝ) / 2 ^ k + ((m:ℝ) + 1) / 2 ^ k) / 2 := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [e1, e2, this, pow_succ]; ring
      · have hm : m < 2 ^ k := by omega
        have := (hmid ((m:ℝ) / 2 ^ k) (((m:ℝ) + 1) / 2 ^ k)).2
        rw [ih m hm] at this
        have e1 : ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (k + 1) =
            ((m:ℝ) / 2 ^ k + ((m:ℝ) + 1) / 2 ^ k) / 2 := by
          push_cast; rw [pow_succ]; field_simp; ring
        have e2 : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 ^ (k + 1) = ((m:ℝ) + 1) / 2 ^ k := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [e1, e2, this, pow_succ]; ring
  have chain : ∀ k : ℕ, ∀ i j : ℕ, i ≤ j → j ≤ 2 ^ k →
      dist (f ((i:ℝ) / 2 ^ k)) (f ((j:ℝ) / 2 ^ k)) ≤ ((j:ℝ) - i) * (c / 2 ^ k) := by
    intro k i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; simp
    | succ j hij ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := adj k j (by omega)
      have t := dist_triangle (f ((i:ℝ) / 2 ^ k)) (f ((j:ℝ) / 2 ^ k))
        (f (((j + 1 : ℕ) : ℝ) / 2 ^ k))
      push_cast at t ⊢
      linarith
  have grid : ∀ k : ℕ, ∀ i j : ℕ, i ≤ j → j ≤ 2 ^ k →
      dist (f ((i:ℝ) / 2 ^ k)) (f ((j:ℝ) / 2 ^ k)) = ((j:ℝ) - i) * (c / 2 ^ k) := by
    intro k i j hij hj
    apply le_antisymm (chain k i j hij hj)
    have a1 := chain k 0 i (Nat.zero_le _) (hij.trans hj)
    have a2 := chain k j (2 ^ k) hj le_rfl
    have t := dist_triangle4 (f (((0:ℕ):ℝ) / 2 ^ k)) (f ((i:ℝ) / 2 ^ k)) (f ((j:ℝ) / 2 ^ k))
      (f (((2 ^ k : ℕ) : ℝ) / 2 ^ k))
    have e0 : ((0:ℕ):ℝ) / 2 ^ k = 0 := by simp
    have e1 : ((2 ^ k : ℕ):ℝ) / 2 ^ k = 1 := by push_cast; exact div_self (by positivity)
    have e3 : ((2 ^ k : ℕ):ℝ) * (c / 2 ^ k) = c := by
      push_cast; field_simp
    rw [e0, e1] at t
    rw [e0] at a1
    rw [e1] at a2
    rw [← hc] at t
    simp only [Nat.cast_zero, sub_zero] at a1
    nlinarith
  have grid' : ∀ k : ℕ, ∀ i j : ℕ, i ≤ 2 ^ k → j ≤ 2 ^ k →
      dist (f ((i:ℝ) / 2 ^ k)) (f ((j:ℝ) / 2 ^ k)) = |(i:ℝ) / 2 ^ k - (j:ℝ) / 2 ^ k| * c := by
    intro k i j hi hj
    have hk : (0:ℝ) < 2 ^ k := by positivity
    rcases le_total i j with h | h
    · rw [grid k i j h hj]
      have : ((i:ℝ) / 2 ^ k - (j:ℝ) / 2 ^ k) = -(((j:ℝ) - i) / 2 ^ k) := by ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast (sub_nonneg.mpr
        (show (i:ℝ) ≤ j by exact_mod_cast h))) hk.le)]
      ring
    · rw [dist_comm, grid k j i h hi]
      have : ((i:ℝ) / 2 ^ k - (j:ℝ) / 2 ^ k) = (((i:ℝ) - j) / 2 ^ k) := by ring
      rw [this, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (show (j:ℝ) ≤ i by exact_mod_cast h))
        hk.le)]
      ring
  intro s hs t ht
  by_contra hne
  set X := |dist (f s) (f t) - |s - t| * c| with hX
  have hXpos : 0 < X := abs_pos.mpr (sub_ne_zero.mpr hne)
  have approx : ∀ a b ε : ℝ, |s - a| ≤ ε → |t - b| ≤ ε → dist (f a) (f b) = |a - b| * c →
      X ≤ 2 * (|L| + c) * ε := by
    intro a b ε h1 h2 h3
    have l1 : dist (f s) (f a) ≤ |L| * ε :=
      (hL s a).trans ((mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg L)))
    have l2 : dist (f t) (f b) ≤ |L| * ε :=
      (hL t b).trans ((mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg L)))
    have t1 := dist_triangle4 (f s) (f a) (f b) (f t)
    have t2 := dist_triangle4 (f a) (f s) (f t) (f b)
    rw [dist_comm (f b) (f t)] at t1
    rw [dist_comm (f a) (f s)] at t2
    have q1 : |a - b| ≤ |s - t| + 2 * ε := by
      have u1 := abs_sub_le a s b
      have u2 := abs_sub_le s t b
      rw [abs_sub_comm a s] at u1
      linarith
    have q2 : |s - t| ≤ |a - b| + 2 * ε := by
      have u1 := abs_sub_le s a t
      have u2 := abs_sub_le a b t
      rw [abs_sub_comm b t] at u2
      linarith
    have m1 := mul_le_mul_of_nonneg_right q1 hc0
    have m2 := mul_le_mul_of_nonneg_right q2 hc0
    rw [hX, abs_le]
    constructor <;> nlinarith
  have bound : ∀ k : ℕ, X ≤ 2 * (|L| + c) * (1 / 2 ^ k) := by
    intro k
    have hk : (0:ℝ) < 2 ^ k := by positivity
    have hi1 : ((⌊s * 2 ^ k⌋₊ : ℕ) : ℝ) ≤ s * 2 ^ k := Nat.floor_le (by nlinarith [hs.1])
    have hi2 : s * 2 ^ k < ((⌊s * 2 ^ k⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj1 : ((⌊t * 2 ^ k⌋₊ : ℕ) : ℝ) ≤ t * 2 ^ k := Nat.floor_le (by nlinarith [ht.1])
    have hj2 : t * 2 ^ k < ((⌊t * 2 ^ k⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi : ⌊s * 2 ^ k⌋₊ ≤ 2 ^ k := by
      have : ((⌊s * 2 ^ k⌋₊ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by push_cast; nlinarith [hs.2]
      exact_mod_cast this
    have hj : ⌊t * 2 ^ k⌋₊ ≤ 2 ^ k := by
      have : ((⌊t * 2 ^ k⌋₊ : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by push_cast; nlinarith [ht.2]
      exact_mod_cast this
    have close : ∀ (r : ℝ) (n : ℕ), (n:ℝ) ≤ r * 2 ^ k → r * 2 ^ k < n + 1 →
        |r - (n:ℝ) / 2 ^ k| ≤ 1 / 2 ^ k := by
      intro r n h1 h2
      rw [abs_le]
      constructor
      · have h3 : (n:ℝ) / 2 ^ k ≤ r := by rw [div_le_iff₀ hk]; exact h1
        have h4 : (0:ℝ) ≤ 1 / 2 ^ k := by positivity
        have h5 := sub_nonneg.mpr h3
        linarith
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk]; linarith
    exact approx _ _ _ (close s _ hi1 hi2) (close t _ hj1 hj2) (grid' k _ _ hi hj)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (|L| + c) / X) one_lt_two
  have hk0 : (0:ℝ) < 2 ^ k := by positivity
  have b := bound k
  rw [div_lt_iff₀ hXpos] at hk
  have : 2 * (|L| + c) * (1 / 2 ^ k) < X := by
    rw [mul_one_div, div_lt_iff₀ hk0]; linarith
  linarith

theorem ft_geod_seg {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (x y : Z) :
    IsGeodesicSegment (catZeroGeodesic x y) x y := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have e : ∀ t ∈ Set.Icc (0:ℝ) 1, catZeroGeodesic x y t = γ t :=
    fun t ht => (hγ.eq_catZeroGeodesic ht).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [e 0 ⟨le_rfl, zero_le_one⟩, hγ.source]
  · rw [e 1 ⟨zero_le_one, le_rfl⟩, hγ.target]
  · intro s hs t ht
    rw [e s hs, e t ht]
    exact hγ.dist_eq s hs t ht

theorem ft_iso_seg {Z : Type*} [MetricSpace Z] (g : Z ≃ᵢ Z) {γ : ℝ → Z} {x y : Z}
    (hγ : IsGeodesicSegment γ x y) : IsGeodesicSegment (fun t => g (γ t)) (g x) (g y) :=
  ⟨by simp [hγ.source], by simp [hγ.target], fun s hs t ht => by
    simp only [g.dist_eq]; exact hγ.dist_eq s hs t ht⟩

theorem ft_minSet_convex {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (g : Z ≃ᵢ Z) (z w : Z)
    (hz : z ∈ minSet g) (hw : w ∈ minSet g) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    catZeroGeodesic z w t ∈ minSet g := by
  have hs := ft_geod_seg z w
  have key : dist (catZeroGeodesic z w t) (g (catZeroGeodesic z w t)) ≤
      (1 - t) * dist z (g z) + t * dist w (g w) :=
    IsGeodesicSegment.dist_le_add hs (ft_iso_seg g hs) ht
  have hz' : dist z (g z) = translationLength g := hz
  have hw' : dist w (g w) = translationLength g := hw
  rw [hz', hw'] at key
  show dist _ _ = translationLength g
  apply le_antisymm
  · linarith
  · exact ft_tl_le g _

theorem ft_minSet_closed {Z : Type*} [MetricSpace Z] (g : Z ≃ᵢ Z) : IsClosed (minSet g) := by
  show IsClosed {x | dist x (g x) = translationLength g}
  exact isClosed_eq (continuous_id.dist g.continuous) continuous_const

theorem ft_nearest_exists {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (C : Set Z) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : ∀ z ∈ C, ∀ w ∈ C, catZeroGeodesic z w (1/2) ∈ C) (x : Z) :
    ∃ p ∈ C, ∀ c ∈ C, dist x p ≤ dist x c := by
  set D := Metric.infDist x C with hD
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  have hseq : ∀ n : ℕ, ∃ p ∈ C, dist x p < D + 1 / ((n:ℝ) + 1) := by
    intro n
    have : D < D + 1 / ((n:ℝ) + 1) := by
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
    obtain ⟨p, hp, hpd⟩ := (Metric.infDist_lt_iff hne).mp this
    exact ⟨p, hp, hpd⟩
  choose p hpC hpd using hseq
  have hlow : ∀ z ∈ C, D ≤ dist x z := fun z hz => Metric.infDist_le_dist_of_mem hz
  have est : ∀ n m : ℕ, dist (p n) (p m) ^ 2 ≤
      2 * dist x (p n) ^ 2 + 2 * dist x (p m) ^ 2 - 4 * D ^ 2 := by
    intro n m
    have hs := ft_geod_seg (p n) (p m)
    have e1 : dist (p n) (catZeroGeodesic (p n) (p m) (1/2)) = dist (p n) (p m) / 2 := by
      have := hs.dist_eq 0 ⟨le_rfl, zero_le_one⟩ (1/2) ⟨by norm_num, by norm_num⟩
      rw [hs.source] at this
      rw [this, show |(0:ℝ) - 1/2| = 1/2 by norm_num]; ring
    have e2 : dist (catZeroGeodesic (p n) (p m) (1/2)) (p m) = dist (p n) (p m) / 2 := by
      have := hs.dist_eq (1/2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
      rw [hs.target] at this
      rw [this, show |(1:ℝ)/2 - 1| = 1/2 by norm_num]; ring
    have key := IsCATZeroSpace.dist_sq_le_of_dist_eq_half e1 e2 x
    have hm := hlow _ (hconv _ (hpC n) _ (hpC m))
    have : D ^ 2 ≤ dist x (catZeroGeodesic (p n) (p m) (1/2)) ^ 2 := by nlinarith
    linarith
  have hcauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * D + 4) / ε ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    have hN1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hε2 : 0 < ε ^ 2 := by positivity
    set δ := 1 / ((N:ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_one hN1]; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
    have hn' : 1 / ((n:ℝ) + 1) ≤ δ := by
      rw [hδ]
      apply one_div_le_one_div_of_le hN1
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have a1 := hpd n
    have a2 := hpd N
    have b1 := hlow _ (hpC n)
    have b2 := hlow _ (hpC N)
    have h := est n N
    have c1 : dist x (p n) < D + δ := by linarith
    have sq1 : dist x (p n) ^ 2 ≤ (D + δ) ^ 2 := by nlinarith
    have sq2 : dist x (p N) ^ 2 ≤ (D + δ) ^ 2 := by nlinarith
    have hlt : (8 * D + 4) * δ < ε ^ 2 := by
      rw [hδ, mul_one_div, div_lt_iff₀ hN1]
      rw [div_lt_iff₀ hε2] at hN
      nlinarith
    have hδδ : δ ^ 2 ≤ δ := by nlinarith
    have : dist (p n) (p N) ^ 2 < ε ^ 2 := by nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hqC : q ∈ C := hcl.mem_of_tendsto hq (Filter.Eventually.of_forall hpC)
  refine ⟨q, hqC, fun c hc => ?_⟩
  have h1 : Filter.Tendsto (fun n => dist x (p n)) Filter.atTop (nhds (dist x q)) :=
    tendsto_const_nhds.dist hq
  have h2 : Filter.Tendsto (fun n : ℕ => D + 1 / ((n:ℝ) + 1)) Filter.atTop (nhds (D + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 : dist x q ≤ D + 0 := le_of_tendsto_of_tendsto' h1 h2 (fun n => (hpd n).le)
  linarith [hlow c hc]

theorem ft_nearest_ineq {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] (C : Set Z)
    (hconv : ∀ z ∈ C, ∀ w ∈ C, ∀ t ∈ Set.Icc (0:ℝ) 1, catZeroGeodesic z w t ∈ C)
    (x p q : Z) (hp : p ∈ C) (hq : q ∈ C) (hmin : ∀ c ∈ C, dist x p ≤ dist x c) :
    dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 := by
  have hs := ft_geod_seg p q
  have mem : ∀ k : ℕ, (1:ℝ) / 2 ^ k ∈ Set.Icc (0:ℝ) 1 := by
    intro k
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have dpm : ∀ k : ℕ, dist p (catZeroGeodesic p q (1 / 2 ^ k)) = dist p q / 2 ^ k := by
    intro k
    have := hs.dist_eq 0 ⟨le_rfl, zero_le_one⟩ _ (mem k)
    rw [hs.source] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg (mem k).1]; ring
  have dmm : ∀ k : ℕ, dist (catZeroGeodesic p q (1 / 2 ^ (k+1))) (catZeroGeodesic p q (1 / 2 ^ k))
      = dist p q / 2 ^ (k+1) := by
    intro k
    have := hs.dist_eq _ (mem (k+1)) _ (mem k)
    rw [this, show (1:ℝ) / 2 ^ (k+1) - 1 / 2 ^ k = -(1 / 2 ^ (k+1)) by rw [pow_succ]; ring,
      abs_neg, abs_of_nonneg (mem (k+1)).1]
    ring
  have claim : ∀ k : ℕ, dist x q ^ 2 - dist x p ^ 2 ≥
      2 ^ k * (dist x (catZeroGeodesic p q (1 / 2 ^ k)) ^ 2 - dist x p ^ 2) +
        dist p q ^ 2 * (1 - 1 / 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, div_one, one_mul, sub_self, mul_zero, add_zero]
      rw [show catZeroGeodesic p q 1 = q from hs.target]
    | succ k ih =>
      have e1 : dist p (catZeroGeodesic p q (1 / 2 ^ (k+1))) =
          dist p (catZeroGeodesic p q (1 / 2 ^ k)) / 2 := by
        rw [dpm, dpm, pow_succ, div_div]
      have e2 : dist (catZeroGeodesic p q (1 / 2 ^ (k+1))) (catZeroGeodesic p q (1 / 2 ^ k)) =
          dist p (catZeroGeodesic p q (1 / 2 ^ k)) / 2 := by
        rw [dmm, dpm, pow_succ, div_div]
      have key := IsCATZeroSpace.dist_sq_le_of_dist_eq_half e1 e2 x
      rw [dpm k] at key
      have ha : (0:ℝ) < 2 ^ k := by positivity
      have hpow : (2:ℝ) ^ (k+1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hinv : (1:ℝ) / 2 ^ (k+1) = (1 / 2 ^ k) / 2 := by rw [hpow]; field_simp
      have hw : 2 ^ k * (dist p q / 2 ^ k) ^ 2 = dist p q ^ 2 * (1 / 2 ^ k) := by
        field_simp
      have km := mul_le_mul_of_nonneg_left key ha.le
      rw [hinv] at km ⊢
      rw [hpow]
      nlinarith [km, hw, ih]
  have lower : ∀ k : ℕ, dist x q ^ 2 - dist x p ^ 2 ≥ dist p q ^ 2 * (1 - 1 / 2 ^ k) := by
    intro k
    have h1 := claim k
    have h2 := hmin _ (hconv _ hp _ hq _ (mem k))
    have h3 : dist x p ^ 2 ≤ dist x (catZeroGeodesic p q (1 / 2 ^ k)) ^ 2 := by
      nlinarith [dist_nonneg (x := x) (y := p)]
    have h4 : 0 ≤ 2 ^ k * (dist x (catZeroGeodesic p q (1 / 2 ^ k)) ^ 2 - dist x p ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  by_contra hcon
  have hδ : 0 < dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2 := by linarith [not_le.mp hcon]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (dist p q ^ 2 / (dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2)) one_lt_two
  rw [div_lt_iff₀ hδ] at hk
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  have : dist p q ^ 2 * (1 / 2 ^ k) < dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2 := by
    rw [mul_one_div, div_lt_iff₀ h2k]; linarith
  have := lower k
  nlinarith

theorem ft_quadrilateral {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    (first second third fourth : Z) :
    dist first second ^ 2 + dist third fourth ^ 2 ≤
      dist first third ^ 2 + dist second third ^ 2 +
        dist first fourth ^ 2 + dist second fourth ^ 2 := by
  let middle := catZeroGeodesic first second (1 / 2)
  have segment := ft_geod_seg first second
  have half_mem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have third_bound := segment.dist_sq_le third half_mem
  have fourth_bound := segment.dist_sq_le fourth half_mem
  change dist third middle ^ 2 ≤ _ at third_bound
  change dist fourth middle ^ 2 ≤ _ at fourth_bound
  have triangle : dist third fourth ≤ dist third middle + dist fourth middle := by
    rw [dist_comm fourth middle]
    exact dist_triangle third middle fourth
  have squared := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 triangle
  have diagonal_bound : dist third fourth ^ 2 ≤
      2 * dist third middle ^ 2 + 2 * dist fourth middle ^ 2 := by
    nlinarith [sq_nonneg (dist third middle - dist fourth middle)]
  rw [dist_comm third first, dist_comm third second] at third_bound
  rw [dist_comm fourth first, dist_comm fourth second] at fourth_bound
  linarith

theorem ft_common_min {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I₁ I₂ : Z ≃ᵢ Z} (hcomm : Commute I₁ I₂) (h₁ : IsSemisimple I₁) (h₂ : IsSemisimple I₂) :
    ∃ P, P ∈ minSet I₁ ∧ P ∈ minSet I₂ := by
  have hc : ∀ z, I₁ (I₂ z) = I₂ (I₁ z) := fun z => congrArg (fun F : Z ≃ᵢ Z => F z) hcomm.eq
  have conv : ∀ z ∈ minSet I₁, ∀ w ∈ minSet I₁, ∀ t ∈ Set.Icc (0:ℝ) 1,
      catZeroGeodesic z w t ∈ minSet I₁ :=
    fun z hz w hw t ht => ft_minSet_convex I₁ z w hz hw t ht
  obtain ⟨x, hx⟩ := h₂
  obtain ⟨p, hp, hpmin⟩ := ft_nearest_exists (minSet I₁) h₁ (ft_minSet_closed I₁)
    (fun z hz w hw => conv z hz w hw _ ⟨by norm_num, by norm_num⟩) x
  have inv1 : ∀ z ∈ minSet I₁, I₂ z ∈ minSet I₁ := by
    intro z hz
    show dist (I₂ z) (I₁ (I₂ z)) = translationLength I₁
    rw [hc, I₂.dist_eq]; exact hz
  have inv2 : ∀ z ∈ minSet I₁, I₂.symm z ∈ minSet I₁ := by
    intro z hz
    show dist (I₂.symm z) (I₁ (I₂.symm z)) = translationLength I₁
    rw [← I₂.dist_eq, ← hc, I₂.apply_symm_apply]; exact hz
  have hpmin2 : ∀ c ∈ minSet I₁, dist (I₂ x) (I₂ p) ≤ dist (I₂ x) c := by
    intro c hcm
    rw [I₂.dist_eq, ← I₂.apply_symm_apply c, I₂.dist_eq]
    exact hpmin _ (inv2 c hcm)
  have A := ft_nearest_ineq (minSet I₁) conv x p (I₂ p) hp (inv1 p hp) hpmin
  have B := ft_nearest_ineq (minSet I₁) conv (I₂ x) (I₂ p) p (inv1 p hp) hp hpmin2
  have Q := ft_quadrilateral x (I₂ p) (I₂ x) p
  have hx' : dist x (I₂ x) = translationLength I₂ := hx
  have hge := ft_tl_le I₂ p
  have hℓ0 : 0 ≤ translationLength I₂ := by rw [← hx']; exact dist_nonneg
  rw [dist_comm (I₂ p) p] at B
  rw [hx', dist_comm (I₂ p) (I₂ x), dist_comm (I₂ p) p] at Q
  have hd : dist p (I₂ p) ^ 2 ≤ translationLength I₂ ^ 2 := by linarith
  refine ⟨p, hp, ?_⟩
  show dist p (I₂ p) = translationLength I₂
  exact le_antisymm ((sq_le_sq₀ dist_nonneg hℓ0).1 hd) hge

theorem ft_flat {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z] {I₁ I₂ : Z ≃ᵢ Z}
    (hcomm : Commute I₁ I₂) (P : Z) (hP1 : P ∈ minSet I₁) (hP2 : P ∈ minSet I₂) :
    ∃ h : ℝ × ℝ → Z,
      (∀ (m n : ℤ) (x y : ℝ),
        h (x + (2 * Real.pi) * (m : ℝ), y + (2 * Real.pi) * (n : ℝ)) =
          (I₁ ^ m * I₂ ^ n) (h (x, y))) ∧
      (∀ p q : ℝ × ℝ,
        IsGeodesicSegment (fun t : ℝ => h ((1 - t) • p + t • q)) (h p) (h q)) ∧
      (∀ x x' y : ℝ,
        dist (h (x, y)) (h (x', y)) = translationLength I₁ * |x - x'| / (2 * Real.pi)) ∧
      (∀ x y y' : ℝ,
        dist (h (x, y)) (h (x, y')) = translationLength I₂ * |y - y'| / (2 * Real.pi)) := by
  classical
  have hpi := Real.pi_pos
  have hc : ∀ z, I₁ (I₂ z) = I₂ (I₁ z) := fun z => congrArg (fun F : Z ≃ᵢ Z => F z) hcomm.eq
  have hcz : ∀ (n : ℤ) z, (I₁ ^ n) (I₂ z) = I₂ ((I₁ ^ n) z) := fun n z =>
    congrArg (fun F : Z ≃ᵢ Z => F z) (hcomm.zpow_left n).eq
  obtain ⟨γ₁, hγ₁, ha_sh, ha_d⟩ := diskProto_angular hP1
  set a := circleReparametrize γ₁ with ha
  set k₁ := translationLength I₁ / (2 * Real.pi) with hk₁
  set k₂ := translationLength I₂ / (2 * Real.pi) with hk₂
  have ha0 : a 0 = P := by simp [ha, circleReparametrize, hγ₁.source]
  have ha_int : ∀ n : ℤ, a (2 * Real.pi * n) = (I₁ ^ n) P := by
    intro n
    have := ft_shift a I₁ (2 * Real.pi) ha_sh n 0
    rwa [zero_add, ha0] at this
  have bigN : ∀ y : ℝ, ∃ N : ℕ, 2 * Real.pi * ((-(N:ℤ) : ℤ) : ℝ) < 2 * Real.pi * ((N:ℤ) : ℝ) ∧
      y ∈ Set.Icc (2 * Real.pi * ((-(N:ℤ) : ℤ) : ℝ)) (2 * Real.pi * ((N:ℤ) : ℝ)) := by
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt (|y| / (2 * Real.pi))
    have hNpos : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg (abs_nonneg y) (by linarith)) hN
    have hy : |y| < 2 * Real.pi * N := by rw [div_lt_iff₀ (by linarith)] at hN; linarith
    refine ⟨N, ?_, ?_, ?_⟩
    · push_cast; nlinarith
    · push_cast; linarith [neg_abs_le y]
    · push_cast; linarith [le_abs_self y]
  have haMin : ∀ x, a x ∈ minSet I₂ := by
    intro x
    obtain ⟨N, hN1, hN2⟩ := bigN x
    have bnd : ∀ n : ℤ, dist (a (2 * Real.pi * n)) (I₂ (a (2 * Real.pi * n))) ≤
        translationLength I₂ := by
      intro n
      rw [ha_int, ← hcz, (I₁ ^ n).dist_eq]
      exact le_of_eq hP2
    have key := ft_line_conv a (fun θ => I₂ (a θ)) k₁ k₁ ha_d
      (fun θ φ => by simp only [I₂.dist_eq]; exact ha_d θ φ) _ _ x hN1 hN2
      (translationLength I₂) (bnd _) (bnd _)
    show dist (a x) (I₂ (a x)) = translationLength I₂
    exact le_antisymm key (ft_tl_le I₂ _)
  let A₂ : Z → ℝ → Z := fun z => if hz : z ∈ minSet I₂ then
    circleReparametrize (Classical.choose (diskProto_angular hz)) else fun _ => z
  have A₂spec : ∀ z, z ∈ minSet I₂ → A₂ z 0 = z ∧
      (∀ θ, A₂ z (θ + 2 * Real.pi) = I₂ (A₂ z θ)) ∧
      ∀ θ φ, dist (A₂ z θ) (A₂ z φ) = k₂ * |θ - φ| := by
    intro z hz
    have hs := Classical.choose_spec (diskProto_angular hz)
    dsimp only [A₂]
    rw [dif_pos hz]
    refine ⟨?_, hs.2.1, hs.2.2⟩
    unfold circleReparametrize
    rw [zero_div]
    exact hs.1.source
  let h : ℝ × ℝ → Z := fun p => A₂ (a p.1) p.2
  have col : ∀ x y y', dist (h (x, y)) (h (x, y')) = k₂ * |y - y'| :=
    fun x y y' => (A₂spec _ (haMin x)).2.2 y y'
  have colsh : ∀ x y, h (x, y + 2 * Real.pi) = I₂ (h (x, y)) :=
    fun x y => (A₂spec _ (haMin x)).2.1 y
  have h0 : ∀ x, h (x, 0) = a x := fun x => (A₂spec _ (haMin x)).1
  have rowsh : ∀ x y, h (x + 2 * Real.pi, y) = I₁ (h (x, y)) := by
    intro x y
    exact ft_axis_eq I₂ (fun θ => h (x + 2 * Real.pi, θ)) (fun θ => I₁ (h (x, θ))) k₂
      (fun θ => colsh _ θ)
      (fun θ => by
        show I₁ (h (x, θ + 2 * Real.pi)) = I₂ (I₁ (h (x, θ)))
        rw [colsh, hc])
      (fun θ _ φ _ => col _ θ φ)
      (fun θ _ φ _ => by
        show dist (I₁ (h (x, θ))) (I₁ (h (x, φ))) = _
        rw [I₁.dist_eq]; exact col x θ φ)
      (by
        show h (x + 2 * Real.pi, 0) = I₁ (h (x, 0))
        rw [h0, h0, ha_sh]) y
  have rowlip : ∀ x x' y, dist (h (x, y)) (h (x', y)) ≤ k₁ * |x - x'| := by
    intro x x' y
    obtain ⟨N, hN1, hN2⟩ := bigN y
    have bnd : ∀ n : ℤ, dist (h (x, 2 * Real.pi * n)) (h (x', 2 * Real.pi * n)) ≤
        k₁ * |x - x'| := by
      intro n
      have e := ft_shift (fun θ => h (x, θ)) I₂ (2 * Real.pi) (fun θ => colsh x θ) n 0
      have e' := ft_shift (fun θ => h (x', θ)) I₂ (2 * Real.pi) (fun θ => colsh x' θ) n 0
      simp only [zero_add] at e e'
      rw [e, e', (I₂ ^ n).dist_eq, h0, h0]
      exact (ha_d x x').le
    exact ft_line_conv (fun θ => h (x, θ)) (fun θ => h (x', θ)) k₂ k₂ (col x) (col x') _ _ y
      hN1 hN2 (k₁ * |x - x'|) (bnd _) (bnd _)
  have rowex : ∀ x x' y, dist (h (x, y)) (h (x', y)) = k₁ * |x - x'| :=
    fun x x' y => ft_row I₁ (fun θ => h (θ, y)) (fun θ => rowsh θ y)
      (fun θ θ' => rowlip θ θ' y) x x'
  have lip : ∀ x y x' y', dist (h (x, y)) (h (x', y')) ≤ k₁ * |x - x'| + k₂ * |y - y'| := by
    intro x y x' y'
    have := dist_triangle (h (x, y)) (h (x', y)) (h (x', y'))
    rw [rowex, col] at this
    exact this
  have mid : ∀ x0 y0 x1 y1 : ℝ,
      dist (h (x0, y0)) (h ((x0 + x1) / 2, (y0 + y1) / 2)) = dist (h (x0, y0)) (h (x1, y1)) / 2 ∧
      dist (h ((x0 + x1) / 2, (y0 + y1) / 2)) (h (x1, y1)) = dist (h (x0, y0)) (h (x1, y1)) / 2 := by
    intro x0 y0 x1 y1
    have hs := ft_geod_seg (h (x0, y0)) (h (x1, y1))
    have σ1 := ft_seg_global (fun θ => h (x0, θ)) k₂ y0 y1 (col x0)
    have σ2 := ft_seg_global (fun θ => h (x1, θ)) k₂ y0 y1 (col x1)
    have half : (1:ℝ) / 2 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have d1 := IsGeodesicSegment.dist_le_add hs σ1 half
    have d2 := IsGeodesicSegment.dist_le_add hs σ2 half
    have eym : y0 + 1 / 2 * (y1 - y0) = (y0 + y1) / 2 := by ring
    simp only [eym] at d1 d2
    rw [dist_self, dist_comm (h (x1, y1)) (h (x0, y1)), rowex x0 x1 y1] at d1
    rw [dist_self, rowex x0 x1 y0] at d2
    have eq := ft_mid_unique (h (x0, (y0 + y1) / 2)) (h (x1, (y0 + y1) / 2))
      (catZeroGeodesic (h (x0, y0)) (h (x1, y1)) (1 / 2)) (h ((x0 + x1) / 2, (y0 + y1) / 2))
      (k₁ * |x0 - x1| / 2)
      (by rw [rowex]; ring)
      (by rw [dist_comm]; linarith)
      (by linarith)
      (by
        rw [rowex, show x0 - (x0 + x1) / 2 = (x0 - x1) / 2 by ring, abs_div, abs_two]
        apply le_of_eq; ring)
      (by
        rw [rowex, show (x0 + x1) / 2 - x1 = (x0 - x1) / 2 by ring, abs_div, abs_two]
        apply le_of_eq; ring)
    rw [← eq]
    have q1 := hs.dist_eq 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) half
    have q2 := hs.dist_eq (1 / 2) half 1 ⟨zero_le_one, le_rfl⟩
    rw [hs.source] at q1
    rw [hs.target] at q2
    rw [q1, q2, show |(0:ℝ) - 1 / 2| = 1 / 2 by norm_num, show |(1:ℝ) / 2 - 1| = 1 / 2 by norm_num]
    constructor <;> ring
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro m n x y
    have e1 := ft_shift (fun θ => h (x, θ)) I₂ (2 * Real.pi) (colsh x) n y
    have e2 := ft_shift (fun θ => h (θ, y + 2 * Real.pi * n)) I₁ (2 * Real.pi)
      (fun θ => rowsh θ _) m x
    rw [e2, e1]
    rfl
  · intro p q
    have hfe : ∀ t : ℝ, h ((1 - t) • p + t • q) =
        h ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) := by
      intro t
      rw [show (1 - t) • p + t • q = ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) from
        Prod.ext (by simp) (by simp)]
    set f := fun t : ℝ => h ((1 - t) • p + t • q) with hf
    have hfe' : ∀ t, f t = h ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) := hfe
    have hmid : ∀ a b, dist (f a) (f ((a + b) / 2)) = dist (f a) (f b) / 2 ∧
        dist (f ((a + b) / 2)) (f b) = dist (f a) (f b) / 2 := by
      intro a b
      simp only [hfe']
      have := mid ((1 - a) * p.1 + a * q.1) ((1 - a) * p.2 + a * q.2)
        ((1 - b) * p.1 + b * q.1) ((1 - b) * p.2 + b * q.2)
      rw [show (1 - (a + b) / 2) * p.1 + (a + b) / 2 * q.1 =
          ((1 - a) * p.1 + a * q.1 + ((1 - b) * p.1 + b * q.1)) / 2 by ring,
        show (1 - (a + b) / 2) * p.2 + (a + b) / 2 * q.2 =
          ((1 - a) * p.2 + a * q.2 + ((1 - b) * p.2 + b * q.2)) / 2 by ring]
      exact this
    have hL : ∀ a b, dist (f a) (f b) ≤ (k₁ * |p.1 - q.1| + k₂ * |p.2 - q.2|) * |a - b| := by
      intro a b
      simp only [hfe']
      refine (lip _ _ _ _).trans (le_of_eq ?_)
      rw [show (1 - a) * p.1 + a * q.1 - ((1 - b) * p.1 + b * q.1) = (a - b) * (q.1 - p.1) by ring,
        show (1 - a) * p.2 + a * q.2 - ((1 - b) * p.2 + b * q.2) = (a - b) * (q.2 - p.2) by ring,
        abs_mul, abs_mul, abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]
      ring
    have hf0 : f 0 = h p := by simp [hf]
    have hf1 : f 1 = h q := by simp [hf]
    have aff := ft_affine f hmid _ hL
    refine ⟨hf0, hf1, fun s hs t ht => ?_⟩
    rw [aff s hs t ht, hf0, hf1]
  · intro x x' y
    rw [rowex, hk₁]; ring
  · intro x y y'
    rw [col, hk₂]; ring

/-- A commuting semisimple pair admits an equivariant flat map, allowing collapsed
 directions. The line-segment condition uses the affine parameter in the domain. -/
theorem exists_equivariant_flat_torus_map {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {I₁ I₂ : Z ≃ᵢ Z}
    (hcomm : Commute I₁ I₂) (h₁ : IsSemisimple I₁) (h₂ : IsSemisimple I₂) :
    ∃ h : ℝ × ℝ → Z,
      (∀ (m n : ℤ) (x y : ℝ),
        h (x + (2 * Real.pi) * (m : ℝ), y + (2 * Real.pi) * (n : ℝ)) =
          (I₁ ^ m * I₂ ^ n) (h (x, y))) ∧
      (∀ p q : ℝ × ℝ,
        IsGeodesicSegment (fun t : ℝ => h ((1 - t) • p + t • q)) (h p) (h q)) ∧
      (∀ x x' y : ℝ,
        dist (h (x, y)) (h (x', y)) = translationLength I₁ * |x - x'| / (2 * Real.pi)) ∧
      (∀ x y y' : ℝ,
        dist (h (x, y)) (h (x, y')) = translationLength I₂ * |y - y'| / (2 * Real.pi)) := by
  obtain ⟨P, hP1, hP2⟩ := ft_common_min hcomm h₁ h₂
  exact ft_flat hcomm P hP1 hP2
/-
/-

#print Metric.IsSemisimple
#print Metric.translationLength
#print TauCeti.IsGeodesicSegment
#print Metric.minSet
#print Metric.IsElliptic
#print TauCeti.IsCATZeroSpace
#print TauCeti.catZeroGeodesic
#print circleReparametrize
#check @diskProto_angular
example : True := by
  have := @Metric.minSet
  trivial
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b c d : X) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (TauCeti.catZeroGeodesic a b t) (TauCeti.catZeroGeodesic c d t) ≤ (1 - t) * dist a c + t * dist b d := by
  exact?
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b : X) (γ : ℝ → X) (h : TauCeti.IsGeodesicSegment γ a b) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    γ t = TauCeti.catZeroGeodesic a b t := by
  exact?
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b c : X) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (TauCeti.catZeroGeodesic a b t) (TauCeti.catZeroGeodesic a c t) ≤ t * dist b c := by
  exact?
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b c : X) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist c (TauCeti.catZeroGeodesic a b t) ^ 2 ≤ (1 - t) * dist c a ^ 2 + t * dist c b ^ 2 - t * (1 - t) * dist a b ^ 2 := by
  exact?
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b c d : X) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (TauCeti.catZeroGeodesic a b t) (TauCeti.catZeroGeodesic c d t) ≤ (1 - t) * dist a c + t * dist b d := by
  apply?
open TauCeti in
#check @IsGeodesicSegment.dist_le_add
open TauCeti in
#check @IsGeodesicSegment.eq_catZeroGeodesic
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b : X) : TauCeti.IsGeodesicSegment (TauCeti.catZeroGeodesic a b) a b := by
  exact?
example {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] (a b c : X) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist c (TauCeti.catZeroGeodesic a b t) ^ 2 ≤ (1 - t) * dist c a ^ 2 + t * dist c b ^ 2 - (1 - t) * t * dist a b ^ 2 := by
  apply?

-/
theorem zz_close : True := trivial

-/