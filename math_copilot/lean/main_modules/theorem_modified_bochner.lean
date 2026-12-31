-- theorem_modified_bochner: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_modified_bochner_ed3a780f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff BigOperators Matrix TauCeti.ComplexManifold
open Manifold TauCeti Bundle

variable {E F M Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : Y => TangentSpace 𝓘(ℝ, F) y)]
  {d m : ℕ}

variable {n : ℕ}

theorem modifiedBochnerMixedNorm_one (metric : Matrix (Fin m) (Fin m) ℂ)
    (coeff : Fin n → Fin n → Fin m → ℂ) :
    siuBochnerMixedNormSq 1 metric coeff =
      ∑ j, ∑ k, siuBochnerFiberNormSq metric (coeff j k) := by
  classical
  simp [siuBochnerMixedNormSq, siuBochnerFiberNormSq, Matrix.one_apply,
    ite_mul, Finset.sum_ite_irrel, Complex.re_sum]

theorem modifiedBochnerMixed_eval (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f : (Fin n → ℂ) → Fin m → ℂ) (z : Fin n → ℂ) (j k : Fin n) :
    siuBochnerExteriorCovariantPart false h f (siuBochnerDifferential true f) z
        ![Sum.inl j, Sum.inr k] =
      pluriharmonicMixedDerivative (fun j : Fin n => Pi.single j (1 : ℂ)) f
        (siuBochnerChristoffel h) z j k := by
  have slot_eq : (![Sum.inl j, Sum.inr k] : Fin 2 → Fin n ⊕ Fin n)
      ((0 : Fin 2).succAbove (0 : Fin 1)) = Sum.inr k := rfl
  funext b
  simp [siuBochnerExteriorCovariantPart, Fin.sum_univ_two, pluriharmonicMixedDerivative,
    siuBochnerDifferential, Function.comp_apply, slot_eq]

/-- The modified Bochner identity with the scalar Dolbeault derivative, evaluated in
holomorphic coordinates in which the source Kähler form is standard at `x`.
The pullback metric compatibility used in the calculation is supplied by
`CovariantDerivative.IsMetricCompatible.pullback`. -/
theorem modified_bochner_dolbeault
    (om : SmoothTwoForm 𝓘(ℝ, E) M)
    (hω : IsSiuKahlerMetric (RiemannianBundle.g (E := fun x : M => TangentSpace 𝓘(ℝ, E) x)) om)
    (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) η)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (hh : TauCeti.Manifold.IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, F) u) (x : M)
    (he : siuBochnerHermitian om e x (e (extChartAt 𝓘(ℂ, E) x x)) = 1) :
    let f := siuBochnerMapCoords e b u x
    let h := siuMetricCoeffs (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) b (u x)
    let z := e (extChartAt 𝓘(ℂ, E) x x)
    let g := siuBochnerHermitian om e x z
    let β := siuBochnerDifferential true f
    let H := siuBochnerExteriorCovariantPart false h f β
    let normSq := ∑ j : Fin (d + 2), ∑ k : Fin (d + 2),
      siuBochnerFiberNormSq (h (f z)) (H z ![Sum.inl j, Sum.inr k])
    let Q := siuBochnerQ g h f z
    ∀ t : Fin (2 * (d + 2)) → Sum (Fin (d + 2)) (Fin (d + 2)),
      siuBochnerWedgeKahler (r := d) (by omega) g
        (siuBochnerScalarExterior false
          (siuBochnerScalarExterior true (siuBochnerPairing h f β β)) z) t =
        (4 * (normSq : ℂ) + (Q : ℂ)) * siuBochnerVolume g t := by
  dsimp only
  intro t
  have identity := (siu_bochner_identity om hω η hη e b u hu hh x t).1
  rw [he, modifiedBochnerMixedNorm_one] at identity
  rw [he]
  simp_rw [modifiedBochnerMixed_eval]
  exact identity

noncomputable def modifiedBochnerWirtingerValue {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (sign : ℂ)
    (coeff : (Fin n → ℂ) → V) (z : Fin n → ℂ) (j : Fin n) : V :=
  (2⁻¹ : ℂ) • (fderiv ℝ coeff z (Pi.single j 1) +
    (sign * Complex.I) • fderiv ℝ coeff z (Pi.single j Complex.I))

theorem modifiedBochnerWirtingerValue_inl (coeff : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (j : Fin n) :
    pluriharmonicWirtinger (fun j : Fin n => Pi.single j (1 : ℂ)) coeff z (Sum.inl j) =
      modifiedBochnerWirtingerValue (-1) coeff z j := by
  have singleI : Complex.I • (Pi.single j 1 : Fin n → ℂ) = Pi.single j Complex.I := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [pluriharmonicWirtinger, Sum.elim_inl, singleI, modifiedBochnerWirtingerValue,
    smul_eq_mul]
  ring

theorem modifiedBochnerWirtingerValue_inr (coeff : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (j : Fin n) :
    pluriharmonicWirtinger (fun j : Fin n => Pi.single j (1 : ℂ)) coeff z (Sum.inr j) =
      modifiedBochnerWirtingerValue 1 coeff z j := by
  have singleI : Complex.I • (Pi.single j 1 : Fin n → ℂ) = Pi.single j Complex.I := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [pluriharmonicWirtinger, Sum.elim_inr, singleI, modifiedBochnerWirtingerValue,
    smul_eq_mul]
  ring

noncomputable def modifiedBochnerChristoffel (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (w : Fin m → ℂ) (k : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (fun a j => modifiedBochnerWirtingerValue (-1) (fun y => h y a j) w k) * (h w)⁻¹

theorem modifiedBochnerChristoffel_eq (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (w : Fin m → ℂ) (k a b : Fin m) :
    siuBochnerChristoffel h w k a b = modifiedBochnerChristoffel h w k a b := by
  simp only [siuBochnerChristoffel, modifiedBochnerChristoffel, modifiedBochnerWirtingerValue_inl,
    Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def modifiedBochnerConnectionTerm
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (sign : ℂ) (x : Fin n → ℂ) (j : Fin n) (v : Fin m → ℂ) (b : Fin m) : ℂ :=
  ∑ k, ∑ a, modifiedBochnerWirtingerValue sign f x j k *
    modifiedBochnerChristoffel h (f x) k a b * v a

theorem modifiedBochnerPairing_expand {p q : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : SiuBochnerForm n m p) (b : SiuBochnerForm n m q)
    (x : Fin n → ℂ) (slots : Fin (p + q) → Fin n ⊕ Fin n) :
    siuBochnerPairing h f a b x slots =
      (∑ σ : Equiv.Perm (Fin (p + q)), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∑ i, ∑ j, h (f x) i j * a x (fun k => slots (σ (Fin.castAdd q k))) i *
          star (b x (fun k => (slots (σ (Fin.natAdd p k))).swap) j)) /
        ((p.factorial : ℂ) * (q.factorial : ℂ)) := by
  let term (σ : Equiv.Perm (Fin (p + q))) (i j : Fin m) : ℂ :=
    h (f x) i j * ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      a x (fun k => slots (σ (Fin.castAdd q k))) i *
      star (b x (fun k => (slots (σ (Fin.natAdd p k))).swap) j))
  unfold siuBochnerPairing pluriharmonicFormPairing
  simp only [smul_eq_mul, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  congr 1
  calc
    (∑ i, ∑ j, ∑ σ, term σ i j) = ∑ i, ∑ σ, ∑ j, term σ i j :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ σ, ∑ i, ∑ j, term σ i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [term, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem modifiedBochnerWedge_add {p r d : ℕ} (hd : p + 2 * r = d)
    (metric : Matrix (Fin n) (Fin n) ℂ)
    (first second : (Fin p → Sum (Fin n) (Fin n)) → ℂ)
    (slots : Fin d → Sum (Fin n) (Fin n)) :
    siuBochnerWedgeKahler hd metric (fun s => first s + second s) slots =
      siuBochnerWedgeKahler hd metric first slots +
        siuBochnerWedgeKahler hd metric second slots := by
  simp only [siuBochnerWedgeKahler, mul_add, add_mul, Finset.sum_add_distrib, add_div]

theorem modifiedBochnerWedge_not_injective {p r d : ℕ} (hd : p + 2 * r = d)
    (metric : Matrix (Fin n) (Fin n) ℂ) (coeff : (Fin p → Sum (Fin n) (Fin n)) → ℂ)
    (slots : Fin d → Sum (Fin n) (Fin n)) (hslots : ¬ Function.Injective slots) :
    siuBochnerWedgeKahler hd metric coeff slots = 0 := by
  classical
  simp only [Function.Injective, not_forall, not_imp] at hslots
  obtain ⟨first, second, hsame, hne⟩ := hslots
  have unchanged (index : Fin d) : slots (Equiv.swap first second index) = slots index := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  unfold siuBochnerWedgeKahler
  apply div_eq_zero_iff.mpr
  left
  let term (σ : Equiv.Perm (Fin d)) : ℂ :=
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      coeff (fun j => slots (σ ⟨j.val, by have := j.isLt; omega⟩)) *
      ∏ k : Fin r, siuBochnerOmega metric
        (slots (σ ⟨p + 2 * k.val, by have := k.isLt; omega⟩))
        (slots (σ ⟨p + 2 * k.val + 1, by have := k.isLt; omega⟩))
  change ∑ σ, term σ = 0
  have negated (σ : Equiv.Perm (Fin d)) : term (Equiv.swap first second * σ) = -term σ := by
    simp only [term, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, Units.val_mul,
      Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, neg_one_mul,
      Equiv.Perm.mul_apply, unchanged, neg_mul, one_mul]
  have reindex := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap first second)) term
  change (∑ σ, term (Equiv.swap first second * σ)) = ∑ σ, term σ at reindex
  simp only [negated, Finset.sum_neg_distrib] at reindex
  linear_combination -(1 / 2 : ℂ) * reindex

def modifiedBochnerHolWeight (slot : Sum (Fin n) (Fin n)) : ℕ :=
  match slot with
  | .inl _ => 1
  | .inr _ => 0

theorem modifiedBochnerWedge_congr_mixed {r : ℕ} (hd : 4 + 2 * r = 2 * n)
    (metric : Matrix (Fin n) (Fin n) ℂ)
    (first second : (Fin 4 → Sum (Fin n) (Fin n)) → ℂ)
    (agree : ∀ s, ∑ j, modifiedBochnerHolWeight (s j) = 2 → first s = second s)
    (slots : Fin (2 * n) → Sum (Fin n) (Fin n)) :
    siuBochnerWedgeKahler hd metric first slots = siuBochnerWedgeKahler hd metric second slots := by
  by_cases hslots : Function.Injective slots
  · have bijective : Function.Bijective slots :=
      (Fintype.bijective_iff_injective_and_card slots).2 ⟨hslots, by simp; omega⟩
    unfold siuBochnerWedgeKahler
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    let frame (index : Fin (4 + 2 * r)) := slots (σ (Fin.cast hd index))
    have frame_count : ∑ index, modifiedBochnerHolWeight (frame index) = n := by
      let equiv := (finCongr hd).trans (σ.trans (Equiv.ofBijective slots bijective))
      change (∑ index, modifiedBochnerHolWeight (equiv index)) = _
      rw [Equiv.sum_comp, Fintype.sum_sum_type]
      simp [modifiedBochnerHolWeight]
    let lower (index : Fin r) : Fin (4 + 2 * r) := ⟨4 + 2 * index.val, by omega⟩
    let upper (index : Fin r) : Fin (4 + 2 * r) := ⟨4 + 2 * index.val + 1, by omega⟩
    change ((_ : ℂ) * first (fun j => frame (Fin.castAdd (2 * r) j))) *
      (∏ k, siuBochnerOmega metric (frame (lower k)) (frame (upper k))) =
      (_ * second (fun j => frame (Fin.castAdd (2 * r) j))) *
      (∏ k, siuBochnerOmega metric (frame (lower k)) (frame (upper k)))
    by_cases hprod : (∏ k, siuBochnerOmega metric (frame (lower k)) (frame (upper k))) = 0
    · rw [hprod, mul_zero, mul_zero]
    have pair_count (index : Fin r) :
        modifiedBochnerHolWeight (frame (lower index)) +
          modifiedBochnerHolWeight (frame (upper index)) = 1 := by
      have nonzero := Finset.prod_ne_zero_iff.1 hprod index (Finset.mem_univ index)
      cases hlo : frame (lower index) <;> cases hup : frame (upper index) <;>
        simp_all [siuBochnerOmega, modifiedBochnerHolWeight]
    let split : (Fin r × Fin 2) ≃ Fin (2 * r) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))
    have count_tail : (∑ j : Fin (2 * r), modifiedBochnerHolWeight (frame (Fin.natAdd 4 j))) = r := by
      rw [← Equiv.sum_comp split (fun j => modifiedBochnerHolWeight (frame (Fin.natAdd 4 j))),
        Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two]
      calc
        _ = ∑ _ : Fin r, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro k _
          have lo : Fin.natAdd 4 (split (k, 0)) = lower k := by
            apply Fin.ext
            simp [split, lower, finProdFinEquiv, Nat.mul_comm 2]
          have hi : Fin.natAdd 4 (split (k, 1)) = upper k := by
            apply Fin.ext
            simp [split, upper, finProdFinEquiv, Nat.add_assoc, Nat.mul_comm 2, Nat.add_comm 1]
          rw [lo, hi, pair_count]
        _ = r := by simp
    rw [Fin.sum_univ_add, count_tail] at frame_count
    rw [agree _ (by omega)]
  · rw [modifiedBochnerWedge_not_injective hd _ _ _ hslots,
      modifiedBochnerWedge_not_injective hd _ _ _ hslots]

theorem modifiedBochnerPairing_sub_right {p q : ℕ}
    (metric : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (map : (Fin n → ℂ) → Fin m → ℂ)
    (first : SiuBochnerForm n m p)
    (second third : SiuBochnerForm n m q) :
    siuBochnerPairing metric map first (fun z s => second z s - third z s) =
      fun z s => siuBochnerPairing metric map first second z s -
        siuBochnerPairing metric map first third z s := by
  funext z s
  simp only [modifiedBochnerPairing_expand, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib,
    sub_div]

theorem modifiedBochnerWirtinger_mul (sign : ℂ) (z : Fin n → ℂ) (j : Fin n)
    {first second : (Fin n → ℂ) → ℂ} (hf : DifferentiableAt ℝ first z)
    (hs : DifferentiableAt ℝ second z) :
    modifiedBochnerWirtingerValue sign (fun w => first w * second w) z j =
      modifiedBochnerWirtingerValue sign first z j * second z +
        first z * modifiedBochnerWirtingerValue sign second z j := by
  simp only [modifiedBochnerWirtingerValue, fderiv_fun_mul hf hs, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem modifiedBochnerWirtinger_conj (sign : ℂ) (z : Fin n → ℂ) (j : Fin n)
    {coeff : (Fin n → ℂ) → ℂ} (smooth : DifferentiableAt ℝ coeff z) :
    modifiedBochnerWirtingerValue (-star sign) (fun w => star (coeff w)) z j =
      star (modifiedBochnerWirtingerValue sign coeff z j) := by
  let conj := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  change modifiedBochnerWirtingerValue (-star sign) (conj ∘ coeff) z j = _
  unfold modifiedBochnerWirtingerValue
  rw [conj.fderiv_comp_left smooth]
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  simp only [ContinuousLinearMap.comp_apply,
    smul_eq_mul, conj, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, star_mul, star_add,
    star_inv₀, star_ofNat, starRingEnd_apply, hI]
  ring

theorem modifiedBochnerWirtinger_commute (outer inner : ℂ) (z : Fin n → ℂ) (j k : Fin n)
    {coeff : (Fin n → ℂ) → ℂ} (smooth : ContDiffAt ℝ 2 coeff z) :
    modifiedBochnerWirtingerValue outer (fun y => modifiedBochnerWirtingerValue inner coeff y k) z j =
      modifiedBochnerWirtingerValue inner (fun y => modifiedBochnerWirtingerValue outer coeff y j) z k := by
  let realDir (i : Fin n) : Fin n → ℂ := Pi.single i 1
  let imagDir (i : Fin n) : Fin n → ℂ := Pi.single i Complex.I
  let eval (sign : ℂ) (i : Fin n) : ((Fin n → ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (2⁻¹ : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (realDir i) +
      (sign * Complex.I) • ContinuousLinearMap.apply ℝ ℂ (imagDir i))
  have eval_apply (sign : ℂ) (i : Fin n) (D : (Fin n → ℂ) →L[ℝ] ℂ) :
      eval sign i D = (2⁻¹ : ℂ) * (D (realDir i) + sign * Complex.I * D (imagDir i)) := by
    simp only [eval, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
  have diff : DifferentiableAt ℝ (fderiv ℝ coeff) z :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have deriv (sign : ℂ) (i : Fin n) :
      fderiv ℝ (fun y => modifiedBochnerWirtingerValue sign coeff y i) z =
        (eval sign i).comp (fderiv ℝ (fderiv ℝ coeff) z) := by
    have eq_fn : (fun y => modifiedBochnerWirtingerValue sign coeff y i) =
        eval sign i ∘ fderiv ℝ coeff := by
      funext y
      rw [Function.comp_apply, eval_apply]
      rfl
    rw [eq_fn, (eval sign i).fderiv_comp_left diff]
  change (2⁻¹ : ℂ) *
      (fderiv ℝ (fun y => modifiedBochnerWirtingerValue inner coeff y k) z (realDir j) +
        outer * Complex.I * fderiv ℝ (fun y => modifiedBochnerWirtingerValue inner coeff y k) z (imagDir j)) =
    (2⁻¹ : ℂ) *
      (fderiv ℝ (fun y => modifiedBochnerWirtingerValue outer coeff y j) z (realDir k) +
        inner * Complex.I * fderiv ℝ (fun y => modifiedBochnerWirtingerValue outer coeff y j) z (imagDir k))
  have symm : IsSymmSndFDerivAt ℝ coeff z := smooth.isSymmSndFDerivAt (by simp)
  simp only [deriv, ContinuousLinearMap.comp_apply, eval_apply]
  rw [symm.eq (realDir j) (realDir k), symm.eq (realDir j) (imagDir k),
    symm.eq (imagDir j) (realDir k), symm.eq (imagDir j) (imagDir k)]
  ring

theorem modifiedBochnerMapCoords_contDiffAt (e : E ≃L[ℂ] (Fin n → ℂ))
    (b : F ≃L[ℂ] (Fin m → ℂ)) (u : M → Y) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (x : M) : ContDiffAt ℝ ∞ (siuBochnerMapCoords e b u x) (e (extChartAt 𝓘(ℂ, E) x x)) := by
  have localSmooth := (contMDiffAt_iff.1 (hu.contMDiffAt (x := x))).2
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at localSmooth
  let right := e.symm.toContinuousLinearMap.restrictScalars ℝ
  let left := b.toContinuousLinearMap.restrictScalars ℝ
  have point_eq : right (e (extChartAt 𝓘(ℂ, E) x x)) = extChartAt 𝓘(ℝ, E) x x :=
    e.symm_apply_apply _
  exact left.contDiff.contDiffAt.comp _ ((point_eq ▸ localSmooth).comp _ right.contDiff.contDiffAt)

theorem modifiedBochnerHermitian_star (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) η)
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) (z : Fin m → ℂ) (i j : Fin m) :
    star (siuBochnerHermitian η b x z i j) = siuBochnerHermitian η b x z j i := by
  let point := siuBochnerChartInv b x z
  let dir (k : Fin m) := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F)
    (siuBochnerChartInv b x) z (Pi.single k 1)
  change star ((η.val point ![dir i, Complex.I • dir j] : ℂ) -
    Complex.I * (η.val point ![dir i, dir j] : ℂ)) =
    (η.val point ![dir j, Complex.I • dir i] : ℂ) -
    Complex.I * (η.val point ![dir j, dir i] : ℂ)
  let metric := RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)
  have real_part : η.val point ![dir i, Complex.I • dir j] =
      η.val point ![dir j, Complex.I • dir i] :=
    (hη.2 point (dir i) (dir j)).symm.trans
      ((metric.symm point (dir i) (dir j)).trans (hη.2 point (dir j) (dir i)))
  have imag_part : η.val point ![dir j, dir i] = -η.val point ![dir i, dir j] :=
    SmoothBundleForm.eval₂_swap η point (dir j) (dir i)
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hReal (a : ℝ) : star (a : ℂ) = a := Complex.conj_ofReal a
  simp only [star_sub, star_mul, hI, hReal, real_part, imag_part, Complex.ofReal_neg]
  ring

theorem modifiedBochnerScalarExterior_germ {p : ℕ} (bar : Bool) (z : Fin n → ℂ)
    {first second : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ}
    (agree : Filter.EventuallyEq (nhds z) first second)
    (slots : Fin (p + 1) → Sum (Fin n) (Fin n)) :
    siuBochnerScalarExterior bar first z slots = siuBochnerScalarExterior bar second z slots := by
  unfold siuBochnerScalarExterior
  apply Finset.sum_congr rfl
  intro index _
  have germ : Filter.EventuallyEq (nhds z)
      (fun y => first y (slots ∘ index.succAbove)) (fun y => second y (slots ∘ index.succAbove)) :=
    agree.mono fun y hy => congrFun hy _
  have deriv := germ.fderiv_eq (𝕜 := ℝ)
  cases slot : slots index <;> simp only [slot, pluriharmonicWirtinger, deriv]

theorem modifiedBochnerScalarExterior_sub {p : ℕ} (bar : Bool) (z : Fin n → ℂ)
    {first second : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ}
    (smooth_first : ∀ s, DifferentiableAt ℝ (fun y => first y s) z)
    (smooth_second : ∀ s, DifferentiableAt ℝ (fun y => second y s) z)
    (slots : Fin (p + 1) → Sum (Fin n) (Fin n)) :
    siuBochnerScalarExterior bar (fun y s => first y s - second y s) z slots =
      siuBochnerScalarExterior bar first z slots - siuBochnerScalarExterior bar second z slots := by
  unfold siuBochnerScalarExterior
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro index _
  have deriv := fderiv_fun_sub (smooth_first (slots ∘ index.succAbove))
    (smooth_second (slots ∘ index.succAbove))
  cases bar <;> cases slot : slots index <;>
    simp [slot, pluriharmonicWirtinger, deriv] <;> ring

theorem modifiedBochnerScalarExterior_support {p hol : ℕ} (bar : Bool) (z : Fin n → ℂ)
    (coeff : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ)
    (support : ∀ y s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ hol → coeff y s = 0)
    (slots : Fin (p + 1) → Sum (Fin n) (Fin n))
    (outside : ∑ j, modifiedBochnerHolWeight (slots j) ≠ hol + (if bar then 0 else 1)) :
    siuBochnerScalarExterior bar coeff z slots = 0 := by
  unfold siuBochnerScalarExterior
  apply Finset.sum_eq_zero
  intro index _
  rw [Fin.sum_univ_succAbove (fun j => modifiedBochnerHolWeight (slots j)) index] at outside
  cases bar <;> cases slot : slots index <;>
    simp only [slot, ↓reduceIte, mul_zero, modifiedBochnerHolWeight, Bool.false_eq_true] at outside ⊢ <;>
    try rfl
  all_goals
    have zero_coeff : (fun y => coeff y (slots ∘ index.succAbove)) = fun _ => 0 := by
      funext y
      exact support y _ (by
        intro contradiction
        exact outside (by simp only [Function.comp_apply, modifiedBochnerHolWeight] at contradiction; omega))
    simp [zero_coeff, pluriharmonicWirtinger]

theorem modifiedBochnerDifferential_support (bar : Bool) (map : (Fin n → ℂ) → Fin m → ℂ)
    (z : Fin n → ℂ) (slots : Fin 1 → Sum (Fin n) (Fin n))
    (outside : ∑ j, modifiedBochnerHolWeight (slots j) ≠ (if bar then 0 else 1)) :
    siuBochnerDifferential bar map z slots = 0 := by
  cases bar <;> cases slot : slots 0 <;>
    simp_all [Fin.sum_univ_one, modifiedBochnerHolWeight, siuBochnerDifferential]

theorem modifiedBochnerCovExterior_support {p hol : ℕ} (bar : Bool)
    (metric : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (map : (Fin n → ℂ) → Fin m → ℂ) (coeff : SiuBochnerForm n m p)
    (support : ∀ y s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ hol → coeff y s = 0)
    (z : Fin n → ℂ) (slots : Fin (p + 1) → Sum (Fin n) (Fin n))
    (outside : ∑ j, modifiedBochnerHolWeight (slots j) ≠ hol + (if bar then 0 else 1)) :
    siuBochnerExteriorCovariantPart bar metric map coeff z slots = 0 := by
  funext fiber_index
  unfold siuBochnerExteriorCovariantPart
  apply Finset.sum_eq_zero
  intro index _
  rw [Fin.sum_univ_succAbove (fun j => modifiedBochnerHolWeight (slots j)) index] at outside
  cases bar <;> cases slot : slots index <;>
    simp only [slot, ↓reduceIte, mul_zero, modifiedBochnerHolWeight, Bool.false_eq_true] at outside ⊢ <;>
    try rfl
  all_goals
    have zero_coeff (y : Fin n → ℂ) : coeff y (slots ∘ index.succAbove) = 0 := by
      exact support y _ (by
        intro contradiction
        simp only [Function.comp_apply, modifiedBochnerHolWeight] at contradiction
        omega)
    simp [pluriharmonicCovariantDerivative, zero_coeff, pluriharmonicWirtinger]

theorem modifiedBochnerPairing_support {p q hol_first hol_second : ℕ}
    (metric : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (map : (Fin n → ℂ) → Fin m → ℂ)
    (first : SiuBochnerForm n m p)
    (second : SiuBochnerForm n m q)
    (z : Fin n → ℂ) (slots : Fin (p + q) → Sum (Fin n) (Fin n))
    (support_first : ∀ s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ hol_first → first z s = 0)
    (support_second : ∀ s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ hol_second → second z s = 0)
    (outside : ∑ j, modifiedBochnerHolWeight (slots j) ≠ hol_first + (q - hol_second)) :
    siuBochnerPairing metric map first second z slots = 0 := by
  rw [modifiedBochnerPairing_expand]
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro σ _
  let firstSlots (j : Fin p) := slots (σ (Fin.castAdd q j))
  let secondSlots (j : Fin q) := (slots (σ (Fin.natAdd p j))).swap
  by_cases hf : (∑ j, modifiedBochnerHolWeight (firstSlots j)) = hol_first
  · have hs : (∑ j, modifiedBochnerHolWeight (secondSlots j)) ≠ hol_second := by
      intro heq
      have total := Equiv.sum_comp σ (fun j => modifiedBochnerHolWeight (slots j))
      rw [Fin.sum_univ_add] at total
      have second_count : (∑ j : Fin q, modifiedBochnerHolWeight (slots (σ (Fin.natAdd p j)))) +
          (∑ j, modifiedBochnerHolWeight (secondSlots j)) = q := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ _ : Fin q, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro j _
            dsimp only [secondSlots]
            cases slots (σ (Fin.natAdd p j)) <;> rfl
          _ = q := by simp
      change (∑ j, modifiedBochnerHolWeight (firstSlots j)) + _ = _ at total
      exact outside (by omega)
    have zero_second := support_second secondSlots hs
    change (_ : ℂ) * ∑ i, ∑ j, metric (map z) i j * first z firstSlots i *
      star (second z secondSlots j) = 0
    simp [zero_second]
  · have zero_first := support_first firstSlots hf
    change (_ : ℂ) * ∑ i, ∑ j, metric (map z) i j * first z firstSlots i *
      star (second z secondSlots j) = 0
    simp [zero_first]

theorem modifiedBochnerPermFinTwo (term : Equiv.Perm (Fin 2) → ℂ) :
    (∑ σ, term σ) = term 1 + term (Equiv.swap 0 1) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_two]
  letI : Unique (Equiv.Perm (Fin 1)) :=
    ⟨⟨1⟩, fun σ => Equiv.ext fun _ => Subsingleton.elim _ _⟩
  simp only [Fintype.sum_unique]
  change term (Equiv.Perm.decomposeFin.symm (0, 1)) +
    term (Equiv.Perm.decomposeFin.symm (1, 1)) = _
  simp [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self, Equiv.Perm.one_def]

noncomputable def modifiedBochnerFiberPair (metric : Matrix (Fin m) (Fin m) ℂ)
    (first second : Fin m → ℂ) : ℂ :=
  ∑ i, ∑ j, metric i j * first i * star (second j)

theorem modifiedBochnerPairingOneOne
    (metric : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (map : (Fin n → ℂ) → Fin m → ℂ) (first second : SiuBochnerForm n m 1)
    (z : Fin n → ℂ) (slots : Fin 2 → Sum (Fin n) (Fin n)) :
    siuBochnerPairing metric map first second z slots =
    modifiedBochnerFiberPair (metric (map z)) (first z (fun _ => slots 0))
      (second z (fun _ => (slots 1).swap)) -
    modifiedBochnerFiberPair (metric (map z)) (first z (fun _ => slots 1))
      (second z (fun _ => (slots 0).swap)) := by
  have cast_zero (j : Fin 1) : Fin.castAdd 1 j = (0 : Fin 2) := by
    rw [show j = 0 from Subsingleton.elim _ _]
    rfl
  have cast_one (j : Fin 1) : Fin.natAdd 1 j = (1 : Fin 2) := by
    rw [show j = 0 from Subsingleton.elim _ _]
    rfl
  have succ_one (j : Fin 1) : j.succ = (1 : Fin 2) := by
    rw [show j = 0 from Subsingleton.elim _ _]
    rfl
  rw [modifiedBochnerPairing_expand, modifiedBochnerPermFinTwo]
  norm_num [modifiedBochnerFiberPair, cast_zero, cast_one, succ_one, Equiv.Perm.sign_swap Fin.zero_ne_one,
    sub_eq_add_neg]

theorem modifiedBochnerFiberPair_star (metric : Matrix (Fin m) (Fin m) ℂ)
    (hermitian : ∀ i j, star (metric i j) = metric j i) (first second : Fin m → ℂ) :
    star (modifiedBochnerFiberPair metric first second) =
      modifiedBochnerFiberPair metric second first := by
  simp only [modifiedBochnerFiberPair, star_sum, star_mul, star_star, hermitian]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem modifiedBochnerSelfPairing_star
    (metric : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (map : (Fin n → ℂ) → Fin m → ℂ) (coeff : SiuBochnerForm n m 1)
    (z : Fin n → ℂ) (slots : Fin 2 → Sum (Fin n) (Fin n))
    (hermitian : ∀ i j, star (metric (map z) i j) = metric (map z) j i) :
    star (siuBochnerPairing metric map coeff coeff z (fun j => (slots j).swap)) =
      -siuBochnerPairing metric map coeff coeff z slots := by
  simp only [modifiedBochnerPairingOneOne, Sum.swap_swap, star_sub,
    modifiedBochnerFiberPair_star _ hermitian, neg_sub]

noncomputable def modifiedBochnerSlotDeriv (bar : Bool) (slot : Sum (Fin n) (Fin n))
    (coeff : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  match slot with
  | .inl j => if bar then 0 else modifiedBochnerWirtingerValue (-1) coeff z j
  | .inr j => if bar then modifiedBochnerWirtingerValue 1 coeff z j else 0

theorem modifiedBochnerScalarExterior_expand {p : ℕ} (bar : Bool)
    (coeff : (Fin n → ℂ) → (Fin p → Fin n ⊕ Fin n) → ℂ)
    (z : Fin n → ℂ) (slots : Fin (p + 1) → Fin n ⊕ Fin n) :
    siuBochnerScalarExterior bar coeff z slots =
      ∑ i, (-1 : ℂ) ^ i.val * modifiedBochnerSlotDeriv bar (slots i)
        (fun y => coeff y (slots ∘ i.succAbove)) z := by
  unfold siuBochnerScalarExterior
  apply Finset.sum_congr rfl
  intro index _
  cases slots index <;> simp only [modifiedBochnerSlotDeriv,
    modifiedBochnerWirtingerValue_inl, modifiedBochnerWirtingerValue_inr]

theorem modifiedBochnerSlotDeriv_const_mul (bar : Bool) (slot : Sum (Fin n) (Fin n))
    (factor : ℂ) (coeff : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    modifiedBochnerSlotDeriv bar slot (fun y => factor * coeff y) z =
      factor * modifiedBochnerSlotDeriv bar slot coeff z := by
  have deriv : fderiv ℝ (fun y => factor * coeff y) z = factor • fderiv ℝ coeff z :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := coeff) factor) z
  cases bar <;> cases slot <;>
    simp only [modifiedBochnerSlotDeriv, modifiedBochnerWirtingerValue, ↓reduceIte, Bool.false_eq_true,
      deriv, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_zero] <;> ring

theorem modifiedBochnerSlotDeriv_sum {ι : Type*} [Fintype ι] (bar : Bool)
    (slot : Sum (Fin n) (Fin n)) (coeff : ι → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (smooth : ∀ i, DifferentiableAt ℝ (coeff i) z) :
    modifiedBochnerSlotDeriv bar slot (fun y => ∑ i, coeff i y) z =
      ∑ i, modifiedBochnerSlotDeriv bar slot (coeff i) z := by
  have deriv := fderiv_fun_sum (u := Finset.univ) (fun i _ => smooth i)
  cases bar <;> cases slot <;>
    simp only [modifiedBochnerSlotDeriv, modifiedBochnerWirtingerValue, ↓reduceIte, Bool.false_eq_true,
      deriv, sum_apply, smul_eq_mul, Finset.sum_const_zero, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]

theorem modifiedBochnerSlotDeriv_differentiable (bar : Bool) (slot : Sum (Fin n) (Fin n))
    (coeff : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (smooth : ContDiffAt ℝ 2 coeff z) :
    DifferentiableAt ℝ (modifiedBochnerSlotDeriv bar slot coeff) z := by
  have diff : DifferentiableAt ℝ (fderiv ℝ coeff) z :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have component (j : Fin n) (s : ℂ) :
      DifferentiableAt ℝ (fun y => modifiedBochnerWirtingerValue s coeff y j) z := by
    unfold modifiedBochnerWirtingerValue
    exact ((diff.clm_apply (differentiableAt_const (Pi.single j 1))).add
      ((diff.clm_apply (differentiableAt_const (Pi.single j Complex.I))).const_smul (s * Complex.I))).const_smul
        (2⁻¹ : ℂ)
  cases bar <;> cases slot <;>
    first | exact component _ _ | exact differentiableAt_const _

set_option maxHeartbeats 1000000 in
theorem modifiedBochnerSlotDeriv_commute (bar_first bar_second : Bool)
    (slot_first slot_second : Sum (Fin n) (Fin n)) (coeff : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ)
    (smooth : ContDiffAt ℝ 2 coeff z) :
    modifiedBochnerSlotDeriv bar_first slot_first (modifiedBochnerSlotDeriv bar_second slot_second coeff) z =
      modifiedBochnerSlotDeriv bar_second slot_second (modifiedBochnerSlotDeriv bar_first slot_first coeff) z := by
  have zero (s : ℂ) (k : Fin n) : modifiedBochnerWirtingerValue s (fun _ => (0 : ℂ)) z k = 0 := by
    simp [modifiedBochnerWirtingerValue]
  have ll (j : Fin n) : modifiedBochnerSlotDeriv false (.inl j) coeff =
      (fun y => modifiedBochnerWirtingerValue (-1) coeff y j) := rfl
  have lr (j : Fin n) : modifiedBochnerSlotDeriv false (.inr j) coeff = (fun _ => 0) := rfl
  have rl (j : Fin n) : modifiedBochnerSlotDeriv true (.inl j) coeff = (fun _ => 0) := rfl
  have rr (j : Fin n) : modifiedBochnerSlotDeriv true (.inr j) coeff =
      (fun y => modifiedBochnerWirtingerValue 1 coeff y j) := rfl
  cases bar_first <;> cases bar_second <;> cases slot_first <;> cases slot_second <;>
    simp only [ll, lr, rl, rr, modifiedBochnerSlotDeriv, ↓reduceIte, Bool.false_eq_true, zero] <;>
    exact modifiedBochnerWirtinger_commute _ _ _ _ _ smooth

theorem modifiedBochnerScalarExterior_twice {p : ℕ} (bar_first bar_second : Bool)
    (coeff : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ) (z : Fin n → ℂ)
    (smooth : ∀ s, ContDiffAt ℝ 2 (fun y => coeff y s) z)
    (slots : Fin (p + 2) → Sum (Fin n) (Fin n)) :
    siuBochnerScalarExterior bar_first (siuBochnerScalarExterior bar_second coeff) z slots =
      ∑ i : Fin (p + 2), ∑ j : Fin (p + 1),
        (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val * modifiedBochnerSlotDeriv bar_first (slots i)
          (modifiedBochnerSlotDeriv bar_second (slots (i.succAbove j))
            (fun y => coeff y (slots ∘ i.succAbove ∘ j.succAbove))) z := by
  simp only [modifiedBochnerScalarExterior_expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [modifiedBochnerSlotDeriv_sum, Finset.mul_sum]
  · simp only [modifiedBochnerSlotDeriv_const_mul, mul_assoc, Function.comp_apply,
      Function.comp_assoc]
  · intro j
    exact (modifiedBochnerSlotDeriv_differentiable _ _ _ _ (smooth _)).const_mul _

theorem modifiedBochnerScalarExterior_anticommute {p : ℕ} (bar_first bar_second : Bool)
    (coeff : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ) (z : Fin n → ℂ)
    (smooth : ∀ s, ContDiffAt ℝ 2 (fun y => coeff y s) z)
    (slots : Fin (p + 2) → Sum (Fin n) (Fin n)) :
    siuBochnerScalarExterior bar_first (siuBochnerScalarExterior bar_second coeff) z slots =
      -siuBochnerScalarExterior bar_second (siuBochnerScalarExterior bar_first coeff) z slots := by
  rw [modifiedBochnerScalarExterior_twice _ _ _ _ smooth,
    modifiedBochnerScalarExterior_twice _ _ _ _ smooth]
  let flip : (Fin (p + 2) × Fin (p + 1)) ≃ (Fin (p + 2) × Fin (p + 1)) :=
    Function.Involutive.toPerm (fun pair => (pair.1.succAbove pair.2, pair.2.predAbove pair.1)) (by
      rintro ⟨i, j⟩
      exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j))
  let term (first second : Bool) (pair : Fin (p + 2) × Fin (p + 1)) : ℂ :=
    (-1 : ℂ) ^ pair.1.val * (-1 : ℂ) ^ pair.2.val * modifiedBochnerSlotDeriv first (slots pair.1)
      (modifiedBochnerSlotDeriv second (slots (pair.1.succAbove pair.2))
        (fun y => coeff y (slots ∘ pair.1.succAbove ∘ pair.2.succAbove))) z
  change (∑ i, ∑ j, term bar_first bar_second (i, j)) =
    -(∑ i, ∑ j, term bar_second bar_first (i, j))
  rw [← Fintype.sum_prod_type (term bar_first bar_second),
    ← Fintype.sum_prod_type (term bar_second bar_first),
    ← Equiv.sum_comp flip (term bar_second bar_first), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  have erase : slots ∘ (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
      slots ∘ i.succAbove ∘ j.succAbove := by
    funext index
    simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
  have flip_eq : flip (i, j) = (i.succAbove j, j.predAbove i) := rfl
  change term _ _ (i,j) = -term _ _ (flip (i,j))
  rw [flip_eq]
  simp only [term, erase, Fin.succAbove_succAbove_predAbove]
  rw [modifiedBochnerSlotDeriv_commute _ _ _ _ _ _ (smooth _), ← pow_add, ← pow_add,
    Fin.neg_one_pow_succAbove_add_predAbove]
  ring

theorem modifiedBochnerChartInv_contMDiffAt (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y)
    {w : Fin m → ℂ} (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) :
    ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) ⊤ (siuBochnerChartInv b x) w :=
  ((contMDiffOn_extChartAt_symm x _ hw).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hw)).comp w
      b.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt

theorem modifiedBochnerChartInv_injective_deriv (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y)
    {w : Fin m → ℂ} (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) :
    Function.Injective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (siuBochnerChartInv b x) w) := by
  let chart := extChartAt 𝓘(ℂ, F) x
  have ds : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) chart.symm (b.symm w) :=
    (mdifferentiableWithinAt_extChartAt_symm hw).mdifferentiableAt
      (by simp [modelWithCornersSelf_coe])
  have leftInv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hw
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at leftInv
  have inj : Function.Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) chart.symm (b.symm w)) :=
    Function.LeftInverse.injective fun v =>
      DFunLike.congr_fun leftInv v
  change Function.Injective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (chart.symm ∘ b.symm) w)
  have db : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) b.symm w :=
    b.symm.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp w ds db]
  have fd : fderiv ℂ (⇑b.symm) w = b.symm.toContinuousLinearMap :=
    b.symm.toContinuousLinearMap.fderiv
  rw [mfderiv_eq_fderiv, fd]
  exact inj.comp b.symm.injective

noncomputable def modifiedBochnerChartForm (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) :
    (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  mpullback 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, F) (siuBochnerChartInv b x) η.val

set_option backward.isDefEq.respectTransparency false in
theorem modifiedBochnerChartForm_apply (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) (v : Fin 2 → Fin m → ℂ) :
    modifiedBochnerChartForm η b x w v =
      η.val (siuBochnerChartInv b x w) (fun j =>
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (siuBochnerChartInv b x) w (v j)) := by
  have diff := (modifiedBochnerChartInv_contMDiffAt b x hw).mdifferentiableAt (by simp)
  calc
    _ = η.val (siuBochnerChartInv b x w) (fun j =>
        mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, F) (siuBochnerChartInv b x) w (v j)) :=
      mpullback_apply (siuBochnerChartInv b x) η.val w v
    _ = _ := by
      congr 1
      funext j
      exact (diff.mfderiv_restrictScalarsSelf_apply ℝ (v j)).symm

theorem modifiedBochnerChartForm_smooth_closed (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (closed : η.IsClosed) (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) :
    ContDiffAt ℝ ∞ (modifiedBochnerChartForm η b x) w ∧
      extDeriv (modifiedBochnerChartForm η b x) w = 0 := by
  have diff : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, F) ⊤ (siuBochnerChartInv b x) w :=
    (modifiedBochnerChartInv_contMDiffAt b x hw).restrictScalars ℝ
  constructor
  · exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      ((η.contMDiff (siuBochnerChartInv b x w)).mpullback_form diff (by simp)).contMDiffWithinAt).contDiffAt
        Filter.univ_mem
  · let q := mpullback 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, F) (siuBochnerChartInv b x) η.val
    change extDeriv q w = 0
    rw [← mextDeriv_eq_extDeriv q w]
    change mextDeriv (mpullback 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, F) (siuBochnerChartInv b x) η.val) w = 0
    rw [← mpullback_mextDeriv_at (diff.of_le (by simp))
        ((η.contMDiff (siuBochnerChartInv b x w)).of_le (by simp)),
      (SmoothForm.isClosed_def η).mp closed, mpullback_zero]
    rfl

theorem modifiedBochnerChartForm_invariant (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : η.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F Y))
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) (v u : Fin m → ℂ) :
    modifiedBochnerChartForm η b x w ![Complex.I • v, Complex.I • u] =
      modifiedBochnerChartForm η b x w ![v, u] := by
  rw [modifiedBochnerChartForm_apply η b x hw, modifiedBochnerChartForm_apply η b x hw]
  let L : (Fin m → ℂ) →L[ℂ] F := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (siuBochnerChartInv b x) w
  have eq_pair (a d : Fin m → ℂ) : (fun j => L (![a, d] j)) = ![L a, L d] := by
    funext j
    fin_cases j <;> rfl
  change η.val _ (fun j => L (![Complex.I • v, Complex.I • u] j)) =
    η.val _ (fun j => L (![v, u] j))
  rw [eq_pair, eq_pair, map_smul, map_smul]
  exact hη.compatible.invariant _ (L v) (L u)

theorem modifiedBochnerRealBasis (v : Fin m → ℂ) :
    (∑ j, ((v j).re • (Pi.single j 1 : Fin m → ℂ) +
      (v j).im • (Complex.I • (Pi.single j 1 : Fin m → ℂ)))) = v := by
  calc
    _ = ∑ j, Pi.single j (v j) := by
      apply Finset.sum_congr rfl
      intro j _
      ext k
      by_cases hj : k = j
      · subst k
        simpa only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul,
          smul_eq_mul, mul_one, one_mul, mul_comm Complex.I] using Complex.re_add_im (v j)
      · simp [Pi.single_eq_of_ne hj]
    _ = v := LinearMap.sum_single_apply _ v

theorem modifiedBochnerFormEvalCLM_contDiffAt {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {form : Z → (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {y : Z} {k : ℕ∞ω}
    (smooth : ContDiffAt ℝ k form y) (v u : Fin m → ℂ) :
    ContDiffAt ℝ k (fun w => form w ![v, u]) y := by
  exact (ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℝ ![v, u]).contDiff.contDiffAt.comp y smooth

theorem modifiedBochnerFormEvalCLM_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) : ∃ L : V →L[ℝ] ℝ, ∀ u, L u = q ![v, u] := by
  refine ⟨q.toContinuousMultilinearMap.toContinuousLinearMap ![v, 0] 1, fun u => ?_⟩
  change q (Function.update ![v, 0] 1 u) = _
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem modifiedBochnerFormEval_swap (q : (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (v u : Fin m → ℂ) : q ![v, u] = -q ![u, v] := q.apply_vecCons_swap u v

theorem modifiedBochnerChartHermitian_coeff (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) (i j : Fin m) :
    siuBochnerHermitian η b x w i j =
      (modifiedBochnerChartForm η b x w ![Pi.single i 1, Complex.I • (Pi.single j 1)] : ℂ) -
        Complex.I * (modifiedBochnerChartForm η b x w ![Pi.single i 1, Pi.single j 1] : ℂ) := by
  rw [modifiedBochnerChartForm_apply η b x hw, modifiedBochnerChartForm_apply η b x hw]
  let L : (Fin m → ℂ) →L[ℂ] F := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (siuBochnerChartInv b x) w
  have eq_pair (a d : Fin m → ℂ) : (fun j => L (![a, d] j)) = ![L a, L d] := by
    funext j
    fin_cases j <;> rfl
  change _ = (η.val _ (fun j => L (![_, _] j)) : ℂ) -
    Complex.I * (η.val _ (fun j => L (![_, _] j)) : ℂ)
  rw [eq_pair, eq_pair, map_smul]
  rfl

open scoped Topology

theorem modifiedBochnerEventually_chart (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) :
    ∀ᶠ y in 𝓝 w, b.symm y ∈ (extChartAt 𝓘(ℂ, F) x).target :=
  b.symm.continuous.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hw)

theorem modifiedBochnerChartHermitian_contDiffAt (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (closed : η.IsClosed) (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) (i j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => siuBochnerHermitian η b x y i j) w := by
  have smooth := (modifiedBochnerChartForm_smooth_closed η closed b x hw).1
  have smoothCast (v u : Fin m → ℂ) :
      ContDiffAt ℝ ∞ (fun y => (modifiedBochnerChartForm η b x y ![v, u] : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (modifiedBochnerFormEvalCLM_contDiffAt smooth v u)
  exact ((smoothCast _ _).sub (contDiffAt_const.mul (smoothCast _ _))).congr_of_eventuallyEq
    ((modifiedBochnerEventually_chart b x hw).mono fun _ hy =>
      modifiedBochnerChartHermitian_coeff η b x hy i j)

theorem modifiedBochnerChartHermitian_unit (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) η)
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) :
    IsUnit (siuBochnerHermitian η b x w) := by
  classical
  let q := modifiedBochnerChartForm η b x w
  let R (i : Fin m) := (Pi.single i 1 : Fin m → ℂ)
  let J (v : Fin m → ℂ) := Complex.I • v
  have Jsq (v : Fin m → ℂ) : J (J v) = -v := by simp [J, smul_smul, Complex.I_mul_I]
  have skewJ (v u : Fin m → ℂ) : q ![J v, u] = -q ![v, J u] := by
    obtain ⟨L, hL⟩ := modifiedBochnerFormEvalCLM_pair q (J v)
    have eqv := modifiedBochnerChartForm_invariant η hη.1 b x hw v (J u)
    change q ![J v, J (J u)] = q ![v, J u] at eqv
    rw [Jsq, ← hL, map_neg, hL] at eqv
    exact neg_eq_iff_eq_neg.mp eqv
  let Hess (v u : Fin m → ℂ) : ℂ := (q ![v, J u] : ℂ) - Complex.I * (q ![v, u] : ℂ)
  have Hess_col (u : Fin m → ℂ) (v : Fin m → ℂ) :
      Hess v u = ∑ i, v i * Hess (R i) u := by
    obtain ⟨Lv, hv⟩ := modifiedBochnerFormEvalCLM_pair q u
    obtain ⟨LJv, hJv⟩ := modifiedBochnerFormEvalCLM_pair q (J u)
    have first (v : Fin m → ℂ) : Hess v u = -(LJv v : ℂ) + Complex.I * (Lv v : ℂ) := by
      dsimp only [Hess]
      rw [hv, hJv, modifiedBochnerFormEval_swap q v (J u), modifiedBochnerFormEval_swap q v u]
      push_cast
      ring
    have HessJ (v : Fin m → ℂ) : Hess (J v) u = Complex.I * Hess v u := by
      have inv : q ![J v, J u] = q ![v, u] := modifiedBochnerChartForm_invariant η hη.1 b x hw v u
      simp only [Hess, inv, skewJ, Complex.ofReal_neg]
      linear_combination (q ![v, u] : ℂ) * Complex.I_mul_I
    let lin : (Fin m → ℂ) →L[ℝ] ℂ :=
      -(Complex.ofRealCLM.comp LJv) + Complex.I • (Complex.ofRealCLM.comp Lv)
    have lin_eq (v : Fin m → ℂ) : lin v = Hess v u := (first v).symm
    conv_lhs => rw [← lin_eq, ← modifiedBochnerRealBasis v]
    simp only [map_sum, map_add, map_smul]
    simp only [lin_eq]
    apply Finset.sum_congr rfl
    intro i _
    have reconstruct : (v i : ℂ) = ((v i).re : ℂ) + Complex.I * ((v i).im : ℂ) := by
      simpa only [mul_comm Complex.I] using (Complex.re_add_im (v i)).symm
    change (v i).re • Hess (R i) u + (v i).im • Hess (J (R i)) u = _
    rw [HessJ, congrArg (· * Hess (R i) u) reconstruct]
    simp only [Complex.real_smul]
    ring
  have zero_kernel : ∀ v, Matrix.vecMul v (siuBochnerHermitian η b x w) = 0 → v = 0 := by
    intro v hv
    have col (i : Fin m) : Hess v (R i) = 0 := by
      rw [Hess_col]
      simp only [Hess, R, q, J, ← modifiedBochnerChartHermitian_coeff η b x hw]
      exact congrFun hv i
    obtain ⟨L, hL⟩ := modifiedBochnerFormEvalCLM_pair q v
    have zeroR (i : Fin m) : L (R i) = 0 := by
      have hi := congrArg Complex.im (col i)
      simpa [Hess, hL, modifiedBochnerFormEval_swap q v (R i), Complex.mul_im] using hi
    have zeroJ (i : Fin m) : L (J (R i)) = 0 := by
      have hi := congrArg Complex.re (col i)
      simpa [Hess, hL, modifiedBochnerFormEval_swap q v (J (R i)), Complex.mul_re] using hi
    have zeroSelf : q ![v, J v] = 0 := by
      rw [← hL, ← modifiedBochnerRealBasis (J v)]
      simp only [map_sum, map_add, map_smul, show ∀ i, Pi.single i (1 : ℂ) = R i from fun _ => rfl,
        show ∀ i, Complex.I • R i = J (R i) from fun _ => rfl, zeroR, zeroJ, smul_zero, add_zero,
        Finset.sum_const_zero]
    let D : (Fin m → ℂ) →L[ℂ] F := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (siuBochnerChartInv b x) w
    have metric_zero : RiemannianBundle.g.inner (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)
        (siuBochnerChartInv b x w) (D v) (D v) = 0 := by
      rw [hη.2 (siuBochnerChartInv b x w) (D v) (D v), ← zeroSelf]
      change η.val _ ![D v, Complex.I • D v] = modifiedBochnerChartForm η b x w ![v, J v]
      rw [modifiedBochnerChartForm_apply η b x hw]
      congr 1
      funext i
      fin_cases i
      · rfl
      · exact (D.map_smul Complex.I v).symm
    by_contra ne
    have ne' : D v ≠ 0 := by
      intro eq
      exact ne (modifiedBochnerChartInv_injective_deriv b x hw (eq.trans (map_zero D).symm))
    exact (RiemannianBundle.g.pos (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)
      (siuBochnerChartInv b x w) (D v) ne').ne' metric_zero
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro v u eq
  apply sub_eq_zero.mp
  apply zero_kernel
  change Matrix.vecMul v _ = Matrix.vecMul u _ at eq
  rw [Matrix.sub_vecMul, eq, sub_self]

theorem modifiedBochnerClosed_cycle
    (q : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (w : Fin m → ℂ)
    (diff : DifferentiableAt ℝ q w) (closed : extDeriv q w = 0) (a b c : Fin m → ℂ) :
    fderiv ℝ (fun y => q y ![b, c]) w a - fderiv ℝ (fun y => q y ![a, c]) w b +
      fderiv ℝ (fun y => q y ![a, b]) w c = 0 := by
  have eval := DFunLike.congr_fun closed ![a, b, c]
  have omitZero : (0 : Fin 3).removeNth ![a, b, c] = ![b, c] := by
    funext i; fin_cases i <;> rfl
  have omitOne : (1 : Fin 3).removeNth ![a, b, c] = ![a, c] := by
    funext i; fin_cases i <;> rfl
  have omitTwo : (2 : Fin 3).removeNth ![a, b, c] = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [extDeriv_apply diff, Fin.sum_univ_three, omitZero, omitOne, omitTwo] at eval
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, sub_eq_add_neg] at eval ⊢
  exact eval

set_option maxHeartbeats 1000000 in
theorem modifiedBochnerChartHermitian_deriv_symm (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : η.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F Y))
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) {w : Fin m → ℂ}
    (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) x).target) (i j k : Fin m) :
    modifiedBochnerWirtingerValue (-1) (fun y => siuBochnerHermitian η b x y j k) w i =
    modifiedBochnerWirtingerValue (-1) (fun y => siuBochnerHermitian η b x y i k) w j := by
  let q := modifiedBochnerChartForm η b x
  let R (j : Fin m) := (Pi.single j 1 : Fin m → ℂ)
  let J (v : Fin m → ℂ) := Complex.I • v
  let D (a b c : Fin m → ℂ) := fderiv ℝ (fun y => q y ![b, c]) w a
  have squared (v : Fin m → ℂ) : J (J v) = -v := by simp [J, smul_smul, Complex.I_mul_I]
  have hi := modifiedBochnerChartForm_smooth_closed η hη.isClosed b x hw
  have qdiff (a b : Fin m → ℂ) : DifferentiableAt ℝ (fun y => q y ![a,b]) w :=
    (modifiedBochnerFormEvalCLM_contDiffAt hi.1 a b).differentiableAt (by simp)
  have cycle (a b c : Fin m → ℂ) : D a b c - D b a c + D c a b = 0 :=
    modifiedBochnerClosed_cycle q w (hi.1.differentiableAt (by simp)) hi.2 a b c
  have invariant (a v c : Fin m → ℂ) : D a (J v) (J c) = D a v c := by
    have eqv : (fun y => q y ![J v,J c]) =ᶠ[𝓝 w] (fun y => q y ![v,c]) :=
      (modifiedBochnerEventually_chart b x hw).mono fun _ hy =>
        modifiedBochnerChartForm_invariant η hη b x hy v c
    exact DFunLike.congr_fun (eqv.fderiv_eq) a
  have mixed (a v c : Fin m → ℂ) : D a (J v) c = -D a v (J c) := by
    have eqv : (fun y => q y ![J v,c]) =ᶠ[𝓝 w] (fun y => -q y ![v,J c]) := by
      filter_upwards [modifiedBochnerEventually_chart b x hw] with y hy
      have inv := modifiedBochnerChartForm_invariant η hη b x hy v (J c)
      change q y ![J v, J (J c)] = q y ![v, J c] at inv
      obtain ⟨L, eqL⟩ := modifiedBochnerFormEvalCLM_pair (q y) (J v)
      rw [squared, ← eqL, map_neg, eqL] at inv
      exact neg_eq_iff_eq_neg.mp inv
    exact (DFunLike.congr_fun eqv.fderiv_eq a).trans (by
      rw [fderiv_fun_neg]; rfl)
  have real_eq : D (R i) (R j) (J (R k)) - D (J (R i)) (R j) (R k) =
      D (R j) (R i) (J (R k)) - D (J (R j)) (R i) (R k) := by
    have first := cycle (R i) (R j) (J (R k))
    have second := cycle (J (R i)) (J (R j)) (J (R k))
    rw [invariant, invariant, invariant] at second
    linarith only [first, second]
  have imag_eq : D (R i) (R j) (R k) + D (J (R i)) (R j) (J (R k)) =
      D (R j) (R i) (R k) + D (J (R j)) (R i) (J (R k)) := by
    have first := cycle (R i) (R j) (R k)
    have second := cycle (J (R i)) (J (R j)) (R k)
    rw [mixed, mixed, invariant] at second
    linarith only [first, second]
  have coeff_deriv (a d : Fin m) (v : Fin m → ℂ) :
      fderiv ℝ (fun y => siuBochnerHermitian η b x y a d) w v =
        (D v (R a) (J (R d)) : ℂ) - Complex.I * (D v (R a) (R d) : ℂ) := by
    have eqv : (fun y => siuBochnerHermitian η b x y a d) =ᶠ[𝓝 w]
        (fun y => (q y ![R a, J (R d)] : ℂ) - Complex.I * (q y ![R a,R d] : ℂ)) :=
      (modifiedBochnerEventually_chart b x hw).mono fun _ hy =>
        modifiedBochnerChartHermitian_coeff η b x hy a d
    rw [eqv.fderiv_eq]
    have cast_fderiv (a d : Fin m → ℂ) : fderiv ℝ (fun y => (q y ![a,d] : ℂ)) w =
        Complex.ofRealCLM.comp (fderiv ℝ (fun y => q y ![a,d]) w) :=
      Complex.ofRealCLM.fderiv_comp_left (qdiff a d)
    have cast_diff (a d : Fin m → ℂ) : DifferentiableAt ℝ (fun y => (q y ![a,d] : ℂ)) w :=
      Complex.ofRealCLM.differentiableAt.comp w (qdiff a d)
    rw [fderiv_fun_sub (cast_diff ..) ((cast_diff ..).const_mul _), fderiv_const_mul (cast_diff ..) _,
      cast_fderiv, cast_fderiv]
    rfl
  have singleI (a : Fin m) : (Pi.single a Complex.I : Fin m → ℂ) = J (R a) := by
    change _ = Complex.I • (Pi.single a 1 : Fin m → ℂ)
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  unfold modifiedBochnerWirtingerValue
  simp only [smul_eq_mul, singleI, coeff_deriv]
  apply congrArg ((2⁻¹ : ℂ) * ·)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
    first | linarith only [real_eq] | linarith only [imag_eq]

theorem modifiedBochnerWirtinger_eval (s : ℂ) {f : (Fin n → ℂ) → Fin m → ℂ}
    (x : Fin n → ℂ) (j : Fin n) (k : Fin m) (diff : DifferentiableAt ℝ f x) :
    modifiedBochnerWirtingerValue s (fun y => f y k) x j = modifiedBochnerWirtingerValue s f x j k := by
  let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) k)
  have deriv : fderiv ℝ (fun y => f y k) x = proj.comp (fderiv ℝ f x) :=
    (proj.fderiv_comp_left diff : fderiv ℝ (proj ∘ f) x = _)
  rw [modifiedBochnerWirtingerValue, modifiedBochnerWirtingerValue, deriv]
  rfl

theorem modifiedBochnerWirtinger_contDiffAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (s : ℂ) (j : Fin n) {f : (Fin n → ℂ) → V} {x : Fin n → ℂ}
    {a c : ℕ∞ω} (hf : ContDiffAt ℝ a f x) (hc : c + 1 ≤ a) :
    ContDiffAt ℝ c (fun y => modifiedBochnerWirtingerValue s f y j) x := by
  rename_i realSpace _
  have scalar_eq : realSpace = NormedSpace.complexToReal := by
    apply NormedSpace.ext
    funext scalar vector
    exact (IsScalarTower.algebraMap_smul ℂ scalar vector).symm
  subst realSpace
  have smooth := hf.fderiv_right hc
  unfold modifiedBochnerWirtingerValue
  exact ContDiffAt.const_smul (2⁻¹ : ℂ) ((smooth.clm_apply
    (contDiffAt_const (c := (Pi.single j 1 : Fin n → ℂ)))).add
      (ContDiffAt.const_smul (s * Complex.I) (smooth.clm_apply
        (contDiffAt_const (c := (Pi.single j Complex.I : Fin n → ℂ))))))

theorem modifiedBochnerWirtinger_sum {ι : Type*} [Fintype ι] (s : ℂ)
    (a : ι → (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (j : Fin n)
    (smooth : ∀ i, DifferentiableAt ℝ (a i) x) :
    modifiedBochnerWirtingerValue s (fun y => ∑ i, a i y) x j =
      ∑ i, modifiedBochnerWirtingerValue s (a i) x j := by
  have deriv := fderiv_fun_sum (u := Finset.univ) (fun i _ => smooth i)
  simp only [modifiedBochnerWirtingerValue, deriv, sum_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem modifiedBochnerWirtinger_chain (s : ℂ) {f : (Fin n → ℂ) → Fin m → ℂ}
    {h : (Fin m → ℂ) → ℂ} (x : Fin n → ℂ) (j : Fin n)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h (f x)) :
    modifiedBochnerWirtingerValue s (fun y => h (f y)) x j =
      ∑ k, (modifiedBochnerWirtingerValue s f x j k * modifiedBochnerWirtingerValue (-1) h (f x) k +
        star (modifiedBochnerWirtingerValue (-star s) f x j k) * modifiedBochnerWirtingerValue 1 h (f x) k) := by
  let R (k : Fin m) := (Pi.single k 1 : Fin m → ℂ)
  let D := fderiv ℝ h (f x)
  have eval (v : Fin m → ℂ) : D v = ∑ k,
      (v k * modifiedBochnerWirtingerValue (-1) h (f x) k + star (v k) * modifiedBochnerWirtingerValue 1 h (f x) k) := by
    conv_lhs => rw [← modifiedBochnerRealBasis v]
    simp only [map_sum, map_add, map_smul, Complex.real_smul]
    apply Finset.sum_congr rfl
    intro k _
    have singleI : (Complex.I • R k) = Pi.single k Complex.I := by
      change Complex.I • (Pi.single k 1 : Fin m → ℂ) = _
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    change _ * D (R k) + _ * D (Complex.I • R k) = _
    rw [singleI]
    have decomposition : v k = ((v k).re : ℂ) + ((v k).im : ℂ) * Complex.I :=
      (Complex.re_add_im (v k)).symm
    have conjugate : star (v k) = ((v k).re : ℂ) - ((v k).im : ℂ) * Complex.I := by
      conv_lhs => rw [decomposition]
      have starR (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r
      have starI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
      simp only [star_add, star_mul, starR, starI]
      ring
    rw [congrArg (· * modifiedBochnerWirtingerValue (-1) h (f x) k) decomposition, conjugate]
    simp only [modifiedBochnerWirtingerValue, smul_eq_mul, R, D]
    have imaginarySquare : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((v k).im : ℂ) * (fderiv ℝ h (f x) (Pi.single k Complex.I)) * imaginarySquare
  have chain : fderiv ℝ (fun y => h (f y)) x = D.comp (fderiv ℝ f x) := fderiv_comp x hh hf
  conv_lhs =>
    rw [modifiedBochnerWirtingerValue, chain]
    simp only [ContinuousLinearMap.comp_apply, eval, smul_eq_mul, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  simp only [modifiedBochnerWirtingerValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul, star_mul, star_add,
    star_inv₀, star_ofNat, star_neg, star_star, hI]
  ring

theorem modifiedBochnerChristoffel_contract
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (w : Fin m → ℂ)
    (unit : IsUnit (h w)) (k a b : Fin m) :
    (∑ d, modifiedBochnerChristoffel h w k a d * h w d b) =
      modifiedBochnerWirtingerValue (-1) (fun y => h y a b) w k := by
  change (modifiedBochnerChristoffel h w k * h w) a b = _
  rw [modifiedBochnerChristoffel, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp unit), Matrix.mul_one]
  rfl

theorem modifiedBochnerChristoffel_symm
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (w : Fin m → ℂ)
    (hs : ∀ k a b, modifiedBochnerWirtingerValue (-1) (fun y => h y a b) w k =
      modifiedBochnerWirtingerValue (-1) (fun y => h y k b) w a) (k a b : Fin m) :
    modifiedBochnerChristoffel h w k a b = modifiedBochnerChristoffel h w a k b := by
  simp only [modifiedBochnerChristoffel, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun l _ => by rw [hs k a l])

theorem modifiedBochnerMetric_derivative
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (hf : DifferentiableAt ℝ f x)
    (hh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) (f x)) (unit : IsUnit (h (f x)))
    (herm : ∀ y a b, star (h y a b) = h y b a) (s : ℂ) (j : Fin n) (a b : Fin m) :
    modifiedBochnerWirtingerValue s (fun y => h (f y) a b) x j =
      (∑ k, ∑ d, modifiedBochnerWirtingerValue s f x j k *
        modifiedBochnerChristoffel h (f x) k a d * h (f x) d b) +
      (∑ k, ∑ d, star (modifiedBochnerWirtingerValue (-star s) f x j k *
        modifiedBochnerChristoffel h (f x) k b d) * h (f x) a d) := by
  rw [modifiedBochnerWirtinger_chain s x j hf (hh a b), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have star_deriv := modifiedBochnerWirtinger_conj (-1) (f x) k (hh b a)
  simp only [star_neg, star_one, neg_neg, herm] at star_deriv
  rw [star_deriv, ← modifiedBochnerChristoffel_contract h (f x) unit k a b,
    ← modifiedBochnerChristoffel_contract h (f x) unit k b a]
  simp only [star_sum, star_mul, herm, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ => ?_) (Finset.sum_congr rfl fun d _ => ?_) <;> ring

theorem modifiedBochnerDiffAt_eval {a : (Fin n → ℂ) → Fin m → ℂ} {x : Fin n → ℂ}
    (ha : DifferentiableAt ℝ a x) (i : Fin m) : DifferentiableAt ℝ (fun y => a y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).differentiableAt.comp x ha

theorem modifiedBochnerFiberPair_add_left (h : Matrix (Fin m) (Fin m) ℂ)
    (v w u : Fin m → ℂ) :
    modifiedBochnerFiberPair h (v + w) u =
      modifiedBochnerFiberPair h v u + modifiedBochnerFiberPair h w u := by
  simp only [modifiedBochnerFiberPair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem modifiedBochnerFiberPair_add_right (h : Matrix (Fin m) (Fin m) ℂ)
    (v w u : Fin m → ℂ) :
    modifiedBochnerFiberPair h v (w + u) =
      modifiedBochnerFiberPair h v w + modifiedBochnerFiberPair h v u := by
  simp only [modifiedBochnerFiberPair, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

theorem modifiedBochnerFiberPair_sub_left (h : Matrix (Fin m) (Fin m) ℂ)
    (v w u : Fin m → ℂ) :
    modifiedBochnerFiberPair h (v - w) u =
      modifiedBochnerFiberPair h v u - modifiedBochnerFiberPair h w u := by
  simp only [modifiedBochnerFiberPair, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem modifiedBochnerFiberPair_neg_left (h : Matrix (Fin m) (Fin m) ℂ) (v u : Fin m → ℂ) :
    modifiedBochnerFiberPair h (-v) u = -modifiedBochnerFiberPair h v u := by
  simp only [modifiedBochnerFiberPair, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem modifiedBochnerFiberPair_deriv
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f v u : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (hf : DifferentiableAt ℝ f x)
    (hh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) (f x)) (unit : IsUnit (h (f x)))
    (herm : ∀ y a b, star (h y a b) = h y b a)
    (hv : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ u x) (s : ℂ) (j : Fin n) :
    let cov (t : ℂ) (a : (Fin n → ℂ) → Fin m → ℂ) := modifiedBochnerWirtingerValue t a x j +
      modifiedBochnerConnectionTerm h f t x j (a x)
    modifiedBochnerWirtingerValue s (fun y => modifiedBochnerFiberPair (h (f y)) (v y) (u y)) x j =
      modifiedBochnerFiberPair (h (f x)) (cov s v) (u x) +
      modifiedBochnerFiberPair (h (f x)) (v x) (cov (-star s) u) := by
  let D (t : ℂ) (a : (Fin n → ℂ) → Fin m → ℂ) := modifiedBochnerWirtingerValue t a x j
  let C (t : ℂ) (a : Fin m → ℂ) := modifiedBochnerConnectionTerm h f t x j a
  let μ := modifiedBochnerFiberPair (h (f x))
  let v' := v x
  let u' := u x
  let t := -star s
  change _ = μ (D s v + C s v') u' + μ v' (D t u + C t u')
  have metricDiff (a b : Fin m) : DifferentiableAt ℝ (fun y => h (f y) a b) x := (hh a b).comp x hf
  have vDiff (a : Fin m) : DifferentiableAt ℝ (fun y => v y a) x := modifiedBochnerDiffAt_eval hv a
  have uDiff (b : Fin m) : DifferentiableAt ℝ (fun y => u y b) x := modifiedBochnerDiffAt_eval hu b
  have starDiff (b : Fin m) : DifferentiableAt ℝ (fun y => star (u y b)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (uDiff b)
  have split_first : μ (C s v') u' = ∑ a, ∑ b,
      (∑ k, ∑ d, modifiedBochnerWirtingerValue s f x j k *
        modifiedBochnerChristoffel h (f x) k a d * h (f x) d b) * v' a * star (u' b) := by
    simp only [μ, modifiedBochnerFiberPair, C, modifiedBochnerConnectionTerm,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun a b => ∑ k, ∑ d, h (f x) a b *
      (modifiedBochnerWirtingerValue s f x j k * modifiedBochnerChristoffel h (f x) k d a * v' d) * star (u' b))]
    rw [Finset.sum_comm (f := fun a b => ∑ k, ∑ d, modifiedBochnerWirtingerValue s f x j k *
      modifiedBochnerChristoffel h (f x) k a d * h (f x) d b * v' a * star (u' b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a k => ∑ d, _ *_ * h (f x) d b * v' a * star (u' b))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have split_second : μ v' (C t u') = ∑ a, ∑ b,
      (∑ k, ∑ d, star (modifiedBochnerWirtingerValue t f x j k *
        modifiedBochnerChristoffel h (f x) k b d) * h (f x) a d) * v' a * star (u' b) := by
    simp only [μ, modifiedBochnerFiberPair, C, modifiedBochnerConnectionTerm,
      star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b k => ∑ d,
      star (modifiedBochnerChristoffel h (f x) k b d) * star (modifiedBochnerWirtingerValue t f x j k) *
        h (f x) a d * v' a * star (u' b))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have addL : μ (D s v + C s v') u' = μ (D s v) u' + μ (C s v') u' :=
    modifiedBochnerFiberPair_add_left ..
  have addR : μ v' (D t u + C t u') = μ v' (D t u) + μ v' (C t u') :=
    modifiedBochnerFiberPair_add_right ..
  rw [addL, addR, split_first, split_second]
  unfold modifiedBochnerFiberPair
  rw [modifiedBochnerWirtinger_sum]
  · simp only [μ, modifiedBochnerFiberPair, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [modifiedBochnerWirtinger_sum]
    · apply Finset.sum_congr rfl
      intro b _
      have prodDiff : DifferentiableAt ℝ (fun y => h (f y) a b * v y a) x :=
        (metricDiff a b).mul (vDiff a)
      rw [modifiedBochnerWirtinger_mul s x j prodDiff (starDiff b),
        modifiedBochnerWirtinger_mul s x j (metricDiff a b) (vDiff a),
        modifiedBochnerWirtinger_eval s x j a hv]
      have starDeriv := modifiedBochnerWirtinger_conj t x j (uDiff b)
      simp only [t, star_neg, star_star, neg_neg, modifiedBochnerWirtinger_eval _ _ _ _ hu] at starDeriv
      rw [starDeriv, modifiedBochnerMetric_derivative h f x hf hh unit herm]
      dsimp only [D, t, v', u']
      ring
    · intro b
      exact ((metricDiff a b).mul (vDiff a)).mul (starDiff b)
  · intro a
    exact DifferentiableAt.fun_sum fun b _ => ((metricDiff a b).mul (vDiff a)).mul (starDiff b)

noncomputable def modifiedBochnerCovValue (sign : ℂ)
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : (Fin n → ℂ) → Fin m → ℂ) (x : Fin n → ℂ) (j : Fin n) (b : Fin m) : ℂ :=
  modifiedBochnerWirtingerValue sign (fun y => a y b) x j +
    ∑ k, ∑ c, modifiedBochnerWirtingerValue sign (fun y => f y k) x j *
      modifiedBochnerChristoffel h (f x) k c b * a x c

theorem modifiedBochnerCovValue_vector (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (f a : (Fin n → ℂ) → Fin m → ℂ) (x : Fin n → ℂ)
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) (sign : ℂ) (j : Fin n) :
    modifiedBochnerCovValue sign h f a x j =
      modifiedBochnerWirtingerValue sign a x j + modifiedBochnerConnectionTerm h f sign x j (a x) := by
  funext b
  simp only [modifiedBochnerCovValue, modifiedBochnerConnectionTerm, Pi.add_apply,
    modifiedBochnerWirtinger_eval _ _ _ _ hf, modifiedBochnerWirtinger_eval _ _ _ _ ha]

theorem modifiedBochnerCovValue_eq (bar : Bool)
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f a : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (j : Fin n) (b : Fin m) :
    pluriharmonicCovariantDerivative (fun j : Fin n => Pi.single j (1 : ℂ))
      (pluriharmonicPullbackConnection (fun j : Fin n => Pi.single j (1 : ℂ)) f
        (siuBochnerChristoffel h)) a x (if bar then Sum.inr j else Sum.inl j) b =
      modifiedBochnerCovValue (if bar then 1 else -1) h f a x j b := by
  cases bar <;>
    simp only [↓reduceIte, Bool.false_eq_true, pluriharmonicCovariantDerivative,
      pluriharmonicPullbackConnection, pluriharmonicDifferential, modifiedBochnerCovValue,
      modifiedBochnerWirtingerValue_inl, modifiedBochnerWirtingerValue_inr,
      modifiedBochnerChristoffel_eq, Finset.sum_mul] <;>
    exact congrArg (_ + ·) Finset.sum_comm

noncomputable def modifiedBochnerCovSlot (bar : Bool) (slot : Sum (Fin n) (Fin n))
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : (Fin n → ℂ) → Fin m → ℂ) (x : Fin n → ℂ) : Fin m → ℂ :=
  match slot with
  | .inl j => if bar then 0 else modifiedBochnerCovValue (-1) h f a x j
  | .inr j => if bar then modifiedBochnerCovValue 1 h f a x j else 0

theorem modifiedBochnerCovExteriorOne (bar : Bool)
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : SiuBochnerForm n m 1) (x : Fin n → ℂ)
    (t : Fin 2 → Sum (Fin n) (Fin n)) :
    siuBochnerExteriorCovariantPart bar h f a x t =
      modifiedBochnerCovSlot bar (t 0) h f (fun y => a y (fun _ => t 1)) x -
      modifiedBochnerCovSlot bar (t 1) h f (fun y => a y (fun _ => t 0)) x := by
  have omitZero : t ∘ (0 : Fin 2).succAbove = fun _ => t 1 := by
    funext j
    fin_cases j
    rfl
  have omitOne : t ∘ (1 : Fin 2).succAbove = fun _ => t 0 := by
    funext j
    fin_cases j
    rfl
  funext b
  rw [siuBochnerExteriorCovariantPart, Fin.sum_univ_two, omitZero, omitOne, Pi.sub_apply]
  have left_eq := modifiedBochnerCovValue_eq false h f
  have right_eq := modifiedBochnerCovValue_eq true h f
  simp only [↓reduceIte, Bool.false_eq_true] at left_eq right_eq
  cases h0 : t 0 <;> cases h1 : t 1 <;> cases bar <;>
    simp [modifiedBochnerCovSlot, h0, h1, left_eq, right_eq, sub_eq_add_neg] <;> abel

theorem modifiedBochnerCovExterior_flip (bar : Bool)
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : SiuBochnerForm n m 1) (x : Fin n → ℂ)
    (v w : Sum (Fin n) (Fin n)) :
    siuBochnerExteriorCovariantPart bar h f a x ![v,w] =
      -siuBochnerExteriorCovariantPart bar h f a x ![w,v] := by
  simp only [modifiedBochnerCovExteriorOne, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sub]

theorem modifiedBochnerPermFinThree (term : Equiv.Perm (Fin 3) → ℂ) :
    (∑ σ, term σ) = term 1 + term (Equiv.swap 0 1) + term (Equiv.swap 0 2) +
      term (Equiv.swap 1 2) + term (Equiv.swap 0 1 * Equiv.swap 1 2) +
      term (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have enumeration : Finset.univ = {1, s01, s02, s12, s01 * s12, s12 * s01} := by decide
  have first : 1 ∉ ({s01, s02, s12, s01 * s12, s12 * s01} : Finset _) := by decide
  have second : s01 ∉ ({s02, s12, s01 * s12, s12 * s01} : Finset _) := by decide
  have third : s02 ∉ ({s12, s01 * s12, s12 * s01} : Finset _) := by decide
  have fourth : s12 ∉ ({s01 * s12, s12 * s01} : Finset _) := by decide
  have fifth : s01 * s12 ∉ ({s12 * s01} : Finset _) := by decide
  rw [enumeration, Finset.sum_insert first, Finset.sum_insert second, Finset.sum_insert third,
    Finset.sum_insert fourth, Finset.sum_insert fifth, Finset.sum_singleton]
  change _ = term 1 + term s01 + term s02 + term s12 + term (s01 * s12) + term (s12 * s01)
  abel

theorem modifiedBochnerPairingTwoOne
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : SiuBochnerForm n m 2) (c : SiuBochnerForm n m 1)
    (x : Fin n → ℂ) (t : Fin 3 → Sum (Fin n) (Fin n))
    (alt : ∀ v w, a x ![v,w] = -a x ![w,v]) :
    siuBochnerPairing h f a c x t =
      modifiedBochnerFiberPair (h (f x)) (a x ![t 1, t 2]) (c x (fun _ => (t 0).swap)) -
      modifiedBochnerFiberPair (h (f x)) (a x ![t 0, t 2]) (c x (fun _ => (t 1).swap)) +
      modifiedBochnerFiberPair (h (f x)) (a x ![t 0, t 1]) (c x (fun _ => (t 2).swap)) := by
  let μ := modifiedBochnerFiberPair (h (f x))
  let term (σ : Equiv.Perm (Fin 3)) : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
    μ (a x ![t (σ 0), t (σ 1)]) (c x (fun _ => (t (σ 2)).swap))
  have numerator : siuBochnerPairing h f a c x t = (∑ σ, term σ) / 2 := by
    rw [modifiedBochnerPairing_expand]
    have arr (σ : Equiv.Perm (Fin 3)) : (fun k : Fin 2 => t (σ (Fin.castAdd 1 k))) =
        ![t (σ 0), t (σ 1)] := by funext k; fin_cases k <;> rfl
    have arr' (σ : Equiv.Perm (Fin 3)) : (fun k : Fin 1 => (t (σ (Fin.natAdd 2 k))).swap) =
        fun _ => (t (σ 2)).swap := by funext k; fin_cases k; rfl
    simp only [arr, arr', term, μ, modifiedBochnerFiberPair]
    norm_num
  rw [numerator, modifiedBochnerPermFinThree]
  have ne01 : (0 : Fin 3) ≠ 1 := by decide
  have ne02 : (0 : Fin 3) ≠ 2 := by decide
  have ne12 : (1 : Fin 3) ≠ 2 := by decide
  have ev (σ : Equiv.Perm (Fin 3)) : term σ = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      μ (a x ![t (σ 0), t (σ 1)]) (c x (fun _ => (t (σ 2)).swap)) := rfl
  simp only [ev, map_one, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ne01, Equiv.Perm.sign_swap ne02,
    Equiv.Perm.sign_swap ne12, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  have sw01 : (Equiv.swap (0 : Fin 3) 1 0 = 1) ∧ (Equiv.swap (0 : Fin 3) 1 1 = 0) ∧
      (Equiv.swap (0 : Fin 3) 1 2 = 2) := by decide
  have sw02 : (Equiv.swap (0 : Fin 3) 2 0 = 2) ∧ (Equiv.swap (0 : Fin 3) 2 1 = 1) ∧
      (Equiv.swap (0 : Fin 3) 2 2 = 0) := by decide
  have sw12 : (Equiv.swap (1 : Fin 3) 2 0 = 0) ∧ (Equiv.swap (1 : Fin 3) 2 1 = 2) ∧
      (Equiv.swap (1 : Fin 3) 2 2 = 1) := by decide
  simp only [sw01.1, sw01.2.1, sw01.2.2, sw02.1, sw02.2.1, sw02.2.2, sw12.1, sw12.2.1, sw12.2.2]
  rw [alt (t 1) (t 0), alt (t 2) (t 1), alt (t 2) (t 0)]
  simp only [μ, modifiedBochnerFiberPair_neg_left]
  norm_num
  ring

set_option maxHeartbeats 3000000 in
theorem modifiedBochnerCovSlot_map_symm
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (hf : ContDiffAt ℝ 2 f x)
    (hs : ∀ k a b, modifiedBochnerChristoffel h (f x) k a b = modifiedBochnerChristoffel h (f x) a k b)
    (first second : Bool) (v w : Sum (Fin n) (Fin n)) :
    modifiedBochnerCovSlot first v h f (fun y => siuBochnerDifferential second f y (fun _ => w)) x =
      modifiedBochnerCovSlot second w h f (fun y => siuBochnerDifferential first f y (fun _ => v)) x := by
  have symm (s t : ℂ) (i j : Fin n) :
      modifiedBochnerCovValue s h f
          (fun y b => modifiedBochnerWirtingerValue t (fun w => f w b) y j) x i =
        modifiedBochnerCovValue t h f
          (fun y b => modifiedBochnerWirtingerValue s (fun w => f w b) y i) x j := by
    funext b
    unfold modifiedBochnerCovValue
    refine congrArg₂ (· + ·) (modifiedBochnerWirtinger_commute s t x i j
      ((contDiffAt_apply ℝ (fun _ : Fin m => ℂ) b (f x)).comp x hf)) ?_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    rw [hs k a b]
    ring
  have zero (s : ℂ) (i : Fin n) :
      modifiedBochnerCovValue s h f (fun _ => 0) x i = 0 := by
    funext b
    simp [modifiedBochnerCovValue, modifiedBochnerWirtingerValue]
  have diff_left (i : Fin n) :
      (fun y => siuBochnerDifferential false f y (fun _ => Sum.inl i)) =
        fun y b => modifiedBochnerWirtingerValue (-1) (fun w => f w b) y i := by
    funext y b
    exact modifiedBochnerWirtingerValue_inl _ y i
  have diff_right (i : Fin n) :
      (fun y => siuBochnerDifferential true f y (fun _ => Sum.inr i)) =
        fun y b => modifiedBochnerWirtingerValue 1 (fun w => f w b) y i := by
    funext y b
    exact modifiedBochnerWirtingerValue_inr _ y i
  have diff_zero_left (i : Fin n) :
      (fun y => siuBochnerDifferential true f y (fun _ => Sum.inl i)) = fun _ => 0 := rfl
  have diff_zero_right (i : Fin n) :
      (fun y => siuBochnerDifferential false f y (fun _ => Sum.inr i)) = fun _ => 0 := rfl
  cases first <;> cases second <;> cases v <;> cases w <;>
    simp only [modifiedBochnerCovSlot, ↓reduceIte, Bool.false_eq_true,
      diff_left, diff_right, diff_zero_left, diff_zero_right, zero]
  case false.false.inl.inl i j => exact symm (-1) (-1) i j
  case false.true.inl.inr i j => exact symm (-1) 1 i j
  case true.false.inr.inl i j => exact symm 1 (-1) i j
  case true.true.inr.inr i j => exact symm 1 1 i j

theorem modifiedBochnerCovExterior_map_neg
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (hf : ContDiffAt ℝ 2 f x)
    (hs : ∀ k a b, modifiedBochnerChristoffel h (f x) k a b = modifiedBochnerChristoffel h (f x) a k b)
    (first second : Bool) (t : Fin 2 → Sum (Fin n) (Fin n)) :
    siuBochnerExteriorCovariantPart first h f (siuBochnerDifferential second f) x t =
      -siuBochnerExteriorCovariantPart second h f (siuBochnerDifferential first f) x t := by
  simp only [modifiedBochnerCovExteriorOne, neg_sub]
  rw [modifiedBochnerCovSlot_map_symm h f x hf hs first second (t 0) (t 1),
    modifiedBochnerCovSlot_map_symm h f x hf hs first second (t 1) (t 0)]

theorem modifiedBochnerCovExterior_map_zero
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (hf : ContDiffAt ℝ 2 f x)
    (hs : ∀ k a b, modifiedBochnerChristoffel h (f x) k a b = modifiedBochnerChristoffel h (f x) a k b)
    (bar : Bool) (t : Fin 2 → Sum (Fin n) (Fin n)) :
    siuBochnerExteriorCovariantPart bar h f (siuBochnerDifferential bar f) x t = 0 := by
  simp only [modifiedBochnerCovExteriorOne]
  exact sub_eq_zero.mpr (modifiedBochnerCovSlot_map_symm h f x hf hs bar bar (t 0) (t 1))

theorem modifiedBochnerSlotDeriv_sub (bar : Bool) (slot : Sum (Fin n) (Fin n))
    {a b : (Fin n → ℂ) → ℂ} (x : Fin n → ℂ) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    modifiedBochnerSlotDeriv bar slot (fun y => a y - b y) x =
      modifiedBochnerSlotDeriv bar slot a x - modifiedBochnerSlotDeriv bar slot b x := by
  cases bar <;> cases slot <;>
    simp only [modifiedBochnerSlotDeriv, modifiedBochnerWirtingerValue, ↓reduceIte, Bool.false_eq_true,
      fderiv_fun_sub ha hb, sub_apply, smul_eq_mul, sub_zero] <;> ring

theorem modifiedBochnerSlotDeriv_pair
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f v u : (Fin n → ℂ) → Fin m → ℂ)
    (x : Fin n → ℂ) (hf : DifferentiableAt ℝ f x)
    (hh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) (f x)) (unit : IsUnit (h (f x)))
    (herm : ∀ y a b, star (h y a b) = h y b a)
    (hv : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ u x) (bar : Bool)
    (slot : Sum (Fin n) (Fin n)) :
    modifiedBochnerSlotDeriv bar slot (fun y => modifiedBochnerFiberPair (h (f y)) (v y) (u y)) x =
      modifiedBochnerFiberPair (h (f x)) (modifiedBochnerCovSlot bar slot h f v x) (u x) +
      modifiedBochnerFiberPair (h (f x)) (v x) (modifiedBochnerCovSlot (!bar) slot.swap h f u x) := by
  have W (s : ℂ) (j : Fin n) := modifiedBochnerFiberPair_deriv h f v u x hf hh unit herm hv hu s j
  have swapL (j : Fin n) : (Sum.inl j : Fin n ⊕ Fin n).swap = Sum.inr j := rfl
  have swapR (j : Fin n) : (Sum.inr j : Fin n ⊕ Fin n).swap = Sum.inl j := rfl
  cases bar <;> cases slot <;>
    simp only [modifiedBochnerSlotDeriv, modifiedBochnerCovSlot, swapL, swapR, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, modifiedBochnerCovValue_vector h f v x hf hv,
      modifiedBochnerCovValue_vector h f u x hf hu]
  · simpa only [star_neg, star_one, neg_neg] using W (-1) _
  · simp [modifiedBochnerFiberPair]
  · simp [modifiedBochnerFiberPair]
  · simpa only [star_one] using W 1 _

set_option maxHeartbeats 1000000 in
theorem modifiedBochnerPairingSelf_contDiffAt
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : SiuBochnerForm n m 1) (x : Fin n → ℂ) {k : ℕ∞ω}
    (hf : ContDiffAt ℝ k f x) (hh : ∀ i j, ContDiffAt ℝ k (fun y => h y i j) (f x))
    (ha : ∀ s, ContDiffAt ℝ k (fun y => a y s) x) (t : Fin 2 → Sum (Fin n) (Fin n)) :
    ContDiffAt ℝ k (fun y => siuBochnerPairing h f a a y t) x := by
  have smooth (s r : Fin 1 → Sum (Fin n) (Fin n)) :
      ContDiffAt ℝ k (fun y => modifiedBochnerFiberPair (h (f y)) (a y s) (a y r)) x := by
    unfold modifiedBochnerFiberPair
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    have metric : ContDiffAt ℝ k (fun y => h (f y) i j) x := (hh i j).comp x hf
    have proj (i : Fin m) (t : Fin 1 → Sum (Fin n) (Fin n)) :
        ContDiffAt ℝ k (fun y => a y t i) x := by
      have clm : ContDiffAt ℝ k (fun u : Fin m → ℂ => u i) (a x t) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).contDiff.contDiffAt
      exact clm.comp x (ha t)
    have conj : ContDiffAt ℝ k (fun y => star (a y r j)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp x (proj j r)
    exact (metric.mul (proj i s)).mul conj
  simp only [modifiedBochnerPairingOneOne]
  exact (smooth _ _).sub (smooth _ _)

set_option maxHeartbeats 1000000 in
theorem modifiedBochnerPairingSelf_deriv
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a : SiuBochnerForm n m 1) (x : Fin n → ℂ) (bar : Bool)
    (hf : DifferentiableAt ℝ f x) (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (f x))
    (unit : IsUnit (h (f x))) (herm : ∀ y a b, star (h y a b) = h y b a)
    (ha : ∀ s, DifferentiableAt ℝ (fun y => a y s) x)
    (closed : ∀ s, siuBochnerExteriorCovariantPart (!bar) h f a x s = 0)
    (t : Fin 3 → Sum (Fin n) (Fin n)) :
    siuBochnerScalarExterior bar (siuBochnerPairing h f a a) x t =
      siuBochnerPairing h f (siuBochnerExteriorCovariantPart bar h f a) a x t := by
  let A (v : Sum (Fin n) (Fin n)) := fun y => a y (fun _ => v)
  let μ := modifiedBochnerFiberPair (h (f x))
  have smooth (v w : Sum (Fin n) (Fin n)) :
      DifferentiableAt ℝ (fun y => modifiedBochnerFiberPair (h (f y)) (A v y) (A w y)) x := by
    unfold modifiedBochnerFiberPair
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
    exact (((hh i j).comp x hf).mul (modifiedBochnerDiffAt_eval (ha _) i)).mul
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (modifiedBochnerDiffAt_eval (ha _) j))
  have deriv (v w u : Sum (Fin n) (Fin n)) :
      modifiedBochnerSlotDeriv bar v (fun y => modifiedBochnerFiberPair (h (f y)) (A w y) (A u y)) x =
        μ (modifiedBochnerCovSlot bar v h f (A w) x) (A u x) +
        μ (A w x) (modifiedBochnerCovSlot (!bar) v.swap h f (A u) x) :=
    modifiedBochnerSlotDeriv_pair h f (A w) (A u) x hf hh unit herm (ha _) (ha _) bar v
  have cancel (v w : Sum (Fin n) (Fin n)) :
      modifiedBochnerCovSlot (!bar) v h f (A w) x = modifiedBochnerCovSlot (!bar) w h f (A v) x := by
    have eq := closed ![v,w]
    rw [modifiedBochnerCovExteriorOne] at eq
    exact sub_eq_zero.mp eq
  have exteriorSlot (v w u : Sum (Fin n) (Fin n)) :
      modifiedBochnerSlotDeriv bar v (fun y => siuBochnerPairing h f a a y ![w,u]) x =
        (μ (modifiedBochnerCovSlot bar v h f (A w) x) (A u.swap x) +
          μ (A w x) (modifiedBochnerCovSlot (!bar) v.swap h f (A u.swap) x)) -
        (μ (modifiedBochnerCovSlot bar v h f (A u) x) (A w.swap x) +
          μ (A u x) (modifiedBochnerCovSlot (!bar) v.swap h f (A w.swap) x)) := by
    simp only [modifiedBochnerPairingOneOne, Matrix.cons_val_zero, Matrix.cons_val_one]
    change modifiedBochnerSlotDeriv bar v (fun y =>
      modifiedBochnerFiberPair (h (f y)) (A w y) (A u.swap y) -
      modifiedBochnerFiberPair (h (f y)) (A u y) (A w.swap y)) x = _
    rw [modifiedBochnerSlotDeriv_sub bar v x (smooth _ _) (smooth _ _), deriv, deriv]
  have exteriorCov (v w : Sum (Fin n) (Fin n)) :
      siuBochnerExteriorCovariantPart bar h f a x ![v,w] =
        modifiedBochnerCovSlot bar v h f (A w) x - modifiedBochnerCovSlot bar w h f (A v) x := by
    simp only [modifiedBochnerCovExteriorOne, Matrix.cons_val_zero, Matrix.cons_val_one, A]
  rw [modifiedBochnerPairingTwoOne _ _ _ _ _ _ (modifiedBochnerCovExterior_flip bar h f a x)]
  rw [modifiedBochnerScalarExterior_expand]
  rw [Fin.sum_univ_three]
  have omitZero : t ∘ (0 : Fin 3).succAbove = ![t 1,t 2] := by funext j; fin_cases j <;> rfl
  have omitOne : t ∘ (1 : Fin 3).succAbove = ![t 0,t 2] := by funext j; fin_cases j <;> rfl
  have omitTwo : t ∘ (2 : Fin 3).succAbove = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
  rw [omitZero, omitOne, omitTwo]
  simp only [exteriorSlot, exteriorCov, modifiedBochnerFiberPair_sub_left]
  dsimp only [μ]
  rw [cancel (t 0).swap (t 2).swap, cancel (t 0).swap (t 1).swap, cancel (t 1).swap (t 2).swap]
  norm_num <;> ring

theorem modifiedBochnerPairing_neg_left_at {p q : ℕ}
    (h : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (f : (Fin n → ℂ) → Fin m → ℂ)
    (a c : SiuBochnerForm n m p) (b : SiuBochnerForm n m q)
    (x : Fin n → ℂ) (negate : ∀ r, a x r = -c x r) (s : Fin (p + q) → Sum (Fin n) (Fin n)) :
    siuBochnerPairing h f a b x s = -siuBochnerPairing h f c b x s := by
  simp only [modifiedBochnerPairing_expand, negate, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
    neg_div]

theorem modifiedBochnerScalarExterior_neg {p : ℕ} (bar : Bool) (z : Fin n → ℂ)
    (a : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ) :
    siuBochnerScalarExterior bar (fun y s => -a y s) z =
      fun t => -siuBochnerScalarExterior bar a z t := by
  funext t
  simp only [siuBochnerScalarExterior, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases bar <;> cases slot : t i <;>
    simp [slot, pluriharmonicWirtinger, fderiv_fun_neg, smul_eq_mul] <;> ring

theorem modifiedBochnerScalarExterior_differentiable {p : ℕ} (bar : Bool) (z : Fin n → ℂ)
    (a : (Fin n → ℂ) → (Fin p → Sum (Fin n) (Fin n)) → ℂ)
    (smooth : ∀ s, ContDiffAt ℝ 2 (fun y => a y s) z) (t : Fin (p + 1) → Sum (Fin n) (Fin n)) :
    DifferentiableAt ℝ (fun y => siuBochnerScalarExterior bar a y t) z := by
  simp only [modifiedBochnerScalarExterior_expand]
  exact DifferentiableAt.fun_sum fun i _ =>
    (modifiedBochnerSlotDeriv_differentiable _ _ _ _ (smooth _)).const_mul _

theorem modifiedBochnerDifferential_contDiffAt (bar : Bool) (f : (Fin n → ℂ) → Fin m → ℂ)
    (z : Fin n → ℂ) {a k : ℕ∞ω} (smooth : ContDiffAt ℝ a f z) (ord : k + 1 ≤ a)
    (t : Fin 1 → Sum (Fin n) (Fin n)) :
    ContDiffAt ℝ k (fun y => siuBochnerDifferential bar f y t) z := by
  cases ht : t 0 <;> cases bar <;>
    simp only [siuBochnerDifferential, ht, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | exact contDiffAt_const
    | apply contDiffAt_pi.mpr
      intro j
      simp only [pluriharmonicDifferential, modifiedBochnerWirtingerValue_inl,
        modifiedBochnerWirtingerValue_inr]
      exact modifiedBochnerWirtinger_contDiffAt _ _
        ((contDiffAt_apply ℝ (fun _ : Fin m => ℂ) j (f z)).comp z smooth) ord

theorem modifiedBochnerMetric_eq (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) η)
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : Y) (w : Fin m → ℂ) (i j : Fin m) :
    siuMetricCoeffs (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) b x w i j =
      (2⁻¹ : ℂ) * siuBochnerHermitian η b x w i j := by
  let point := siuBochnerChartInv b x w
  let D : (Fin m → ℂ) →L[ℂ] F := mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, F) (siuBochnerChartInv b x) w
  let v : F := D (Pi.single i 1)
  let u : F := D (Pi.single j 1)
  let metric := RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)
  change ((metric.inner point v u : ℂ) + Complex.I * (metric.inner point v (Complex.I • u) : ℂ)) / 2 =
    (2⁻¹ : ℂ) * ((η.val point ![v, Complex.I • u] : ℂ) - Complex.I * (η.val point ![v, u] : ℂ))
  have metric_form (a : F) : metric.inner point v a = η.val point ![v, Complex.I • a] :=
    hη.2 point v a
  rw [metric_form u, metric_form (Complex.I • u), smul_smul, Complex.I_mul_I, neg_one_smul]
  obtain ⟨L, eval⟩ := modifiedBochnerFormEvalCLM_pair (V := F) (η.val point) v
  have neg_eval : η.val point ![v, -u] = -η.val point ![v, u] :=
    (eval (-u)).symm.trans ((map_neg L u).trans (congrArg Neg.neg (eval u)))
  rw [neg_eval, Complex.ofReal_neg]
  ring

/-- The exterior-derivative version. Hessian symmetry is supplied by
`TauCeti.Manifold.mapSecondFundamentalForm_symm`, and metric compatibility by
`CovariantDerivative.IsMetricCompatible.pullback`. -/
theorem modified_bochner_exterior
    (om : SmoothTwoForm 𝓘(ℝ, E) M)
    (hω : IsSiuKahlerMetric (RiemannianBundle.g (E := fun x : M => TangentSpace 𝓘(ℝ, E) x)) om)
    (η : SmoothTwoForm 𝓘(ℝ, F) Y)
    (hη : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) η)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (u : M → Y) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (hh : TauCeti.Manifold.IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, F) u) (x : M)
    (he : siuBochnerHermitian om e x (e (extChartAt 𝓘(ℂ, E) x x)) = 1) :
    let f := siuBochnerMapCoords e b u x
    let h := siuMetricCoeffs (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) b (u x)
    let z := e (extChartAt 𝓘(ℂ, E) x x)
    let g := siuBochnerHermitian om e x z
    let α := siuBochnerDifferential false f
    let β := siuBochnerDifferential true f
    let B := siuBochnerExteriorCovariantPart true h f α
    let P := siuBochnerPairing h f B (fun y s => β y s - α y s)
    let H := siuBochnerExteriorCovariantPart false h f β
    let normSq := ∑ j : Fin (d + 2), ∑ k : Fin (d + 2),
      siuBochnerFiberNormSq (h (f z)) (H z ![Sum.inl j, Sum.inr k])
    let Q := siuBochnerQ g h f z
    ∀ t : Fin (2 * (d + 2)) → Sum (Fin (d + 2)) (Fin (d + 2)),
      siuBochnerWedgeKahler (r := d) (by omega) g
        (fun s => siuBochnerScalarExterior false P z s + siuBochnerScalarExterior true P z s) t =
        (8 * (normSq : ℂ) + 2 * (Q : ℂ)) * siuBochnerVolume g t := by
  intro f h z g α β B P H normSq Q t
  let dolbeaultβ := siuBochnerScalarExterior false
    (siuBochnerScalarExterior true (siuBochnerPairing h f β β)) z
  let dolbeaultα := siuBochnerScalarExterior false (siuBochnerScalarExterior true
    (fun y s => star (siuBochnerPairing h f α α y (fun j => (s j).swap)))) z
  let pairedβ := siuBochnerPairing h f B β
  let pairedα := siuBochnerPairing h f B α
  have local_calculus :
      (∀ s, DifferentiableAt ℝ (fun y => pairedβ y s) z) ∧
      (∀ s, DifferentiableAt ℝ (fun y => pairedα y s) z) ∧
      siuBochnerScalarExterior true pairedβ z = dolbeaultβ ∧
      (fun s => -siuBochnerScalarExterior false pairedα z s) = dolbeaultα := by
    have mapSmooth : ContDiffAt ℝ ∞ f z := modifiedBochnerMapCoords_contDiffAt e b u hu x
    have chartPoint : b.symm (f z) ∈ (extChartAt 𝓘(ℂ, F) (u x)).target := by
      simpa only [f, z, siuBochnerMapCoords, siuBochnerChartInv, e.symm_apply_apply, extChartAt_to_inv,
        b.symm_apply_apply] using mem_extChartAt_target (I := 𝓘(ℂ, F)) (u x)
    have h_eq (w : Fin m → ℂ) (i j : Fin m) :
        h w i j = (2⁻¹ : ℂ) * siuBochnerHermitian η b (u x) w i j :=
      modifiedBochnerMetric_eq η hη b (u x) w i j
    have smooth_at {w : Fin m → ℂ} (hw : b.symm w ∈ (extChartAt 𝓘(ℂ, F) (u x)).target)
        (i j : Fin m) : ContDiffAt ℝ ∞ (fun y => h y i j) w := by
      simp only [h_eq]
      exact contDiffAt_const.mul
        (modifiedBochnerChartHermitian_contDiffAt η hη.1.isClosed b (u x) hw i j)
    have herm (y : Fin m → ℂ) (i j : Fin m) : star (h y i j) = h y j i := by
      simp only [h_eq, star_mul, star_inv₀, star_ofNat, modifiedBochnerHermitian_star η hη]
      exact mul_comm _ _
    have scalarSmoothβ : ∀ s, ContDiffAt ℝ 2 (fun y => siuBochnerPairing h f β β y s) z :=
      modifiedBochnerPairingSelf_contDiffAt h f β z (mapSmooth.of_le (by simp))
        (fun i j => (smooth_at chartPoint i j).of_le (by simp))
        (modifiedBochnerDifferential_contDiffAt true f z mapSmooth (by simp))
    have scalarSmoothα : ∀ s, ContDiffAt ℝ 2 (fun y => siuBochnerPairing h f α α y s) z :=
      modifiedBochnerPairingSelf_contDiffAt h f α z (mapSmooth.of_le (by simp))
        (fun i j => (smooth_at chartPoint i j).of_le (by simp))
        (modifiedBochnerDifferential_contDiffAt false f z mapSmooth (by simp))
    have germ : ∀ᶠ y in 𝓝 z,
        (∀ s, pairedβ y s = -siuBochnerScalarExterior false (siuBochnerPairing h f β β) y s) ∧
        (∀ s, pairedα y s = siuBochnerScalarExterior true (siuBochnerPairing h f α α) y s) := by
      filter_upwards [(mapSmooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num),
        mapSmooth.continuousAt.tendsto.eventually (modifiedBochnerEventually_chart b (u x) chartPoint)] with y smooth hy
      have unit : IsUnit (h (f y)) := by
        have eq : h (f y) = (2⁻¹ : ℂ) • siuBochnerHermitian η b (u x) (f y) := by
          ext i j
          exact h_eq (f y) i j
        rw [eq]
        exact IsUnit.smul (Units.mk0 (2⁻¹ : ℂ) (by norm_num))
          (modifiedBochnerChartHermitian_unit η hη b (u x) hy)
      have scale (i j k : Fin m) :
          modifiedBochnerWirtingerValue (-1) (fun w => h w j k) (f y) i =
            (2⁻¹ : ℂ) * modifiedBochnerWirtingerValue (-1)
              (fun w => siuBochnerHermitian η b (u x) w j k) (f y) i := by
        simp only [h_eq]
        exact modifiedBochnerSlotDeriv_const_mul false (Sum.inl i) _ _ _
      have hs := modifiedBochnerChristoffel_symm h (f y) (fun i j k => by
        rw [scale, scale, modifiedBochnerChartHermitian_deriv_symm η hη.1 b (u x) hy])
      have hdiff (i j : Fin m) : DifferentiableAt ℝ (fun w => h w i j) (f y) :=
        (smooth_at hy i j).differentiableAt (by simp)
      have mapDeriv := smooth.differentiableAt (by norm_num)
      have eqβ := modifiedBochnerPairingSelf_deriv h f β y false mapDeriv hdiff unit herm
        (fun s => (modifiedBochnerDifferential_contDiffAt true f y smooth (k := 1) (by norm_num) s).differentiableAt
          one_ne_zero) (modifiedBochnerCovExterior_map_zero h f y smooth hs true)
      have eqα := modifiedBochnerPairingSelf_deriv h f α y true mapDeriv hdiff unit herm
        (fun s => (modifiedBochnerDifferential_contDiffAt false f y smooth (k := 1) (by norm_num) s).differentiableAt
          one_ne_zero) (modifiedBochnerCovExterior_map_zero h f y smooth hs false)
      constructor
      · intro s
        rw [eqβ]
        exact modifiedBochnerPairing_neg_left_at h f B _ β y
          (modifiedBochnerCovExterior_map_neg h f y smooth hs true false) s
      · intro s
        exact (eqα s).symm
    have germβ : ∀ s, (fun y => pairedβ y s) =ᶠ[𝓝 z]
        (fun y => -siuBochnerScalarExterior false (siuBochnerPairing h f β β) y s) :=
      fun s => germ.mono (fun _ eq => eq.1 s)
    have germα : ∀ s, (fun y => pairedα y s) =ᶠ[𝓝 z]
        (fun y => siuBochnerScalarExterior true (siuBochnerPairing h f α α) y s) :=
      fun s => germ.mono (fun _ eq => eq.2 s)
    refine ⟨fun s => ((modifiedBochnerScalarExterior_differentiable _ _ _ scalarSmoothβ s).neg).congr_of_eventuallyEq
      (germβ s), fun s => (modifiedBochnerScalarExterior_differentiable _ _ _ scalarSmoothα s).congr_of_eventuallyEq
      (germα s), ?_, ?_⟩
    · have eqDeriv : siuBochnerScalarExterior true pairedβ z =
          siuBochnerScalarExterior true (fun y s => -siuBochnerScalarExterior false
            (siuBochnerPairing h f β β) y s) z :=
        funext (modifiedBochnerScalarExterior_germ true z (germ.mono fun _ eq => funext eq.1))
      rw [eqDeriv, modifiedBochnerScalarExterior_neg]
      funext s
      exact neg_eq_iff_eq_neg.mpr
        (modifiedBochnerScalarExterior_anticommute true false _ z scalarSmoothβ s)
    · have conjugate_eq : (fun y s => star (siuBochnerPairing h f α α y (fun j => (s j).swap))) =
          (fun y s => -siuBochnerPairing h f α α y s) := by
        funext y s
        exact modifiedBochnerSelfPairing_star h f α y s (herm (f y))
      have eqDeriv : siuBochnerScalarExterior false pairedα z = siuBochnerScalarExterior false
          (siuBochnerScalarExterior true (siuBochnerPairing h f α α)) z :=
        funext (modifiedBochnerScalarExterior_germ false z (germ.mono fun _ eq => funext eq.2))
      rw [eqDeriv]
      dsimp only [dolbeaultα]
      rw [conjugate_eq]
      have negate (bar : Bool) {p : ℕ}
          (a : (Fin (d + 2) → ℂ) → (Fin p → Sum (Fin (d + 2)) (Fin (d + 2))) → ℂ) :
          siuBochnerScalarExterior bar (fun y s => -a y s) =
            fun y s => -siuBochnerScalarExterior bar a y s := funext fun y =>
        modifiedBochnerScalarExterior_neg bar y a
      rw [negate true, modifiedBochnerScalarExterior_neg]
  obtain ⟨smoothβ, smoothα, derivativeβ, derivativeα⟩ := local_calculus
  have supportB : ∀ y s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ 1 → B y s = 0 := by
    intro y s outside
    exact modifiedBochnerCovExterior_support (hol := 1) true h f α
      (fun w v hv => modifiedBochnerDifferential_support false f w v hv) y s outside
  have supportβ : ∀ y s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ 2 → pairedβ y s = 0 := by
    intro y s outside
    exact modifiedBochnerPairing_support (hol_first := 1) (hol_second := 0) h f B β y s
      (supportB y) (modifiedBochnerDifferential_support true f y) outside
  have supportα : ∀ y s, (∑ j, modifiedBochnerHolWeight (s j)) ≠ 1 → pairedα y s = 0 := by
    intro y s outside
    exact modifiedBochnerPairing_support (hol_first := 1) (hol_second := 1) h f B α y s
      (supportB y) (modifiedBochnerDifferential_support false f y) outside
  have localIdentity : ∀ slots : Fin 4 → Sum (Fin (d + 2)) (Fin (d + 2)),
      (∑ j, modifiedBochnerHolWeight (slots j)) = 2 →
      siuBochnerScalarExterior false P z slots + siuBochnerScalarExterior true P z slots =
        dolbeaultβ slots + dolbeaultα slots := by
    intro slots balanced
    have p_eq : P = fun y s => pairedβ y s - pairedα y s :=
      modifiedBochnerPairing_sub_right h f B β α
    have vanishβ := modifiedBochnerScalarExterior_support false z pairedβ supportβ slots
      (by rw [balanced]; decide)
    have vanishα := modifiedBochnerScalarExterior_support true z pairedα supportα slots
      (by rw [balanced]; decide)
    rw [p_eq, modifiedBochnerScalarExterior_sub false z smoothβ smoothα,
      modifiedBochnerScalarExterior_sub true z smoothβ smoothα, vanishβ, vanishα, derivativeβ,
      zero_sub, sub_zero, ← congrFun derivativeα slots]
    exact add_comm ..
  let A := pluriharmonicMixedDerivative (fun j : Fin (d + 2) => Pi.single j (1 : ℂ))
    f (siuBochnerChristoffel h) z
  have norm_id : siuBochnerMixedNormSq g (h (f z)) A = normSq := by
    rw [show g = 1 from he, modifiedBochnerMixedNorm_one]
    dsimp only [normSq, H, A, β]
    simp_rw [modifiedBochnerMixed_eval]
  have identity := siu_bochner_identity om hω η hη e b u hu hh x t
  change (siuBochnerWedgeKahler (r := d) (by omega) g dolbeaultβ t =
      (4 * (siuBochnerMixedNormSq g (h (f z)) A : ℂ) + (Q : ℂ)) * siuBochnerVolume g t) ∧
    ((4 * (siuBochnerMixedNormSq g (h (f z)) A : ℂ) + (Q : ℂ)) * siuBochnerVolume g t =
      siuBochnerWedgeKahler (r := d) (by omega) g dolbeaultα t) at identity
  rw [norm_id] at identity
  rw [modifiedBochnerWedge_congr_mixed (r := d) (by omega) g _ _ localIdentity t,
    modifiedBochnerWedge_add, identity.1, ← identity.2]
  ring