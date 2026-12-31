-- def_local_monodromy: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped unitInterval

universe u v w

abbrev LocalMonodromyDisc (r : ℝ) := ↥(Metric.ball (0 : ℂ) r \ {0})

noncomputable def localMeridianPoint (r : ℝ) (hr : 0 < r) : LocalMonodromyDisc r :=
  ⟨((r / 2 : ℝ) : ℂ), by
    constructor
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < r / 2 by positivity)]
      linarith
    · exact Complex.ofReal_ne_zero.mpr (show r / 2 ≠ 0 by positivity)⟩

/-- The counterclockwise meridian at radius `r / 2`, the radius-rescaled
meridian of `TauCeti.zpowers_puncturedDiscCircle_eq_top`. -/
noncomputable def localPositiveMeridian (r : ℝ) (hr : 0 < r) :
    Path (localMeridianPoint r hr) (localMeridianPoint r hr) where
  toFun t := ⟨((r / 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I), by
    constructor
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero,
        mul_one, Real.norm_eq_abs, abs_of_pos (show 0 < r / 2 by positivity)]
      linarith
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show r / 2 ≠ 0 by positivity))
        (Complex.exp_ne_zero _)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp [localMeridianPoint]
  target' := by apply Subtype.ext; simp [localMeridianPoint, Complex.exp_two_pi_mul_I]

noncomputable def localMeridianClass {X : Type w} [TopologicalSpace X]
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, X)) :
    FundamentalGroup X (f (localMeridianPoint r hr)) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((localPositiveMeridian r hr).map f.continuous))

/-- The endpoint deck element, using `unop` of the multiplicative covering monodromy.
This convention is anti-multiplicative in the loop class; the monodromy with values
in `Gᵐᵒᵖ`, before applying `unop`, is the one used as a homomorphism.
It is `IsQuotientCoveringMap.fundamentalGroupEquiv` when the total space is simply
connected; the definition does not require this hypothesis.
For the quotient manifold, `hp` is supplied by
`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`. -/
noncomputable def localMonodromy {G : Type u} {M : Type v} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, MulAction.orbitRel.Quotient G M))
    (e : {m : M // Quotient.mk (MulAction.orbitRel G M) m = f (localMeridianPoint r hr)}) : G :=
  (hp.fundamentalGroupToMulOpposite e (localMeridianClass hr f)).unop

theorem localMonodromy_eq_unop {G : Type u} {M : Type v} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, MulAction.orbitRel.Quotient G M))
    (e : {m : M // Quotient.mk (MulAction.orbitRel G M) m = f (localMeridianPoint r hr)}) :
    localMonodromy hp hr f e =
      (hp.fundamentalGroupToMulOpposite e (localMeridianClass hr f)).unop := rfl

/-- The lift of the image of the positive meridian with initial value `e`. -/
noncomputable def localMeridianLift {G : Type u} {M : Type v} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, MulAction.orbitRel.Quotient G M))
    (e : {m : M // Quotient.mk (MulAction.orbitRel G M) m = f (localMeridianPoint r hr)}) :
    C(unitInterval, M) :=
  let γ := (localPositiveMeridian r hr).map f.continuous
  hp.isCoveringMap.liftPath γ e (γ.source.trans e.property.symm)

theorem localMonodromy_smul_eq_endpoint {G : Type u} {M : Type v} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, MulAction.orbitRel.Quotient G M))
    (e : {m : M // Quotient.mk (MulAction.orbitRel G M) m = f (localMeridianPoint r hr)}) :
    localMonodromy hp hr f e • e.val = localMeridianLift hp hr f e 1 := by
  calc
    _ = (hp.isCoveringMap.monodromy (localMeridianClass hr f).asHom e).val :=
      hp.unop_fundamentalGroupToMulOpposite_smul
    _ = _ := hp.isCoveringMap.coe_monodromy_mk ((localPositiveMeridian r hr).map f.continuous) e

/-- The logarithmic half-plane covering the radius-`r` punctured disk. -/
abbrev LocalMonodromyHalfPlane (r : ℝ) := {w : ℂ // w.re < Real.log r}

/-- The restriction of the exponential from `Complex.isAddQuotientCoveringMap_exp`. -/
noncomputable def localMonodromyExp (r : ℝ) (hr : 0 < r) :
    C(LocalMonodromyHalfPlane r, LocalMonodromyDisc r) where
  toFun w := ⟨Complex.exp w.val, by
    constructor
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr w.property).trans_eq (Real.exp_log hr)
    · exact Complex.exp_ne_zero w.val⟩
  continuous_toFun := by fun_prop

noncomputable def localMonodromyLogPoint (r : ℝ) (hr : 0 < r) : LocalMonodromyHalfPlane r :=
  ⟨(Real.log (r / 2) : ℂ), Real.log_lt_log (by positivity) (by linarith)⟩

/-- The deck translation in the positive meridian direction. -/
noncomputable def localMonodromyShift {r : ℝ} (w : LocalMonodromyHalfPlane r) :
    LocalMonodromyHalfPlane r :=
  ⟨w.val + 2 * (Real.pi : ℂ) * Complex.I, by
    simpa [Complex.add_re, Complex.mul_I_re, Complex.mul_im] using w.property⟩

/-- For a lift through `e`, the positive shift acts by exactly the local monodromy. -/
theorem localMonodromy_eq_iff_shift {G : Type u} {M : Type v} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, MulAction.orbitRel.Quotient G M))
    (e : {m : M // Quotient.mk (MulAction.orbitRel G M) m = f (localMeridianPoint r hr)})
    (F : C(LocalMonodromyHalfPlane r, M))
    (hF : Quotient.mk (MulAction.orbitRel G M) ∘ F = ⇑(f.comp (localMonodromyExp r hr)))
    (he : F (localMonodromyLogPoint r hr) = e.val) (g : G) :
    localMonodromy hp hr f e = g ↔ ∀ w, F (localMonodromyShift w) = g • F w := by
  let L : C(unitInterval, LocalMonodromyHalfPlane r) :=
    { toFun := fun t => ⟨(Real.log (r / 2) : ℂ) +
        (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I), by
          simpa [localMonodromyLogPoint, Complex.add_re, Complex.mul_I_re] using
            (localMonodromyLogPoint r hr).property⟩
      continuous_toFun := by fun_prop }
  have hL₀ : L 0 = localMonodromyLogPoint r hr := by
    apply Subtype.ext
    simp [L, localMonodromyLogPoint]
  have hL₁ : L 1 = localMonodromyShift (localMonodromyLogPoint r hr) := by
    apply Subtype.ext
    simp [L, localMonodromyShift, localMonodromyLogPoint]
  have hL t : localMonodromyExp r hr (L t) = localPositiveMeridian r hr t := by
    apply Subtype.ext
    change Complex.exp ((Real.log (r / 2) : ℂ) + _) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity : 0 < r / 2)]
    rfl
  let γ := (localPositiveMeridian r hr).map f.continuous
  have hΓ : (F.comp L) = localMeridianLift hp hr f e := by
    change F.comp L = hp.isCoveringMap.liftPath γ.toContinuousMap e
      (γ.source.trans e.property.symm)
    apply (hp.isCoveringMap.eq_liftPath_iff' (γ.source.trans e.property.symm)).mpr
    constructor
    · funext t
      change Quotient.mk (MulAction.orbitRel G M) (F (L t)) = f (localPositiveMeridian r hr t)
      exact (congrFun hF (L t)).trans (congrArg f (hL t))
    · change F (L 0) = e.val
      rw [hL₀, he]
  have hbase : F (localMonodromyShift (localMonodromyLogPoint r hr)) =
      localMonodromy hp hr f e • e.val := by
    rw [← hL₁, localMonodromy_smul_eq_endpoint]
    exact congrArg (fun H : C(unitInterval, M) => H 1) hΓ
  constructor
  · intro hg
    letI : PreconnectedSpace (LocalMonodromyHalfPlane r) :=
      Subtype.preconnectedSpace
        ((convex_Iio (𝕜 := ℝ) (Real.log r)).linear_preimage
          Complex.reCLM.toLinearMap).isPreconnected
    letI : ContinuousConstSMul G M := hp.toContinuousConstSMul
    have hshift : Continuous (localMonodromyShift (r := r)) := by
      unfold localMonodromyShift
      fun_prop
    have hexp (w : LocalMonodromyHalfPlane r) :
        localMonodromyExp r hr (localMonodromyShift w) = localMonodromyExp r hr w := by
      apply Subtype.ext
      change Complex.exp (w.val + 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp w.val
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hproj : Quotient.mk (MulAction.orbitRel G M) ∘ (fun w => F (localMonodromyShift w)) =
        Quotient.mk (MulAction.orbitRel G M) ∘ (fun w => g • F w) := by
      funext w
      simp only [Function.comp_apply, hp.map_smul]
      exact (congrFun hF (localMonodromyShift w)).trans
        ((congrArg f (hexp w)).trans (congrFun hF w).symm)
    have H := hp.isCoveringMap.eq_of_comp_eq (F.continuous.comp hshift)
      (F.continuous.const_smul g) hproj (localMonodromyLogPoint r hr) (by
        change F (localMonodromyShift (localMonodromyLogPoint r hr)) =
          g • F (localMonodromyLogPoint r hr)
        rw [hbase, hg, he])
    exact congrFun H
  · intro h
    have hs := h (localMonodromyLogPoint r hr)
    rw [hbase, he] at hs
    let x := f (localMeridianPoint r hr)
    apply hp.toPermFiber_ext x e
    apply Subtype.ext
    exact (hp.toPermFiber_apply_apply_coe x _ e).trans
      (hs.trans (hp.toPermFiber_apply_apply_coe x g e).symm)

theorem localMonodromy_change_lift {G : Type u} {M : Type v} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    {r : ℝ} (hr : 0 < r) (f : C(LocalMonodromyDisc r, MulAction.orbitRel.Quotient G M))
    (e e' : {m : M // Quotient.mk (MulAction.orbitRel G M) m = f (localMeridianPoint r hr)}) :
    IsConj (localMonodromy hp hr f e) (localMonodromy hp hr f e') := by
  obtain ⟨a, ha⟩ := hp.exists_toPermFiber_eq e e'
  refine isConj_iff.mpr ⟨a, ?_⟩
  simpa only [ha, MulOpposite.unop_op, localMonodromy_eq_unop] using
    (congrArg MulOpposite.unop
      (hp.fundamentalGroupToMulOpposite_toPermFiber
        (g := a) (e := e) (γ := localMeridianClass hr f))).symm