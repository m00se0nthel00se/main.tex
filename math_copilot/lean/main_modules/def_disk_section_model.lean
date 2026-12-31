-- def_disk_section_model: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Set
open scoped ENNReal Manifold

/-- Logarithmic time at radius `R`. -/
noncomputable def diskLogRadius (R : ℝ) : ℝ := Real.log (1 / R)

/-- The lift plane is the Euclidean plane `ℂ`, with coordinates `t = re` and `θ = im`. -/
def diskHalfCylinder (R : ℝ) : Set ℂ := {p | diskLogRadius R < p.re}

/-- Positive angular deck translation. -/
noncomputable def diskAngularShift (R : ℝ) (p : diskHalfCylinder R) : diskHalfCylinder R :=
  ⟨p.1 + ⟨0, 2 * Real.pi⟩, by simpa [diskHalfCylinder] using p.2⟩

/-- A section over the punctured disk, specified by its twisted lift. -/
structure DiskSection {Z : Type*} [MetricSpace Z] (R : ℝ) (I : Z ≃ᵢ Z) where
  toFun : diskHalfCylinder R → Z
  equivariant : ∀ p, toFun (diskAngularShift R p) = I (toFun p)

/-- The half-open sector of the lift corresponding to `0 ≤ arg z < 2π`. -/
def diskSector (R : ℝ) : Set (diskHalfCylinder R) := {p | p.1.im ∈ Ico 0 (2 * Real.pi)}

/-- The open Euclidean rectangle between logarithmic times `a` and `b`. -/
def diskCylinderRect (a b : ℝ) : Set ℂ :=
  {p | p.re ∈ Ioo a b ∧ p.im ∈ Ioo 0 (2 * Real.pi)}

/-- The open fundamental rectangle for the annulus with radii `r`, `R'`. -/
def diskAnnulusRect (r R' : ℝ) : Set ℂ := diskCylinderRect (diskLogRadius R') (diskLogRadius r)

/-- Inclusion of the smaller disk's lift in the larger disk's lift. -/
def diskHalfCylinderInclusion {R R' : ℝ} (hR' : 0 < R') (h : R' < R)
    (p : diskHalfCylinder R') : diskHalfCylinder R :=
  ⟨p.1, (Real.log_le_log (one_div_pos.mpr (hR'.trans h))
    (one_div_le_one_div_of_le hR' h.le)).trans_lt p.2⟩

/-- Restriction to the punctured disk of smaller positive radius. -/
def DiskSection.restrict {Z : Type*} [MetricSpace Z] {R R' : ℝ} {I : Z ≃ᵢ Z}
    (f : DiskSection R I) (hR' : 0 < R') (h : R' < R) : DiskSection R' I :=
  ⟨f.toFun ∘ diskHalfCylinderInclusion hR' h,
    fun p => f.equivariant (diskHalfCylinderInclusion hR' h p)⟩

theorem DiskSection.restrict_apply {Z : Type*} [MetricSpace Z] {R R' : ℝ} {I : Z ≃ᵢ Z}
    (f : DiskSection R I) (hR' : 0 < R') (h : R' < R) (p : diskHalfCylinder R') :
    (f.restrict hR' h).toFun p = f.toFun (diskHalfCylinderInclusion hR' h p) := rfl

/-- Ambient representative for the KS API, filled off the lift by one of its interior values. -/
noncomputable def DiskSection.ambient {Z : Type*} [MetricSpace Z] {R : ℝ} {I : Z ≃ᵢ Z}
    (f : DiskSection R I) (p : ℂ) : Z := by
  classical
  exact if hp : p ∈ diskHalfCylinder R then f.toFun ⟨p, hp⟩ else
    f.toFun ⟨⟨diskLogRadius R + 1, 0⟩, by change diskLogRadius R < diskLogRadius R + 1; linarith⟩

/-- The standard Euclidean tangent metric in the lift plane is continuous. -/
instance diskCylinderContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := 1)

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {R : ℝ} {I : Z ≃ᵢ Z}

/-- The annular energy is the Euclidean KS energy on the open fundamental rectangle. -/
noncomputable def DiskSection.energy (f : DiskSection R I) {U : Set ℂ}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f.ambient) (r R' : ℝ)
    (_hsub : diskAnnulusRect r R' ⊆ U)
    (_hLift : diskAnnulusRect r R' ⊆ diskHalfCylinder R) : ℝ≥0∞ :=
  ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect r R')

/-- The defining rectangle formula for the annular energy. -/
theorem DiskSection.energy_add (f : DiskSection R I) {U : Set ℂ}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f.ambient) (r R' : ℝ)
    (hsub : diskAnnulusRect r R' ⊆ U) (hLift : diskAnnulusRect r R' ⊆ diskHalfCylinder R) :
    f.energy hf r R' hsub hLift =
      ksEnergy 𝓘(ℝ, ℂ) hf (diskCylinderRect (Real.log (1 / R')) (Real.log (1 / r))) := rfl

/-- The open rectangle is open. -/
theorem diskCylinderRect_isOpen (a b : ℝ) : IsOpen (diskCylinderRect a b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- The closure of the open rectangle lies in the closed rectangle. -/
theorem diskCylinderRect_closure_subset (a b : ℝ) :
    closure (diskCylinderRect a b) ⊆ Icc a b ×ℂ Icc 0 (2 * Real.pi) := by
  refine closure_minimal ?_ (isClosed_Icc.reProdIm isClosed_Icc)
  intro p hp
  exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- Local one-dimensional model of an interval at a point of its closure: a sign `s`
(`1` at the left endpoint, `-1` at the right endpoint, `0` inside) and a radius `δ`.
The condition `0 < s * t + (1 - s ^ 2)` reads `0 < t`, `t < 0`, `True` respectively. -/
theorem diskInterval_local {lo hi u : ℝ} (h : lo < hi) (h1 : lo ≤ u) (h2 : u ≤ hi) :
    ∃ s δ : ℝ, 0 < δ ∧ (s = 1 ∨ s = -1 ∨ s = 0) ∧ (s = 0 → lo < u ∧ u < hi) ∧
      ∀ t : ℝ, |t| < δ → ((lo < u + t ∧ u + t < hi) ↔ 0 < s * t + (1 - s ^ 2)) := by
  rcases h1.eq_or_lt with rfl | h1
  · refine ⟨1, hi - lo, by linarith, Or.inl rfl, by norm_num, fun t ht => ?_⟩
    rw [abs_lt] at ht
    constructor
    · intro h; linarith [h.1]
    · intro h; constructor <;> linarith
  rcases h2.eq_or_lt with rfl | h2
  · refine ⟨-1, u - lo, by linarith, Or.inr (Or.inl rfl), by norm_num, fun t ht => ?_⟩
    rw [abs_lt] at ht
    constructor
    · intro h; linarith [h.2]
    · intro h; constructor <;> linarith
  · refine ⟨0, min (u - lo) (hi - u), lt_min (by linarith) (by linarith), Or.inr (Or.inr rfl),
      fun _ => ⟨h1, h2⟩, fun t ht => ?_⟩
    rw [lt_min_iff, abs_lt, abs_lt] at ht
    constructor
    · intro _; norm_num
    · intro _; constructor <;> linarith [ht.1.1, ht.2.2]

/-- The two-dimensional sign model: a half-plane or a quadrant is the open epigraph of
`m ↦ |σ τ| |m|` in the rotated coordinates `(σ r + τ i, -τ r + σ i)`. -/
theorem diskCorner_model {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1 ∨ σ = 0) (hτ : τ = 1 ∨ τ = -1 ∨ τ = 0)
    (hne : ¬ (σ = 0 ∧ τ = 0)) (r i : ℝ) :
    (0 < σ * r + (1 - σ ^ 2) ∧ 0 < τ * i + (1 - τ ^ 2)) ↔
      |σ * τ| * |-τ * r + σ * i| < σ * r + τ * i := by
  rw [← abs_mul, abs_lt]
  rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl
  all_goals first
    | exact absurd ⟨rfl, rfl⟩ hne
    | (constructor
       · rintro ⟨h1, h2⟩; constructor <;> linarith
       · rintro ⟨h1, h2⟩; constructor <;> linarith)

/-- The linear change of coordinates adapted to the sign pattern `(σ, τ)`. -/
def diskCornerLinearEquiv (σ τ : ℝ) (h : σ ^ 2 + τ ^ 2 ≠ 0) :
    ℂ ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) where
  toFun z := (σ * z.re + τ * z.im, WithLp.toLp 2 (fun _ => -τ * z.re + σ * z.im))
  map_add' z z' := by
    refine Prod.ext ?_ ?_
    · simp only [Complex.add_re, Complex.add_im, Prod.fst_add]; ring
    · ext j
      simp only [Complex.add_re, Complex.add_im, Prod.snd_add, PiLp.add_apply]; ring
  map_smul' c z := by
    refine Prod.ext ?_ ?_
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, RingHom.id_apply, Prod.smul_fst, smul_eq_mul]; ring
    · ext j
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, RingHom.id_apply, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring
  invFun p := ⟨(σ * p.1 - τ * p.2 0) / (σ ^ 2 + τ ^ 2), (τ * p.1 + σ * p.2 0) / (σ ^ 2 + τ ^ 2)⟩
  left_inv z := by
    apply Complex.ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · ext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp only; field_simp; ring

/-- Reduction of the Lipschitz graph condition at `x` to a pointwise description of `U`
in the linear coordinates `e` on an open neighbourhood `W` of the origin. -/
theorem diskLipschitzChart_of_local {n : ℕ} (U : Set ℂ) (x : ℂ)
    (e : ℂ ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : ℝ × EuclideanSpace ℝ (Fin n)) ∈ W)
    (hloc : ∀ p ∈ W, (x + e.symm p ∈ U ↔ g p.2 < p.1)) :
    0 ∈ W ∧ W ⊆ (fun y => e (y - x)) '' univ ∧
      ((fun y => e (y - x)) '' U) ∩ W = {p | g p.2 < p.1} ∩ W := by
  refine ⟨h0, fun p _ => ⟨x + e.symm p, mem_univ _, by simp⟩, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hpW⟩
    refine ⟨(hloc _ hpW).1 ?_, hpW⟩
    simpa using hy
  · rintro ⟨hgp, hpW⟩
    exact ⟨⟨x + e.symm p, (hloc p hpW).2 hgp, by simp⟩, hpW⟩

/-- Existence of a Lipschitz graph chart at a point where the set is locally a half-plane or
a quadrant with sign pattern `(σ, τ)`. -/
theorem diskLipschitzChart_exists {n : ℕ} (hn : n = 1) (U : Set ℂ) (x : ℂ) {σ τ δ : ℝ}
    (hσ : σ = 1 ∨ σ = -1 ∨ σ = 0) (hτ : τ = 1 ∨ τ = -1 ∨ τ = 0) (hne : ¬ (σ = 0 ∧ τ = 0))
    (hδ : 0 < δ)
    (hloc : ∀ z : ℂ, |z.re| < δ → |z.im| < δ →
      (x + z ∈ U ↔ (0 < σ * z.re + (1 - σ ^ 2) ∧ 0 < τ * z.im + (1 - τ ^ 2)))) :
    ∃ (e : ℂ ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : NNReal)
      (W : Set (ℝ × EuclideanSpace ℝ (Fin n))),
      LipschitzWith K g ∧ g 0 = 0 ∧ IsOpen W ∧ 0 ∈ W ∧ W ⊆ (fun y => e (y - x)) '' univ ∧
        ((fun y => e (y - x)) '' U) ∩ W = {p | g p.2 < p.1} ∩ W := by
  subst hn
  have h : σ ^ 2 + τ ^ 2 ≠ 0 := by
    intro h0
    have h1 : σ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg τ]
    have h2 : τ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg τ]
    exact hne ⟨h1, h2⟩
  set e : ℂ ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
    (diskCornerLinearEquiv σ τ h).toContinuousLinearEquiv with he
  refine ⟨e, fun m => |σ * τ| * |m 0|, ⟨|σ * τ|, abs_nonneg _⟩,
    e.symm ⁻¹' {z : ℂ | |z.re| < δ ∧ |z.im| < δ}, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun m m' => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have := PiLp.norm_apply_le (m - m') 0
    rw [dist_eq_norm]
    simpa using this
  · simp
  · have hopen : IsOpen {z : ℂ | |z.re| < δ ∧ |z.im| < δ} :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    exact hopen.preimage e.symm.continuous
  · refine diskLipschitzChart_of_local U x e (fun m => |σ * τ| * |m 0|)
      (e.symm ⁻¹' {z : ℂ | |z.re| < δ ∧ |z.im| < δ}) ?_ ?_
    · simp [hδ]
    · intro p hp
      rw [hloc _ hp.1 hp.2, diskCorner_model hσ hτ hne]
      have hp' : e (e.symm p) = p := e.apply_symm_apply p
      have h1 : σ * (e.symm p).re + τ * (e.symm p).im = p.1 := by
        conv_rhs => rw [← hp']
        rfl
      have h2 : -τ * (e.symm p).re + σ * (e.symm p).im = p.2 0 := by
        conv_rhs => rw [← hp']
        rfl
      rw [h1, h2]

/-- A nonempty finite rectangle has Lipschitz boundary, including at the corners. -/
theorem diskCylinderRect_isKSLipschitzDomain {a b : ℝ} (hab : a < b) :
    IsKSLipschitzDomain 𝓘(ℝ, ℂ) (diskCylinderRect a b) := by
  have hopen : IsOpen (diskCylinderRect a b) := diskCylinderRect_isOpen a b
  refine ⟨hopen, fun x hx => ?_⟩
  rw [hopen.frontier_eq] at hx
  obtain ⟨hxc, hxU⟩ := hx
  have hcl := diskCylinderRect_closure_subset a b hxc
  obtain ⟨σ, δ₁, hδ₁, hσ, hσ0, hre⟩ := diskInterval_local hab hcl.1.1 hcl.1.2
  obtain ⟨τ, δ₂, hδ₂, hτ, hτ0, him⟩ := diskInterval_local Real.two_pi_pos hcl.2.1 hcl.2.2
  have hne : ¬ (σ = 0 ∧ τ = 0) := fun h => hxU ⟨hσ0 h.1, hτ0 h.2⟩
  have hloc : ∀ z : ℂ, |z.re| < min δ₁ δ₂ → |z.im| < min δ₁ δ₂ →
      (x + z ∈ diskCylinderRect a b ↔
        (0 < σ * z.re + (1 - σ ^ 2) ∧ 0 < τ * z.im + (1 - τ ^ 2))) := by
    intro z hz1 hz2
    rw [← hre z.re (hz1.trans_le (min_le_left _ _)), ← him z.im (hz2.trans_le (min_le_right _ _))]
    simp [diskCylinderRect]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    PartialEquiv.refl_target, id_eq, inter_univ, image_id]
  exact diskLipschitzChart_exists (by simp [Complex.finrank_real_complex]) _ x hσ hτ hne
    (lt_min hδ₁ hδ₂) hloc

/-- A finite rectangle has compact closure. -/
theorem diskCylinderRect_isCompact_closure (a b : ℝ) :
    IsCompact (closure (diskCylinderRect a b)) :=
  (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset isClosed_closure
    (diskCylinderRect_closure_subset a b)

/-- The open bottom face of the finite cylinder, as a subset of its frontier. -/
def diskCylinderBottom (a b : ℝ) : Set (frontier (diskCylinderRect a b)) :=
  {p | p.1.re = a ∧ p.1.im ∈ Ioo 0 (2 * Real.pi)}

/-- The boundary value on the outer circle is the KS trace on the finite cylinder,
restricted to the bottom face. The angular endpoints do not affect the trace. -/
noncomputable def DiskSection.boundaryTrace (f : DiskSection R I) (T : ℝ)
    (hT : diskLogRadius R < T)
    (hf : HasFiniteKSEnergy 𝓘(ℝ, ℂ) (diskCylinderRect (diskLogRadius R) T) f.ambient) :
    AEEqFun (frontier (diskCylinderRect (diskLogRadius R) T)) Z
      ((ksBoundaryMeasure ℂ (diskCylinderRect (diskLogRadius R) T)).restrict
        (diskCylinderBottom (diskLogRadius R) T)) :=
  let tr := ksTrace 𝓘(ℝ, ℂ) (diskCylinderRect_isKSLipschitzDomain hT)
    (diskCylinderRect_isCompact_closure _ _) hf.localEnergy hf.energy_lt_top hf.l2
  AEEqFun.mk tr (tr.aestronglyMeasurable.mono_measure Measure.restrict_le_self)

/-- A continuous extension represents the trace on the outer circle. -/
theorem DiskSection.boundaryTrace_eq_continuousExtension (f : DiskSection R I) (T : ℝ)
    (hT : diskLogRadius R < T)
    (hf : HasFiniteKSEnergy 𝓘(ℝ, ℂ) (diskCylinderRect (diskLogRadius R) T) f.ambient)
    (F : ℂ → Z) (hF : ContinuousOn F (closure (diskCylinderRect (diskLogRadius R) T)))
    (heq : EqOn f.ambient F (diskCylinderRect (diskLogRadius R) T)) :
    (f.boundaryTrace T hT hf : frontier (diskCylinderRect (diskLogRadius R) T) → Z)
      =ᵐ[(ksBoundaryMeasure ℂ (diskCylinderRect (diskLogRadius R) T)).restrict
        (diskCylinderBottom (diskLogRadius R) T)] (fun p => F p.1) := by
  have h1 := ksTrace_eq_continuousExtension 𝓘(ℝ, ℂ) (diskCylinderRect_isKSLipschitzDomain hT)
    (diskCylinderRect_isCompact_closure _ _) f.ambient F hf.localEnergy hf.energy_lt_top hf.l2
    hF heq
  exact (AEEqFun.coeFn_mk _ _).trans (h1.filter_mono ae_restrict_le)