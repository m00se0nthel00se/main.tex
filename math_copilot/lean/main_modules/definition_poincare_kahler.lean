-- definition_poincare_kahler: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_poincare_kahler_b93ef452) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry TopologicalSpace TauCeti Manifold
open scoped Manifold ContDiff TauCeti.ComplexManifold BigOperators

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary}

/-- The open part of a component with the other components deleted. -/
def QPCompactification.SNCBoundary.smoothComponent (B : C.SNCBoundary)
    (j : Fin B.numComponents) : Opens (B.component j) where
  carrier := (⋃ l : {l : Fin B.numComponents // l ≠ j},
    (Subtype.val : B.component j → C.analyticSpace) ⁻¹' B.component l.1)ᶜ
  is_open' := (isClosed_iUnion_of_finite fun (l : {l : Fin B.numComponents // l ≠ j}) =>
    (B.component_closed l.1).preimage continuous_subtype_val).isOpen_compl

/-- The map from a punctured component into the compactification. -/
def QPCompactification.SNCBoundary.smoothComponentInclusion (B : C.SNCBoundary)
    (j : Fin B.numComponents) : B.smoothComponent j → C.analyticSpace :=
  fun x => x.1.1

/-- Local presentation of a Hermitian metric on the divisor line and the squared
norm of its defining section. Frame weights are squared lengths. -/
structure PoincareSectionNorm {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace A] [ChartedSpace F A] (D : Set A) where
  line : HolomorphicLineBundleAtlas F A
  definingSection : ∀ x, line.Fiber x
  equation : line.Index → A → ℂ
  reduced : ∀ i, IsReducedHypersurfaceEquation (E := F) D (line.domain i) (equation i)
  section_eq : ∀ i x (hx : x ∈ line.domain i),
    definingSection x = line.frame i x hx (equation i x)
  weight : line.Index → A → ℝ
  weight_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (weight i) (line.domain i)
  weight_pos : ∀ i x, x ∈ line.domain i → 0 < weight i x
  weight_transition : ∀ i j x, x ∈ line.domain i ∩ line.domain j →
    weight j x = Complex.normSq (line.transition i j x) * weight i x
  normSq : A → ℝ
  normSq_eq : ∀ i x, x ∈ line.domain i →
    normSq x = Complex.normSq (equation i x) * weight i x

/-- The height `c₀ + log |σ|⁻²`, used off the section's zero divisor. -/
noncomputable def poincareLogHeight {A : Type} (c₀ : ℝ) (normSq : A → ℝ) (x : A) : ℝ :=
  c₀ - Real.log (normSq x)

/-- The value of `(i/2) ∂∂̄ f` on real tangent vectors, in TauCeti's
conjugate-linear-first Levi convention. -/
noncomputable def poincareLeviTwoFormValue {F X : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] (f : X → ℝ) (x : X) (v w : F) : ℝ :=
  (manifoldLeviForm F f x v w).im

/-- Evaluation of a smooth two-form on an ordered pair. -/
def poincareTwoFormValue {F X : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ, F) ∞ X]
    (form : SmoothTwoForm 𝓘(ℝ, F) X) (x : X) (v w : F) : ℝ :=
  form.val x ![v, w]

/-- A Kähler form and its corresponding smooth Riemannian metric. -/
structure PoincareKahlerPair (F X : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace X] [ChartedSpace F X]
    [IsManifold 𝓘(ℂ, F) ∞ X] where
  form : SmoothTwoForm 𝓘(ℝ, F) X
  isKahler : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F X)
  metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : X => TangentSpace 𝓘(ℝ, F) x)
  metric_eq : ∀ (x : X) (v w : F), metric.inner x v w =
    poincareTwoFormValue form x v (Complex.I • w)

/-- The chosen background and Hermitian metrics on the compactification.
On crossing charts the coordinate defining equation has a unit frame. -/
structure QPCompactification.PoincareKahlerInput (C : QPCompactification S)
    {B : C.SNCBoundary} (N : C.NormalTubes B) where
  background : letI := N.ambientCharts; letI := N.ambientReal
    SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) C.analyticSpace
  background_kahler : letI := N.ambientCharts; letI := N.ambientComplex
    letI := N.ambientReal
    background.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) C.analyticSpace)
  sectionNorm : letI := N.ambientCharts
    ∀ j : Fin B.numComponents, PoincareSectionNorm (F := ℂ × ℂ) (B.component j)
  crossing_unit : letI := N.ambientCharts
    ∀ (p : B.crossings) (j : {j : Fin B.numComponents // p.1 ∈ B.component j}),
      let c := N.crossingChart p
      let H := sectionNorm j.1
      ∃ i : H.line.Index, H.line.domain i = c.chart.source ∧
        ∀ y ∈ c.chart.source, H.weight i y = 1 ∧
          H.equation i y = (if c.axis j then (c.chart y).2 else (c.chart y).1)
  c₀ : ℝ
  height_ge_one : letI := N.ambientCharts
    ∀ (j : Fin B.numComponents) (x : C.analyticSpace), x ∉ B.component j →
      1 ≤ poincareLogHeight c₀ (sectionNorm j).normSq x

/-- The height of a boundary component on the open manifold. -/
noncomputable def QPCompactification.PoincareKahlerInput.T {N : C.NormalTubes B}
    (P : C.PoincareKahlerInput N) (j : Fin B.numComponents) (x : M) : ℝ :=
  letI := N.ambientCharts
  poincareLogHeight P.c₀ (P.sectionNorm j).normSq (C.inclusion x)

/-- The defining pointwise formula for the form on the divisor complement. -/
noncomputable def QPCompactification.PoincareKahlerInput.openFormValue {N : C.NormalTubes B}
    (P : C.PoincareKahlerInput N) (multiple : ℝ) (x : M) (v w : E) : ℝ :=
  letI := N.ambientCharts
  letI := N.ambientReal
  let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x
  multiple * poincareTwoFormValue P.background (C.inclusion x) (d v) (d w) -
    ∑ j, poincareLeviTwoFormValue (fun y : M => Real.log (P.T j y)) x v w

/-- On the divisor complement the Kähler pair realizes the logarithmic formula
for the selected positive scaling of the background. -/
structure PoincareOpenData {N : C.NormalTubes B} (P : C.PoincareKahlerInput N) where
  multiple : ℝ
  multiple_pos : 0 < multiple
  pair : PoincareKahlerPair E M
  height_ge_one : ∀ j x, 1 ≤ P.T j x
  formula : ∀ x v w, poincareTwoFormValue pair.form x v w = P.openFormValue multiple x v w

theorem PoincareOpenData.one_le_T {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
    (K : PoincareOpenData P) (j : Fin B.numComponents) (x : M) :
    1 ≤ P.T j x := K.height_ge_one j x

/-- The underlying form of the Kähler pair is the rescaled background minus
the sum of the logarithmic corrections. -/
theorem PoincareOpenData.isKahler {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
    (K : PoincareOpenData P) (x : M) (v w : E) :
    poincareTwoFormValue K.pair.form x v w = P.openFormValue K.multiple x v w := K.formula x v w

/-- The Poincaré forms and metrics on the complement and on each punctured component.
`curvature` extends `(i/2) ∂∂̄ Tⱼ` smoothly across the divisor. -/
structure QPCompactification.PoincareKahler (C : QPCompactification S)
    {B : C.SNCBoundary} {N : C.NormalTubes B} (P : C.PoincareKahlerInput N) where
  openData : PoincareOpenData P
  curvature : letI := N.ambientCharts; letI := N.ambientReal
    Fin B.numComponents → SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) C.analyticSpace
  curvature_eq : letI := N.ambientCharts; letI := N.ambientReal
    ∀ j x, x ∉ B.component j → ∀ v w,
      poincareTwoFormValue (curvature j) x v w =
        poincareLeviTwoFormValue (poincareLogHeight P.c₀ (P.sectionNorm j).normSq) x v w
  curvature_local_frame : letI := N.ambientCharts; letI := N.ambientReal
    ∀ j (i : (P.sectionNorm j).line.Index) x, x ∈ (P.sectionNorm j).line.domain i → ∀ v w,
      poincareTwoFormValue (curvature j) x v w =
        -poincareLeviTwoFormValue (Real.log ∘ (P.sectionNorm j).weight i) x v w
  correction_split : letI := N.ambientCharts; letI := N.ambientReal
    ∀ j (x : M) (v w : E),
      let di := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x
      let a (v : E) : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (P.T j) x v
      (-poincareLeviTwoFormValue (fun y : M => Real.log (P.T j y)) x v w) =
        (a (Complex.I • v) * a w - a v * a (Complex.I • w)) / (4 * (P.T j x)^2) -
          poincareTwoFormValue (curvature j) (C.inclusion x) (di v) (di w) / P.T j x
  curvePair : ∀ j : Fin B.numComponents,
    letI := N.componentCharts j; letI := N.componentComplex j
    PoincareKahlerPair ℂ (B.smoothComponent j)
  curve_formula : letI := N.ambientCharts; letI := N.ambientReal
    ∀ j : Fin B.numComponents,
      letI := N.componentCharts j; letI := N.componentComplex j
      let k := B.smoothComponentInclusion j
      ∀ (x : B.smoothComponent j) (v w : ℂ),
        let d := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k x
        poincareTwoFormValue (curvePair j).form x v w =
          openData.multiple * poincareTwoFormValue P.background (k x) (d v) (d w) -
          ∑ l ∈ Finset.univ.erase j,
            poincareLeviTwoFormValue
              (fun y => Real.log (poincareLogHeight P.c₀ (P.sectionNorm l).normSq (k y))) x v w

section

open scoped ComplexConjugate

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {F X : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]

theorem poincareLogSmoothAt {height : X → ℝ} {point : X}
    (hsmooth : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ height point) (hnonzero : height point ≠ 0) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ height) point :=
  (Real.contDiffAt_log.mpr hnonzero).contMDiffAt.comp point hsmooth

theorem poincareLeviLogSplit {height : X → ℝ} {point : X}
    (hsmooth : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ height point) (hpos : 0 < height point)
    (left right : F) :
    let df (vec : F) : ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) height point vec;
    -poincareLeviTwoFormValue (Real.log ∘ height) point left right =
      (df (Complex.I • left) * df right - df left * df (Complex.I • right)) /
        (4 * (height point)^2) - poincareLeviTwoFormValue height point left right / height point := by
  dsimp only
  have hsecond : iteratedDeriv 2 Real.log (height point) = -((height point)^2)⁻¹ := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
    exact deriv_inv
  unfold poincareLeviTwoFormValue
  rw [manifoldLeviForm_scalar_comp_apply (Real.contDiffAt_log.mpr hpos.ne')
    (hsmooth.of_le (by simp)) left right, Real.deriv_log, hsecond]
  have hrotate (vec : F) :
      ((StrongDual.extendRCLike (F := F) (mvfderiv 𝓘(ℝ, F) height point) : StrongDual ℂ F) vec) =
        Complex.ofReal (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) height point vec) -
          Complex.I * Complex.ofReal (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) height point (Complex.I • vec)) :=
    StrongDual.extendRCLike_apply _ _
  rw [hrotate left, hrotate right]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_im, Complex.neg_re, zero_mul, mul_zero, mul_one, one_mul,
    add_zero, zero_add, sub_zero, zero_sub]
  norm_num [Complex.inv_re, Complex.inv_im]
  ring

theorem poincareLeviConstSub {height : X → ℝ} {point : X}
    (hsmooth : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 height point) (constant : ℝ) :
    manifoldLeviForm F (fun y => constant - height y) point =
      -manifoldLeviForm F height point := by
  have hconst : manifoldLeviForm F (fun _ : X => constant) point = 0 := by
    rw [manifoldLeviForm_def]
    exact leviForm_re_eq_zero (g := fun _ => (constant : ℂ)) contDiffAt_const
  have heq : (fun y => constant - height y) = (fun _ => constant) + (fun y => -height y) :=
    funext fun y => sub_eq_add_neg constant (height y)
  have hcs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 (fun _ => constant) point := contMDiffAt_const
  rw [heq, manifoldLeviForm_add hcs hsmooth.neg, hconst, zero_add]
  exact manifoldLeviForm_neg height point

theorem poincareLeviLogNormModel {point : ℂ} (hnonzero : point ≠ 0) :
    leviForm (fun z : ℂ => Real.log (Complex.normSq z)) point = 0 := by
  let logarithm (z : ℂ) := (2 : ℂ) * Complex.log (z / point) +
    (Real.log (Complex.normSq point) : ℂ)
  have harg : point / point ∈ Complex.slitPlane := by
    rw [div_self hnonzero]
    exact Complex.one_mem_slitPlane
  have hdivision : ContDiffAt ℂ 2 (fun z : ℂ => z / point) point := contDiffAt_id.div_const point
  have hlogComp : ContDiffAt ℂ 2 (fun z : ℂ => Complex.log (z / point)) point := by
    let divBy := fun z : ℂ => z / point
    change ContDiffAt ℂ 2 (Complex.log ∘ divBy) point
    have hs : ContDiffAt ℂ 2 Complex.log (divBy point) := Complex.contDiffAt_log harg
    exact hs.comp point (f := divBy) hdivision
  have hlog : ContDiffAt ℂ 2 logarithm point := by
    change ContDiffAt ℂ 2 (fun z : ℂ => 2 * Complex.log (z / point) +
      (Real.log (Complex.normSq point) : ℂ)) point
    exact ((contDiffAt_const (c := (2 : ℂ))).mul hlogComp).add
      (contDiffAt_const (c := (Real.log (Complex.normSq point) : ℂ)))
  have heq : (fun z : ℂ => Real.log (Complex.normSq z)) =ᶠ[nhds point]
      (fun z => (logarithm z).re) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show point ∈ ({0} : Set ℂ)ᶜ from hnonzero)]
      with z hz
    have hz' : z ≠ 0 := hz
    have hnorm := Real.log_div (Complex.normSq_pos.mpr hz').ne'
      (Complex.normSq_pos.mpr hnonzero).ne'
    rw [← Complex.normSq_div, Complex.normSq_eq_norm_sq, Real.log_pow] at hnorm
    simp only [logarithm, Complex.add_re, Complex.mul_re, Complex.re_ofNat, show (2 : ℂ).im = 0 by rfl,
      zero_mul, sub_zero, Complex.ofReal_re, Complex.log_re]
    linarith only [hnorm]
  exact (leviForm_congr_of_eventuallyEq heq).trans (leviForm_re_eq_zero hlog)

theorem poincareLogNormSmoothAt {equation : X → ℂ} {point : X} {order : ℕ∞ω}
    (hsmooth : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) order equation point)
    (hnonzero : equation point ≠ 0) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) order (fun y => Real.log (Complex.normSq (equation y))) point := by
  have hreal : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) order equation point := hsmooth.restrictScalars ℝ
  have hre : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) order (fun y => (equation y).re) point :=
    Complex.reCLM.contMDiff.contMDiffAt.comp point hreal
  have him : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) order (fun y => (equation y).im) point :=
    Complex.imCLM.contMDiff.contMDiffAt.comp point hreal
  have hn : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) order (fun y => Complex.normSq (equation y)) point := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  exact (Real.contDiffAt_log.mpr (Complex.normSq_pos.mpr hnonzero).ne').contMDiffAt.comp point hn

theorem poincareLeviLogNorm {equation : X → ℂ} {point : X}
    (hsmooth : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) 2 equation point) (hnonzero : equation point ≠ 0) :
    manifoldLeviForm F (fun y => Real.log (Complex.normSq (equation y))) point = 0 := by
  ext left right
  have hmodel : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2
      (fun z : ℂ => Real.log (Complex.normSq z)) (equation point) :=
    poincareLogNormSmoothAt contMDiffAt_id hnonzero
  change manifoldLeviForm F ((fun z : ℂ => Real.log (Complex.normSq z)) ∘ equation)
    point left right = 0
  rw [manifoldLeviForm_comp_apply hmodel hsmooth, manifoldLeviForm_eq_leviForm,
    poincareLeviLogNormModel hnonzero]
  rfl

theorem poincareLogFrameSmoothAt {divisor : Set X} (norm : PoincareSectionNorm (F := F) divisor)
    {frame : norm.line.Index} {point : X} (hframe : point ∈ norm.line.domain frame) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ norm.weight frame) point :=
  poincareLogSmoothAt
    ((norm.weight_smooth frame).contMDiffAt ((norm.line.isOpen_domain frame).mem_nhds hframe))
    (norm.weight_pos frame point hframe).ne'

theorem poincareLogFrameOverlap {divisor : Set X} (norm : PoincareSectionNorm (F := F) divisor)
    {first second : norm.line.Index} {point : X} (hfirst : point ∈ norm.line.domain first)
    (hsecond : point ∈ norm.line.domain second) :
    manifoldLeviForm F (Real.log ∘ norm.weight first) point =
      manifoldLeviForm F (Real.log ∘ norm.weight second) point := by
  have hopen := (norm.line.isOpen_domain first).inter (norm.line.isOpen_domain second)
  have hmem : point ∈ norm.line.domain first ∩ norm.line.domain second := ⟨hfirst, hsecond⟩
  have htrans := ((norm.line.holomorphic_transition first second).contMDiffOn hopen
    (n := 2)).contMDiffAt (hopen.mem_nhds hmem)
  have hnonzero := norm.line.transition_ne_zero first second point hmem
  have heq : (Real.log ∘ norm.weight second) =ᶠ[nhds point]
      (fun y => Real.log (Complex.normSq (norm.line.transition first second y))) +
        (Real.log ∘ norm.weight first) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact (congrArg Real.log (norm.weight_transition first second y hy)).trans
      (Real.log_mul (Complex.normSq_pos.mpr
        (norm.line.transition_ne_zero first second y hy)).ne' (norm.weight_pos first y hy.1).ne')
  rw [manifoldLeviForm_congr_of_eventuallyEq heq,
    manifoldLeviForm_add (poincareLogNormSmoothAt htrans hnonzero)
      ((poincareLogFrameSmoothAt norm hfirst).of_le (by simp)),
    poincareLeviLogNorm htrans hnonzero, zero_add]

theorem poincareHeightLocal {divisor : Set X} (norm : PoincareSectionNorm (F := F) divisor)
    {point : X} (hoff : point ∉ divisor) (constant : ℝ) {frame : norm.line.Index}
    (hframe : point ∈ norm.line.domain frame) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (poincareLogHeight constant norm.normSq) point ∧
      manifoldLeviForm F (poincareLogHeight constant norm.normSq) point =
        -manifoldLeviForm F (Real.log ∘ norm.weight frame) point := by
  have hopen := (norm.reduced frame).1
  have heqHolo := (norm.reduced frame).2.1
  have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (norm.equation frame) point :=
    (heqHolo.contMDiffOn hopen).contMDiffAt (hopen.mem_nhds hframe)
  have hzero := mt ((norm.reduced frame).2.2.1 point hframe).mp hoff
  have hnear : ∀ᶠ y in nhds point, norm.equation frame y ≠ 0 :=
    hs.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show norm.equation frame point ∈ ({0} : Set ℂ)ᶜ from hzero))
  let logNorm := fun y => Real.log (Complex.normSq (norm.equation frame y))
  let logWeight := Real.log ∘ norm.weight frame
  have heq : poincareLogHeight constant norm.normSq =ᶠ[nhds point]
      fun y => constant - (logNorm + logWeight) y := by
    filter_upwards [hopen.mem_nhds hframe, hnear] with y hy hnonzero
    simp only [poincareLogHeight, norm.normSq_eq frame y hy, Pi.add_apply, logNorm, logWeight,
      Function.comp_apply]
    rw [Real.log_mul (Complex.normSq_pos.mpr hnonzero).ne' (norm.weight_pos frame y hy).ne']
  have hlogNorm : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ logNorm point :=
    poincareLogNormSmoothAt hs hzero
  have hlogWeight := poincareLogFrameSmoothAt norm hframe
  have hsum := hlogNorm.add hlogWeight
  refine ⟨(contMDiffAt_const.sub hsum).congr_of_eventuallyEq heq, ?_⟩
  rw [manifoldLeviForm_congr_of_eventuallyEq heq, poincareLeviConstSub (hsum.of_le (by simp)),
    manifoldLeviForm_add (hlogNorm.of_le (by simp)) (hlogWeight.of_le (by simp)),
    poincareLeviLogNorm (hs.of_le (by simp)) hzero, zero_add]

theorem poincareRealDerivative {G Y : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] {map : X → Y} {point : X}
    (hmap : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, G) map point) (vector : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point vector =
      mfderiv 𝓘(ℂ, F) 𝓘(ℂ, G) map point vector :=
  (hmap.mfderiv_restrictScalarsSelf_apply ℝ vector).symm

noncomputable def poincareRotate (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    F →L[ℝ] F := Complex.I • ContinuousLinearMap.id ℝ F

theorem poincareRotate_twice (vec : F) : poincareRotate F (poincareRotate F vec) = -vec := by
  change Complex.I • (Complex.I • vec) = _
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]

theorem poincareDerivativeRotate {G Y : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] {map : X → Y} {point : X}
    (hmap : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, G) map point) (vector : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point (poincareRotate F vector) =
      poincareRotate G (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point vector) := by
  rw [poincareRealDerivative hmap, poincareRealDerivative hmap]
  exact map_smul (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, G) map point) Complex.I vector

noncomputable def poincareRoughDC (potential : X → ℝ) : RoughForm 𝓘(ℝ, F) X ℝ 1 :=
  fun point => ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, F) point) ℝ (0 : Fin 1)
    ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) potential point).comp (poincareRotate F))

noncomputable def poincareDCModelMap (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    (F →L[ℝ] ℝ) →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ F F ℝ).flip (poincareRotate F))

theorem poincareDCModelMap_apply (deriv : F →L[ℝ] ℝ) (vec : Fin 1 → F) :
    poincareDCModelMap F deriv vec = deriv (Complex.I • vec 0) := rfl

theorem poincareDCChartGerm {potential : X → ℝ} {domain : Set X} {point : X}
    (hopen : IsOpen domain) (hpoint : point ∈ domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential domain) :
    (poincareRoughDC potential).inChartAt point =ᶠ[nhds (chartAt F point point)]
      poincareDCModelMap F ∘ fderiv ℝ (potential ∘ (chartAt F point).symm) := by
  let chart := chartAt F point
  have htarget : chart point ∈ chart.target := mem_chart_target F point
  have hinv : chart.symm (chart point) = point := chart.left_inv (mem_chart_source F point)
  have hcont := chart.continuousAt_symm htarget
  have hnear : ∀ᶠ z in nhds (chart point), chart.symm z ∈ domain :=
    hcont.preimage_mem_nhds (by rw [hinv]; exact hopen.mem_nhds hpoint)
  filter_upwards [chart.open_target.mem_nhds htarget, hnear] with z hz hzd
  have hchart : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) chart.symm z :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, F)) (n := ∞) (x := point)).contMDiffAt
      (chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) chart.symm z := hchart.restrictScalars ℝ
  have hf := (hsmooth.contMDiffAt (hopen.mem_nhds hzd)).mdifferentiableAt (by simp)
  ext vec
  rw [RoughForm.inChartAt_apply, Function.comp_apply, poincareDCModelMap_apply]
  simp only [extChartAt_model_symm_eq_chartAt_symm, modelWithCornersSelf_coe, Set.range_id,
    mfderivWithin_univ, poincareRoughDC, ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply]
  change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) potential (chart.symm z)
    (poincareRotate F (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) chart.symm z (vec 0))) = _
  have hchain := mfderiv_comp z hf hr
  have hflat : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (potential ∘ chart.symm) z =
      fderiv ℝ (potential ∘ chart.symm) z := mfderiv_eq_fderiv
  rw [hflat] at hchain
  change _ = fderiv ℝ (potential ∘ chart.symm) z (poincareRotate F (vec 0))
  rw [hchain]
  change _ = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) potential (chart.symm z)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) chart.symm z (poincareRotate F (vec 0)))
  rw [poincareDerivativeRotate hchart]

theorem poincareDCModelSmooth {potential : F → ℝ} {point : F} {order : ℕ∞ω}
    (hsmooth : ContDiffAt ℝ (order + 1) potential point) :
    ContDiffAt ℝ order (poincareDCModelMap F ∘ fderiv ℝ potential) point :=
  (poincareDCModelMap F).contDiff.contDiffAt.comp point (hsmooth.fderiv_right le_rfl)

theorem poincareDCSmoothOn {potential : X → ℝ} {domain : Set X} (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential domain) :
    ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' (F [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun z : X => TangentSpace 𝓘(ℝ, F) z [⋀^Fin 1]→L[ℝ] ℝ)
        y (poincareRoughDC potential y)) domain := by
  intro point hpoint
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_form_of_contDiffWithinAt_inChartAt_self
  have h := (hsmooth.contMDiffAt (hopen.mem_nhds hpoint)).contDiffAt_comp_chartAt_symm
  rw [extChartAt_model_apply_eq_chartAt_apply]
  exact ((poincareDCModelSmooth (order := ∞) (by simpa using h)).congr_of_eventuallyEq
    (poincareDCChartGerm hopen hpoint hsmooth)).contDiffWithinAt

noncomputable def poincareRoughLevi (potential : X → ℝ) : RoughForm 𝓘(ℝ, F) X ℝ 2 :=
  (-(1 / 4) : ℝ) • mextDeriv (poincareRoughDC potential)

theorem poincareRoughLevi_eval {potential : X → ℝ} {domain : Set X} {point : X}
    (hopen : IsOpen domain) (hpoint : point ∈ domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential domain) (left right : F) :
    poincareRoughLevi potential point ![left, right] =
      poincareLeviTwoFormValue potential point left right := by
  let chart := chartAt F point
  let func := potential ∘ chart.symm
  have hfun : ContDiffAt ℝ 2 func (chart point) :=
    ((hsmooth.contMDiffAt (hopen.mem_nhds hpoint)).of_le (by simp)).contDiffAt_comp_chartAt_symm
  have hdiff : DifferentiableAt ℝ (fderiv ℝ func) (chart point) :=
    (hfun.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv := ((poincareDCModelMap F).hasFDerivAt.comp (chart point) hdiff.hasFDerivAt).fderiv
  change -(1 / 4) * (mextDeriv (poincareRoughDC potential) point) ![left, right] = _
  rw [mextDeriv_def, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ,
    extChartAt_model_apply_eq_chartAt_apply, (poincareDCChartGerm hopen hpoint hsmooth).extDeriv_eq]
  change -(1 / 4) * extDeriv (poincareDCModelMap F ∘ fderiv ℝ func) (chart point) ![left, right] = _
  rw [extDeriv_apply_pair, hderiv]
  unfold poincareLeviTwoFormValue
  rw [manifoldLeviForm_def, im_leviForm_apply]
  simp only [ContinuousLinearMap.comp_apply, poincareDCModelMap_apply]
  change -(1 / 4) * (fderiv ℝ (fderiv ℝ func) (chart point) left (Complex.I • right) -
    fderiv ℝ (fderiv ℝ func) (chart point) right (Complex.I • left)) =
      (fderiv ℝ (fderiv ℝ func) (chart point) (Complex.I • left) right -
        fderiv ℝ (fderiv ℝ func) (chart point) left (Complex.I • right)) / 4
  rw [(hfun.isSymmSndFDerivAt (by simp)).eq right (Complex.I • left)]
  ring

noncomputable def poincareSmoothLevi {potential : X → ℝ}
    (hsmooth : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential) : SmoothTwoForm 𝓘(ℝ, F) X :=
  (-(1 / 4) : ℝ) • mextDerivₗ 𝓘(ℝ, F) 1
    ⟨poincareRoughDC potential, (isSmoothForm_def _ _).mpr
      (contMDiffOn_univ.mp (poincareDCSmoothOn isOpen_univ hsmooth.contMDiffOn))⟩

theorem poincareSmoothLevi_closed {potential : X → ℝ}
    (hsmooth : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential) :
    (poincareSmoothLevi hsmooth).IsClosed :=
  (SmoothForm.isClosed_mextDerivₗ _).smul _

theorem poincareSmoothLevi_eval {potential : X → ℝ}
    (hsmooth : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential) (point : X) (left right : F) :
    poincareTwoFormValue (poincareSmoothLevi hsmooth) point left right =
      poincareLeviTwoFormValue potential point left right :=
  poincareRoughLevi_eval isOpen_univ (Set.mem_univ point) hsmooth.contMDiffOn left right

theorem poincareLeviInvariant (potential : X → ℝ) (point : X) (left right : F) :
    poincareLeviTwoFormValue potential point (Complex.I • left) (Complex.I • right) =
      poincareLeviTwoFormValue potential point left right := by
  unfold poincareLeviTwoFormValue
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, Complex.conj_I, smul_eq_mul]
  congr 1
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem poincareRoughLevi_smoothAt {potential : X → ℝ} {domain : Set X} {point : X}
    (hopen : IsOpen domain) (hpoint : point ∈ domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ potential domain) :
    ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z : X => TangentSpace 𝓘(ℝ, F) z [⋀^Fin 2]→L[ℝ] ℝ)
        y (poincareRoughLevi potential y)) point := by
  let differential := poincareRoughDC (F := F) potential
  have hwithin := (contMDiffOn_mextDerivWithin (I := 𝓘(ℝ, F)) (F := ℝ) differential (n := ∞)
    (by simpa using poincareDCSmoothOn hopen hsmooth)
    (hopen.uniqueMDiffOn (I := 𝓘(ℝ, F))) (by simpa only [hopen.interior_eq] using subset_closure)).contMDiffAt
    (hopen.mem_nhds hpoint)
  have hd : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z : X => TangentSpace 𝓘(ℝ, F) z [⋀^Fin 2]→L[ℝ] ℝ)
        y (mextDeriv differential y)) point := by
    apply hwithin.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hpoint] with y hy
    rw [mextDerivWithin_of_isOpen hopen hy]
  apply contMDiffAt_form_of_contDiffWithinAt_inChartAt_self
  unfold poincareRoughLevi
  rw [RoughForm.inChartAt_smul]
  have hs := (mextDeriv differential).contDiffWithinAt_inChartAt (s := Set.univ) hd.contMDiffWithinAt
  simp only [Set.preimage_univ, Set.univ_inter] at hs
  exact hs.const_smul (-(1 / 4) : ℝ)

theorem poincareLogWeightSmoothOn {divisor : Set X} (norm : PoincareSectionNorm (F := F) divisor)
    (frame : norm.line.Index) :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ norm.weight frame) (norm.line.domain frame) :=
  fun _ hmem => (poincareLogFrameSmoothAt norm hmem).contMDiffWithinAt

noncomputable def poincareFrameAt {divisor : Set X} (norm : PoincareSectionNorm (F := F) divisor)
    (point : X) : norm.line.Index := (norm.line.covers point).choose

theorem poincareFrameAt_mem {divisor : Set X} (norm : PoincareSectionNorm (F := F) divisor)
    (point : X) : point ∈ norm.line.domain (poincareFrameAt norm point) :=
  (norm.line.covers point).choose_spec

noncomputable def poincareRoughCurvature {divisor : Set X}
    (norm : PoincareSectionNorm (F := F) divisor) : RoughForm 𝓘(ℝ, F) X ℝ 2 :=
  fun point => -poincareRoughLevi (Real.log ∘ norm.weight (poincareFrameAt norm point)) point

theorem poincareRoughCurvature_frame {divisor : Set X}
    (norm : PoincareSectionNorm (F := F) divisor) {frame : norm.line.Index} {point : X}
    (hframe : point ∈ norm.line.domain frame) :
    poincareRoughCurvature norm point = -poincareRoughLevi (Real.log ∘ norm.weight frame) point := by
  ext vec
  rw [← FinVec.etaExpand_eq vec]
  change -((poincareRoughLevi (Real.log ∘ norm.weight (poincareFrameAt norm point)) point)
    ![vec 0, vec 1]) = -((poincareRoughLevi (Real.log ∘ norm.weight frame) point) ![vec 0, vec 1])
  rw [poincareRoughLevi_eval (norm.line.isOpen_domain _) (poincareFrameAt_mem norm point)
    (poincareLogWeightSmoothOn norm _),
    poincareRoughLevi_eval (norm.line.isOpen_domain _) hframe (poincareLogWeightSmoothOn norm _)]
  unfold poincareLeviTwoFormValue
  rw [poincareLogFrameOverlap norm (poincareFrameAt_mem norm point) hframe]

noncomputable def poincareSmoothCurvature {divisor : Set X}
    (norm : PoincareSectionNorm (F := F) divisor) : SmoothTwoForm 𝓘(ℝ, F) X := by
  refine ⟨poincareRoughCurvature norm, (isSmoothForm_def _ _).mpr ?_⟩
  intro point
  obtain ⟨frame, hframe⟩ := norm.line.covers point
  have hopen := norm.line.isOpen_domain frame
  have hlocal := poincareRoughLevi_smoothAt hopen hframe (poincareLogWeightSmoothOn norm frame)
  have hneg : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z : X => TangentSpace 𝓘(ℝ, F) z [⋀^Fin 2]→L[ℝ] ℝ) y
        ((-poincareRoughLevi (Real.log ∘ norm.weight frame)) y)) point := by
    apply contMDiffAt_form_of_contDiffWithinAt_inChartAt_self
    rw [RoughForm.inChartAt_neg]
    apply ContDiffWithinAt.neg
    simpa only [Set.preimage_univ, Set.univ_inter] using
      (poincareRoughLevi (Real.log ∘ norm.weight frame)).contDiffWithinAt_inChartAt
        (s := Set.univ) hlocal.contMDiffWithinAt
  apply hneg.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hframe] with y hy
  rw [poincareRoughCurvature_frame norm hy]
  rfl

theorem poincareSmoothCurvature_frame {divisor : Set X}
    (norm : PoincareSectionNorm (F := F) divisor) {frame : norm.line.Index} {point : X}
    (hframe : point ∈ norm.line.domain frame) (left right : F) :
    poincareTwoFormValue (poincareSmoothCurvature norm) point left right =
      -poincareLeviTwoFormValue (Real.log ∘ norm.weight frame) point left right := by
  change poincareRoughCurvature norm point ![left, right] = _
  rw [poincareRoughCurvature_frame norm hframe, ContinuousAlternatingMap.neg_apply,
    poincareRoughLevi_eval (norm.line.isOpen_domain frame) hframe (poincareLogWeightSmoothOn norm frame)]

theorem poincareSmoothCurvature_height {divisor : Set X}
    (norm : PoincareSectionNorm (F := F) divisor) {point : X} (hoff : point ∉ divisor)
    (constant : ℝ) (left right : F) :
    poincareTwoFormValue (poincareSmoothCurvature norm) point left right =
      poincareLeviTwoFormValue (poincareLogHeight constant norm.normSq) point left right := by
  obtain ⟨frame, hframe⟩ := norm.line.covers point
  rw [poincareSmoothCurvature_frame norm hframe]
  unfold poincareLeviTwoFormValue
  rw [(poincareHeightLocal norm hoff constant hframe).2]
  rfl

noncomputable def poincareBilinear (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ :=
  let rotateRight := (ContinuousLinearMap.compL ℝ F F ℝ).flip (poincareRotate F)
  let curryLast := (continuousMultilinearCurryFin1 ℝ F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let curryFirst := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => F) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ F _ _ (rotateRight.comp curryLast)).comp
    (curryFirst.comp (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ))

theorem poincareBilinear_apply (form : F [⋀^Fin 2]→L[ℝ] ℝ) (left right : F) :
    poincareBilinear F form left right = form ![left, Complex.I • right] := by
  change form (Fin.cons left (Fin.snoc (0 : Fin 0 → F) (Complex.I • right))) = _
  congr 1
  funext slot
  fin_cases slot <;> rfl

theorem poincareBilinearChart (form : SmoothTwoForm 𝓘(ℝ, F) X) {base point : X}
    (hpoint : point ∈ (chartAt F base).source) (left right : F) :
    let inverse := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) base).symmL ℝ point;
    poincareBilinear F (RoughForm.inChartAt form.val base (extChartAt 𝓘(ℝ, F) base point)) left right =
      poincareTwoFormValue form point (inverse left) (poincareRotate F (inverse right)) := by
  have hreal : point ∈ (extChartAt 𝓘(ℝ, F) base).source := by rwa [extChartAt_source]
  have hcomplex := (chartAt F base).map_source hpoint
  have hchart : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) (chartAt F base).symm (chartAt F base point) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, F)) (n := ∞) (x := base)).contMDiffAt
      ((chartAt F base).open_target.mem_nhds hcomplex)).mdifferentiableAt (by simp)
  rw [poincareBilinear_apply, RoughForm.inChartAt_apply, (extChartAt 𝓘(ℝ, F) base).left_inv hreal]
  simp only [poincareTwoFormValue, TangentBundle.symmL_trivializationAt hpoint,
    extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply,
    modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  congr 1
  funext slot
  fin_cases slot
  · rfl
  · exact poincareDerivativeRotate hchart right

theorem poincareMetricSmooth (form : SmoothTwoForm 𝓘(ℝ, F) X) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun point => Bundle.TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : X => TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
        point (poincareBilinear F (form.val point))) := by
  intro base
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hlocal := form.isSmoothForm.contDiffWithinAt_inChartAt_self base
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at hlocal
  have hchart : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (extChartAt 𝓘(ℝ, F) base) base :=
    contMDiffAt_extChartAt
  letI : NormedAddCommGroup (F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  letI : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  have hbilinear := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := F [⋀^Fin 2]→L[ℝ] ℝ) (F := F →L[ℝ] F →L[ℝ] ℝ) (poincareBilinear F)
  have hflat : ContDiffAt ℝ ∞
      (fun z => poincareBilinear F (RoughForm.inChartAt form.val base z)) (extChartAt 𝓘(ℝ, F) base base) :=
    hbilinear.contDiffAt.comp _ hlocal
  have h := hflat.contMDiffAt.comp base hchart
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt F base).open_source.mem_nhds (mem_chart_source F base)] with point hp
  have hT : point ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) base).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  ext left right
  rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Bundle.Trivial X ℝ) hT hT (by simp)]
  let trivial := trivializationAt F (TangentSpace 𝓘(ℝ, F)) base
  let inverse := trivial.symmL ℝ point
  have hid (value : ℝ) :
      (trivializationAt ℝ (Bundle.Trivial X ℝ) base).linearMapAt ℝ point value = value := by
    change (Bundle.Trivial.trivialization X ℝ).linearMapAt ℝ point value = value
    rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
  calc
    _ = poincareBilinear F (form.val point) (trivial.symm point left) (trivial.symm point right) := hid _
    _ = poincareBilinear F (form.val point) (inverse left) (inverse right) :=
      congrArg₂ (poincareBilinear F (form.val point) · ·)
        (trivial.symmL_apply hT left).symm (trivial.symmL_apply hT right).symm
    _ = poincareTwoFormValue form point (inverse left) (poincareRotate F (inverse right)) :=
      poincareBilinear_apply (F := F) (form.val point) (inverse left) (inverse right)
    _ = _ := (poincareBilinearChart form hp left right).symm

noncomputable def poincarePairOfKahler (form : SmoothTwoForm 𝓘(ℝ, F) X)
    (hk : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F X)) :
    PoincareKahlerPair F X := by
  have hpositive (point : X) (vec : F) (hne : vec ≠ 0) :
      0 < poincareBilinear F (form.val point) vec vec := by
    rw [poincareBilinear_apply]
    exact hk.compatible.tames point vec hne
  refine ⟨form, hk,
    { inner := fun point => poincareBilinear F (form.val point)
      symm := ?_
      pos := hpositive
      isVonNBounded := fun point => ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := F)
        (poincareBilinear F (form.val point)) (hpositive point)
      contMDiff := poincareMetricSmooth form }, ?_⟩
  · intro point left right
    let rot := poincareRotate F
    have hneg : rot (rot right) = -right := poincareRotate_twice (F := F) right
    have hinv := hk.compatible.invariant point left (rot right)
    change form.eval₂ point (rot left) (rot (rot right)) = form.eval₂ point left (rot right) at hinv
    rw [hneg, SmoothBundleForm.eval₂_neg_right,
      SmoothBundleForm.eval₂_swap form point (rot left) right, neg_neg] at hinv
    exact (poincareBilinear_apply (F := F) (form.val point) left right).trans
      (hinv.symm.trans (poincareBilinear_apply (F := F) (form.val point) right left).symm)
  · exact fun point left right => poincareBilinear_apply (F := F) (form.val point) left right

theorem poincareUniformCurvatureBound [CompactSpace X] (background curvature : SmoothTwoForm 𝓘(ℝ, F) X)
    (htame : background.Tames (SmoothAlmostComplexStructure.ofComplexManifold F X)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ (point : X) (vec : F),
      poincareTwoFormValue curvature point vec (Complex.I • vec) ≤
        bound * poincareTwoFormValue background point vec (Complex.I • vec) := by
  classical
  have hnonneg (point : X) (vec : F) :
      0 ≤ poincareTwoFormValue background point vec (Complex.I • vec) := by
    rcases eq_or_ne vec 0 with rfl | hne
    · exact le_of_eq (SmoothBundleForm.eval₂_zero_left background point _).symm
    · simpa only [poincareTwoFormValue, SmoothBundleForm.eval₂,
        SmoothAlmostComplexStructure.ofComplexManifold_apply] using (htame point vec hne).le
  let good (bound : ℝ) (point : X) := ∀ vec : F,
    poincareTwoFormValue curvature point vec (Complex.I • vec) ≤
      bound * poincareTwoFormValue background point vec (Complex.I • vec)
  have hlocal (base : X) : ∃ bound > 0, ∀ᶠ point in nhds base, good bound point := by
    let chart := extChartAt 𝓘(ℝ, F) base
    let coord (form : SmoothTwoForm 𝓘(ℝ, F) X) (point : X) :=
      poincareBilinear F (RoughForm.inChartAt form.val base (chart point))
    have hcoord (form : SmoothTwoForm 𝓘(ℝ, F) X) : ContinuousAt (coord form) base :=
      (poincareBilinear F).continuous.continuousAt.comp (
        ((form.isSmoothForm.continuousOn_inChartAt base).continuousAt
          ((isOpen_extChartAt_target base).mem_nhds (mem_extChartAt_target base))).comp
        (continuousAt_extChartAt base))
    have hdiag (form : SmoothTwoForm 𝓘(ℝ, F) X) (vec : F) :
        coord form base vec vec = poincareTwoFormValue form base vec (Complex.I • vec) := by
      dsimp only [coord, chart]
      rw [poincareBilinearChart form (mem_chart_source F base), symmL_trivializationAt_self (I := 𝓘(ℝ, F))] <;> rfl
    obtain ⟨lower, hlower, hle⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
      (b := fun _ => coord background base) continuousOn_const (by
        intro _ _ vec hne
        rw [hdiag]
        exact htame base vec hne)
    let bound := (‖coord curvature base‖ + 1) / lower
    have hb : 0 < bound := by dsimp [bound]; positivity
    let difference (point : X) := bound • coord background point - coord curvature point
    haveI : ContinuousSub (F →L[ℝ] F →L[ℝ] ℝ) :=
      @IsTopologicalAddGroup.to_continuousSub _ _ _ ContinuousLinearMap.isTopologicalAddGroup
    have hd : ContinuousAt difference base := ((hcoord background).const_smul bound).sub (hcoord curvature)
    have hpositive : ∀ vec : F, vec ≠ 0 → 0 < difference base vec vec := by
      intro vec hne
      have hl := mul_le_mul_of_nonneg_left (hle () (by simp) vec) hb.le
      have hu := ((coord curvature base vec).le_opNorm vec).trans
        (mul_le_mul_of_nonneg_right ((coord curvature base).le_opNorm vec) (norm_nonneg _))
      have hu' := (le_abs_self _).trans hu
      have hbl : bound * lower = ‖coord curvature base‖ + 1 := by
        dsimp [bound]
        field_simp
      have hn : 0 < ‖vec‖ ^ 2 := by positivity
      rw [← mul_assoc, hbl] at hl
      simp only [difference, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      nlinarith only [hl, hu', hn]
    have hnear := hd.preimage_mem_nhds
      (isOpen_setOf_forall_bilinear_apply_self_pos.mem_nhds hpositive)
    refine ⟨bound, hb, ?_⟩
    filter_upwards [hnear, (chartAt F base).open_source.mem_nhds (mem_chart_source F base)]
      with point hpos hp
    intro vec
    rcases eq_or_ne vec 0 with rfl | hne
    · simp only [poincareTwoFormValue, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_zero_left,
        mul_zero, le_refl]
    let trivial := trivializationAt F (TangentSpace 𝓘(ℝ, F)) base
    have ht : point ∈ trivial.baseSet := by
      simpa only [trivial, TangentBundle.trivializationAt_baseSet] using hp
    obtain ⟨localVec, hvec⟩ := (trivial.continuousLinearEquivAt ℝ point ht).symm.surjective vec
    have hl : localVec ≠ 0 := by
      intro heq
      apply hne
      rw [← hvec, heq, map_zero]
    have hbound := (hpos localVec hl).le
    change 0 ≤ difference point localVec localVec at hbound
    simp only [difference, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      coord, chart, poincareBilinearChart _ hp] at hbound
    rw [trivial.symm_continuousLinearEquivAt_eq (R := ℝ) ht] at hvec
    rw [hvec] at hbound
    exact sub_nonneg.mp hbound
  choose bound hb hnear using hlocal
  obtain ⟨cover, hcover⟩ := CompactSpace.elim_nhds_subcover (fun base => {point | good (bound base) point}) hnear
  refine ⟨∑ base ∈ cover, bound base, Finset.sum_nonneg (fun base _ => (hb base).le), ?_⟩
  intro point vec
  have hmem : point ∈ ⋃ base ∈ cover, {point | good (bound base) point} := by rw [hcover]; trivial
  obtain ⟨base, hbase, hgood⟩ := Set.mem_iUnion₂.mp hmem
  exact (hgood vec).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun base _ => (hb base).le) hbase) (hnonneg point vec))

section

variable {G Y : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold 𝓘(ℂ, G) ∞ Y]

theorem poincareHeightSmooth {divisor : Set Y} (norm : PoincareSectionNorm (F := G) divisor)
    (constant : ℝ) {map : X → Y} (hmap : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ map)
    (hoff : ∀ point, map point ∉ divisor) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (poincareLogHeight constant norm.normSq ∘ map) := by
  intro point
  obtain ⟨frame, hframe⟩ := norm.line.covers (map point)
  exact (poincareHeightLocal norm (hoff point) constant hframe).1.comp point (hmap point)

theorem poincareCorrectionSplit {divisor : Set Y} (norm : PoincareSectionNorm (F := G) divisor)
    (constant : ℝ) {map : X → Y} (hmap : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ map)
    (hoff : ∀ point, map point ∉ divisor)
    (hheight : ∀ point, 1 ≤ poincareLogHeight constant norm.normSq (map point))
    (point : X) (left right : F) :
    let height := poincareLogHeight constant norm.normSq ∘ map;
    let dm (vec : F) : G := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point vec;
    let df (vec : F) : ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) height point vec;
    -poincareLeviTwoFormValue (Real.log ∘ height) point left right =
      (df (Complex.I • left) * df right - df left * df (Complex.I • right)) / (4 * (height point)^2) -
        poincareTwoFormValue (poincareSmoothCurvature norm) (map point) (dm left) (dm right) / height point := by
  dsimp only
  have hp : 0 < poincareLogHeight constant norm.normSq (map point) := zero_lt_one.trans_le (hheight point)
  rw [poincareLeviLogSplit (poincareHeightSmooth norm constant (hmap.restrictScalars ℝ) hoff point) hp]
  congr 2
  obtain ⟨frame, hframe⟩ := norm.line.covers (map point)
  rw [poincareSmoothCurvature_height norm (hoff point)]
  unfold poincareLeviTwoFormValue
  rw [manifoldLeviForm_comp_apply ((poincareHeightLocal norm (hoff point) constant hframe).1.of_le (by simp))
    ((hmap point).of_le (by simp)), poincareRealDerivative ((hmap point).mdifferentiableAt (by simp)),
    poincareRealDerivative ((hmap point).mdifferentiableAt (by simp))]

noncomputable def poincareEvalAdd (point : X) (left right : F) : SmoothTwoForm 𝓘(ℝ, F) X →+ ℝ where
  toFun form := poincareTwoFormValue form point left right
  map_zero' := rfl
  map_add' _ _ := rfl

theorem poincareSumClosed {ι : Type} (included : Finset ι) (forms : ι → SmoothTwoForm 𝓘(ℝ, F) X)
    (hclosed : ∀ j ∈ included, (forms j).IsClosed) : (∑ j ∈ included, forms j).IsClosed := by
  classical
  induction included using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using SmoothForm.isClosed_zero
  | insert index rest hnotmem ih =>
    rw [Finset.sum_insert hnotmem]
    exact (hclosed index (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hclosed j (Finset.mem_insert_of_mem hj))

noncomputable def poincareCorrectedPair {ι : Type} [Fintype ι] (included : Finset ι)
    (background : SmoothTwoForm 𝓘(ℝ, G) Y)
    (hk : background.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold G Y))
    (divisor : ι → Set Y) (norm : ∀ j, PoincareSectionNorm (F := G) (divisor j)) (constant : ℝ)
    (bound : ι → ℝ) (hbound : ∀ j, 0 ≤ bound j)
    (hcurv : ∀ (j : ι) (point : Y) (vec : G),
      poincareTwoFormValue (poincareSmoothCurvature (norm j)) point vec (Complex.I • vec) ≤
        bound j * poincareTwoFormValue background point vec (Complex.I • vec))
    (map : X → Y) (hmap : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ map)
    (hinj : ∀ point, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point))
    (hoff : ∀ j ∈ included, ∀ point, map point ∉ divisor j)
    (hheight : ∀ j ∈ included, ∀ point, 1 ≤ poincareLogHeight constant (norm j).normSq (map point)) :
    {pair : PoincareKahlerPair F X // ∀ (point : X) (left right : F),
      let dm (vec : F) : G := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point vec;
      poincareTwoFormValue pair.form point left right =
        (1 + ∑ j, bound j) * poincareTwoFormValue background (map point) (dm left) (dm right) -
          ∑ j ∈ included, poincareLeviTwoFormValue
            (Real.log ∘ poincareLogHeight constant (norm j).normSq ∘ map) point left right} := by
  classical
  let scale : ℝ := 1 + ∑ j, bound j
  let height (j : ι) := poincareLogHeight constant (norm j).normSq ∘ map
  have hreal : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ map := hmap.restrictScalars ℝ
  have hlog (j : included) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ height j) :=
    fun point => poincareLogSmoothAt (poincareHeightSmooth (norm j) constant hreal (hoff j j.property) point)
      (zero_lt_one.trans_le (hheight j j.property point)).ne'
  let localForm (j : included) : SmoothTwoForm 𝓘(ℝ, F) X := poincareSmoothLevi (hlog j)
  let form : SmoothTwoForm 𝓘(ℝ, F) X :=
    scale • SmoothForm.mpullback map hreal background - ∑ j ∈ included.attach, localForm j
  have heval (point : X) (left right : F) :
      poincareTwoFormValue form point left right =
        scale * poincareTwoFormValue background (map point)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point left) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point right) -
          ∑ j ∈ included, poincareLeviTwoFormValue (Real.log ∘ height j) point left right := by
    change poincareEvalAdd point left right
      (scale • SmoothForm.mpullback map hreal background - ∑ j ∈ included.attach, localForm j) = _
    rw [map_sub, map_sum]
    congr 1
    · change poincareTwoFormValue (scale • SmoothForm.mpullback map hreal background) point left right = _
      simp only [poincareTwoFormValue, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact congrArg (scale * ·) (SmoothForm.eval₂_mpullback map hreal background point left right)
    · rw [← Finset.sum_attach included (fun j => poincareLeviTwoFormValue (Real.log ∘ height j) point left right)]
      exact Finset.sum_congr rfl fun j _ => poincareSmoothLevi_eval (hlog j) point left right
  refine ⟨poincarePairOfKahler form ((SmoothTwoForm.isKahler_ofComplexManifold_iff).mpr ⟨?_, ⟨?_, ?_⟩⟩), heval⟩
  · exact ((hk.isClosed.mpullback map hreal).smul scale).sub
      (poincareSumClosed included.attach localForm fun j _ => poincareSmoothLevi_closed (hlog j))
  · refine fun point (left right : F) => ?_
    change poincareTwoFormValue form point (poincareRotate F left) (poincareRotate F right) =
      poincareTwoFormValue form point left right
    rw [heval, heval, poincareDerivativeRotate ((hmap point).mdifferentiableAt (by simp)),
      poincareDerivativeRotate ((hmap point).mdifferentiableAt (by simp))]
    congr 2
    · exact hk.compatible.invariant _ _ _
    · funext j
      exact poincareLeviInvariant (Real.log ∘ height j) point left right
  · refine fun point (vec : F) hne => ?_
    change 0 < poincareTwoFormValue form point vec (poincareRotate F vec)
    let dm (vec : F) : G := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) map point vec
    let rot := poincareRotate F
    have hderiv : dm (rot vec) = poincareRotate G (dm vec) :=
      poincareDerivativeRotate ((hmap point).mdifferentiableAt (by simp)) vec
    have hnonzero : dm vec ≠ 0 := by
      intro hz
      apply hne
      apply hinj point
      exact hz.trans (map_zero _).symm
    let baseValue := poincareTwoFormValue background (map point) (dm vec) (poincareRotate G (dm vec))
    have hpos : 0 < baseValue := hk.compatible.tames (map point) (dm vec) hnonzero
    rw [heval]
    change 0 < scale * poincareTwoFormValue background (map point) (dm vec) (dm (rot vec)) - _
    rw [hderiv]
    have hterm (j : ι) (hj : j ∈ included) :
        poincareLeviTwoFormValue (Real.log ∘ height j) point vec (rot vec) ≤ bound j * baseValue := by
      have hh : 0 < height j point := zero_lt_one.trans_le (hheight j hj point)
      have hcurv' := hcurv j (map point) (dm vec)
      have hdiv : poincareTwoFormValue (poincareSmoothCurvature (norm j)) (map point)
          (dm vec) (poincareRotate G (dm vec)) / height j point ≤ bound j * baseValue := by
        apply (div_le_iff₀ hh).mpr
        exact hcurv'.trans (le_mul_of_one_le_right (mul_nonneg (hbound j) hpos.le) (hheight j hj point))
      let df (vec : F) : ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (height j) point vec
      have hsplit := poincareCorrectionSplit (norm j) constant hmap (hoff j hj) (hheight j hj)
        point (vec : F) (rot vec)
      change -poincareLeviTwoFormValue (Real.log ∘ height j) point vec (rot vec) =
        (df (rot vec) * df (rot vec) - df vec * df (rot (rot vec))) /
          (4 * (height j point)^2) - poincareTwoFormValue (poincareSmoothCurvature (norm j))
            (map point) (dm vec) (dm (rot vec)) / height j point at hsplit
      have hneg : df (rot (rot vec)) = -df vec := by
        rw [poincareRotate_twice]
        exact map_neg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (height j) point) vec
      rw [hderiv, hneg] at hsplit
      have hsemipos : 0 ≤ (df (rot vec) * df (rot vec) -
          df vec * -df vec) / (4 * (height j point)^2) := by
        rw [mul_neg, sub_neg_eq_add]
        exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)
      linarith only [hsplit, hdiv, hsemipos]
    have hsum := Finset.sum_le_sum (fun j hj => hterm j hj)
    rw [← Finset.sum_mul] at hsum
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ included) (fun j _ _ => hbound j)
    have hle := hsum.trans (mul_le_mul_of_nonneg_right hsub hpos.le)
    change 0 < scale * baseValue - _
    apply sub_pos.mpr
    change _ < (1 + ∑ j, bound j) * baseValue
    rw [add_mul, one_mul]
    exact hle.trans_lt (lt_add_of_pos_left _ hpos)

end

end

section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem poincareInclusionHolomorphic (N : C.NormalTubes B) :
    letI := N.ambientCharts
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) C.inclusion := by
  letI := N.ambientCharts
  exact (N.analytic_compatibility C.inclusion).mpr C.interior_holomorphic

theorem poincareInclusionOff (point : M) (j : Fin B.numComponents) : C.inclusion point ∉ B.component j := by
  intro hmem
  have hb : C.inclusion point ∈ C.boundary := B.boundary_eq.symm ▸ Set.mem_iUnion.mpr ⟨j, hmem⟩
  exact hb ⟨point, rfl⟩

theorem poincareInclusionDerivative (N : C.NormalTubes B) (point : M) :
    letI := N.ambientCharts
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion point) := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  let range : Opens C.analyticSpace := ⟨Set.range C.inclusion, C.interior_open⟩
  let homeomorph : M ≃ₜ range :=
    (show Topology.IsEmbedding C.inclusion from C.interior_embedding).toHomeomorph
  have hmap : (Subtype.val : range → C.analyticSpace) ∘ homeomorph = C.inclusion := rfl
  have hforward : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) homeomorph point :=
    (Manifold.mdifferentiableAt_subtype_val_comp_iff (U := range)).mp
      (hmap ▸ poincareInclusionHolomorphic N point)
  have hval : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) (Subtype.val : range → C.analyticSpace) :=
    contMDiff_subtype_val.mdifferentiable (n := 1) one_ne_zero
  have hinv : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) homeomorph.symm := by
    apply (C.interior_test_holomorphic (fun y : range => homeomorph.symm y)).mpr
    have heq : C.ambientMap ∘ C.inclusion ∘ homeomorph.symm = C.ambientMap ∘ (Subtype.val : range → C.analyticSpace) := by
      funext y
      change C.ambientMap ((homeomorph (homeomorph.symm y) : range).val) = C.ambientMap y.val
      rw [homeomorph.apply_symm_apply]
    change MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin C.N → ℂ)
      (C.ambientMap ∘ C.inclusion ∘ homeomorph.symm)
    rw [heq]
    exact (N.analytic_compatibility (Subtype.val : range → C.analyticSpace)).mp hval
  have hcomp : (homeomorph.symm : range → M) ∘ homeomorph = id := funext homeomorph.symm_apply_apply
  have hderiv := mfderiv_comp point (hinv (homeomorph point)) hforward
  rw [hcomp, mfderiv_id] at hderiv
  intro left right heq
  rw [poincareRealDerivative (poincareInclusionHolomorphic N point),
    poincareRealDerivative (poincareInclusionHolomorphic N point)] at heq
  rw [← hmap, Manifold.mfderiv_subtype_val_comp_apply, Manifold.mfderiv_subtype_val_comp_apply] at heq
  exact (DFunLike.congr_fun hderiv left).trans
    ((congrArg (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) homeomorph.symm (homeomorph point)) heq).trans
      (DFunLike.congr_fun hderiv right).symm)

theorem poincareCurveHolomorphic (N : C.NormalTubes B) (j : Fin B.numComponents) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (B.smoothComponentInclusion j) := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  exact (N.component_holo j).comp (contMDiff_subtype_val.mdifferentiable (n := 1) one_ne_zero)

theorem poincareCurveOff (j : Fin B.numComponents) (point : B.smoothComponent j)
    {l : Fin B.numComponents} (hne : l ≠ j) : B.smoothComponentInclusion j point ∉ B.component l := by
  intro hmem
  exact point.property (Set.mem_iUnion.mpr ⟨⟨l, hne⟩, hmem⟩)

theorem poincareCurveDerivative (N : C.NormalTubes B) (j : Fin B.numComponents)
    (point : B.smoothComponent j) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (B.smoothComponentInclusion j) point) := by
  letI := N.ambientCharts
  letI := N.ambientReal
  letI := N.componentCharts j
  letI := N.componentReal j
  let tube := N.tube j
  let center : B.component j := point.val
  let chart := tube.productChart center
  have hsource : (center, (0 : ℂ)) ∈ chart.source := by
    rw [tube.source_eq center]
    exact ⟨tube.base_mem center, Metric.mem_ball_self zero_lt_one⟩
  have htarget : (center : C.analyticSpace) ∈ chart.target := by
    rw [← tube.zero_section center center (tube.base_mem center)]
    exact chart.map_source hsource
  let projection : C.analyticSpace → B.component j := Prod.fst ∘ chart.symm
  have hproj : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ projection (center : C.analyticSpace) :=
    (contMDiff_fst.contMDiffAt).comp _ ((tube.smooth_product_inv center).contMDiffAt
      (chart.open_target.mem_nhds htarget))
  let inclusion : B.component j → C.analyticSpace := Subtype.val
  have hlocal : projection ∘ inclusion =ᶠ[nhds center] id := by
    filter_upwards [(tube.base center).isOpen.mem_nhds (tube.base_mem center)] with b hb
    have hs : (b, (0 : ℂ)) ∈ chart.source := by
      rw [tube.source_eq center]
      exact ⟨hb, Metric.mem_ball_self zero_lt_one⟩
    change (chart.symm (b : C.analyticSpace)).1 = b
    rw [← tube.zero_section center b hb, chart.left_inv hs]
  have hderived := hlocal.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
  have hchain := mfderiv_comp center (hproj.mdifferentiableAt (by simp))
    ((N.component_holo j center).restrictScalars ℝ)
  rw [hchain, mfderiv_id] at hderived
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) inclusion center) := by
    intro left right heq
    exact (DFunLike.congr_fun hderived left).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) projection (inclusion center)) heq).trans
        (DFunLike.congr_fun hderived right))
  intro left right heq
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (inclusion ∘ (Subtype.val : B.smoothComponent j → B.component j))
    point left = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ)
      (inclusion ∘ (Subtype.val : B.smoothComponent j → B.component j)) point right at heq
  rw [Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_comp_subtype_val_apply] at heq
  exact hinj heq

end

/-- Rescale the background and apply the logarithmic corrections, also forming the
induced Kähler metrics on the punctured components. -/
noncomputable def QPCompactification.poincareKahler {N : C.NormalTubes B}
    (P : C.PoincareKahlerInput N) : C.PoincareKahler P := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let curvature (j : Fin B.numComponents) := poincareSmoothCurvature (P.sectionNorm j)
  have hbounded (j : Fin B.numComponents) :=
    poincareUniformCurvatureBound P.background (curvature j) P.background_kahler.compatible.tames
  let bound (j : Fin B.numComponents) := (hbounded j).choose
  have hbound (j : Fin B.numComponents) : 0 ≤ bound j := (hbounded j).choose_spec.1
  have hcurv (j : Fin B.numComponents) := (hbounded j).choose_spec.2
  have hopen : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) ∞ C.inclusion := (poincareInclusionHolomorphic N).contMDiff
  have hheight (j : Fin B.numComponents) (point : M) : 1 ≤ P.T j point :=
    P.height_ge_one j (C.inclusion point) (poincareInclusionOff point j)
  let openPair := poincareCorrectedPair Finset.univ P.background P.background_kahler
    B.component P.sectionNorm P.c₀ bound hbound hcurv C.inclusion hopen (poincareInclusionDerivative N)
    (fun j _ point => poincareInclusionOff point j) (fun j _ point => hheight j point)
  let curve (j : Fin B.numComponents) :=
    letI := N.componentCharts j
    letI := N.componentComplex j
    poincareCorrectedPair (Finset.univ.erase j) P.background P.background_kahler
      B.component P.sectionNorm P.c₀ bound hbound hcurv (B.smoothComponentInclusion j)
      (poincareCurveHolomorphic N j).contMDiff (poincareCurveDerivative N j)
      (fun _ hl point => poincareCurveOff j point (Finset.ne_of_mem_erase hl))
      (fun l hl point => P.height_ge_one l (B.smoothComponentInclusion j point)
        (poincareCurveOff j point (Finset.ne_of_mem_erase hl)))
  exact
    { openData :=
        { multiple := 1 + ∑ j, bound j
          multiple_pos := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hbound j)
          pair := openPair.val
          height_ge_one := hheight
          formula := openPair.property }
      curvature := curvature
      curvature_eq := fun j _ hoff => poincareSmoothCurvature_height (P.sectionNorm j) hoff P.c₀
      curvature_local_frame := fun j _ _ hframe => poincareSmoothCurvature_frame (P.sectionNorm j) hframe
      correction_split := fun j => poincareCorrectionSplit (P.sectionNorm j) P.c₀ hopen
        (fun point => poincareInclusionOff point j) (hheight j)
      curvePair := fun j => (curve j).val
      curve_formula := fun j => (curve j).property }