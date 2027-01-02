import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.Birational.Contraction
import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.AlgebraicGeometry.WeilRestriction.ComplexToReal
import PaperLib.Geometry.Complex.KobayashiIsometry
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Projectivization.AffineChart
import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.MetricSpace.CATZero
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_pullback_d283db9d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_7443efc657_d10edff4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_naturality_eaed255e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_conformal_b076a6b3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_crossing_2ee1ebef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_lifting_65e297ed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_conjugate_structure_d1588015
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_maximality_3936f146
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_conjugate_qp_acb84f2b
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nremark_d6dc6eb3c7_884883a3 : String := "a57d0e00e51b467b96446502b4107ebf"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

section ConjugateChartCalculus

variable {E F K M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [cM : ChartedSpace E M]
  [TopologicalSpace N] [cN : ChartedSpace F N]

def remarkConjDerivative (map : M → N) (point : M) : E →L[ℝ] F :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) map point

def remarkConjSigned (anti : Bool) (map : M → N) : Prop :=
  ∀ point : M, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) map point ∧
    ∀ vec : E, remarkConjDerivative (E := E) (F := F) map point (Complex.I • vec) =
      if anti then -(Complex.I • remarkConjDerivative (E := E) (F := F) map point vec)
      else Complex.I • remarkConjDerivative (E := E) (F := F) map point vec

theorem remarkConj_anti {map : M → N} :
    remarkConjSigned (E := E) (F := F) true map ↔ Complex.IsAntiholomorphic E M F N map :=
  Iff.rfl

theorem remarkConj_smulComplex (deriv : E →L[ℝ] F)
    (h : ∀ vec : E, deriv (Complex.I • vec) = Complex.I • deriv vec) (a : ℂ) (vec : E) :
    deriv (a • vec) = a • deriv vec := by
  conv_lhs => rw [← Complex.re_add_im a]
  conv_rhs => rw [← Complex.re_add_im a]
  simp only [add_smul, mul_smul, map_add]
  change deriv (a.re • vec) + deriv (a.im • (Complex.I • vec)) =
    a.re • deriv vec + a.im • (Complex.I • deriv vec)
  rw [map_smul, map_smul, h]

theorem remarkConj_holo {map : M → N} :
    remarkConjSigned (E := E) (F := F) false map ↔ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) map := by
  constructor
  · intro h point
    obtain ⟨hd, hlin⟩ := h point
    let realDeriv : E →L[ℝ] F := remarkConjDerivative map point
    let complexDeriv : E →L[ℂ] F := {
      toFun := realDeriv
      map_add' := realDeriv.map_add
      map_smul' := remarkConj_smulComplex realDeriv hlin
      cont := realDeriv.continuous }
    exact (hd.hasMFDerivAt.of_restrictScalars ℝ (f' := complexDeriv)
      (by ext vec; rfl)).mdifferentiableAt
  · intro h point
    refine ⟨(h point).restrictScalars ℝ, fun vec ↦ ?_⟩
    have heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) map point =
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) map point).restrictScalars ℝ :=
      (h point).mfderiv_restrictScalars ℝ
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) map point (Complex.I • vec) =
      (Complex.I • (remarkConjDerivative (E := E) (F := F) map point vec) : F)
    unfold remarkConjDerivative
    rw [heq]
    exact (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) map point).map_smul Complex.I vec

theorem remarkConj_compAt [NormedAddCommGroup K] [NormedSpace ℂ K]
    [TopologicalSpace P] [cP : ChartedSpace K P]
    {first : M → N} {second : N → P} {a b : Bool} {point : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) first point ∧
      ∀ vec : E, remarkConjDerivative (F := F) first point (Complex.I • vec) =
        if a then -(Complex.I • remarkConjDerivative (F := F) first point vec)
        else Complex.I • remarkConjDerivative (F := F) first point vec)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, K) second (first point) ∧
      ∀ vec : F, remarkConjDerivative (F := K) second (first point) (Complex.I • vec) =
        if b then -(Complex.I • remarkConjDerivative (F := K) second (first point) vec)
        else Complex.I • remarkConjDerivative (F := K) second (first point) vec) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, K) (second ∘ first) point ∧
      ∀ vec : E, remarkConjDerivative (F := K) (second ∘ first) point (Complex.I • vec) =
        if a ^^ b then -(Complex.I • remarkConjDerivative (F := K) (second ∘ first) point vec)
        else Complex.I • remarkConjDerivative (F := K) (second ∘ first) point vec := by
  obtain ⟨hfd, hfl⟩ := hf
  obtain ⟨hgd, hgl⟩ := hg
  refine ⟨hgd.comp point hfd, fun vec ↦ ?_⟩
  have hchain : remarkConjDerivative (E := E) (F := K) (second ∘ first) point =
      (remarkConjDerivative (E := F) (F := K) second (first point)).comp
        (remarkConjDerivative (E := E) (F := F) first point) :=
    mfderiv_comp point hgd hfd
  rw [hchain]
  cases a <;> cases b <;> simp_all [Bool.xor]

theorem remarkConj_comp [NormedAddCommGroup K] [NormedSpace ℂ K]
    [TopologicalSpace P] [cP : ChartedSpace K P]
    {first : M → N} {second : N → P} {a b : Bool}
    (hf : remarkConjSigned (E := E) (F := F) a first)
    (hg : remarkConjSigned (E := F) (F := K) b second) :
    remarkConjSigned (E := E) (F := K) (a ^^ b) (second ∘ first) :=
  fun point ↦ remarkConj_compAt (a := a) (b := b) (hf point) (hg (first point))

theorem remarkConj_holoAt {map : M → N} {point : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) map point) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) map point ∧
      ∀ vec : E, remarkConjDerivative (F := F) map point (Complex.I • vec) =
        if false then -(Complex.I • remarkConjDerivative (F := F) map point vec)
        else Complex.I • remarkConjDerivative (F := F) map point vec := by
  refine ⟨h.restrictScalars ℝ, fun vec ↦ ?_⟩
  have heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) map point =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) map point).restrictScalars ℝ := h.mfderiv_restrictScalars ℝ
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) map point (Complex.I • vec) =
    (Complex.I • (remarkConjDerivative (F := F) map point vec) : F)
  unfold remarkConjDerivative
  rw [heq]
  exact (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) map point).map_smul Complex.I vec

theorem remarkConj_inverseId [FiniteDimensional ℂ E] {original : ChartedSpace E M}
    (conj : @ConjugateComplexStructure E M _ _ _ _ original) :
    @remarkConjSigned E E M M _ _ _ _ _ conj.chartedSpace _ original true id := by
  let unreflect : E →L[ℝ] E := {
    toFun := conj.modelConj.symm
    map_add' left right := conj.modelConj.injective (by
      simp only [Homeomorph.apply_symm_apply, conj.modelConj_add])
    map_smul' a vec := conj.modelConj.injective (by
      change conj.modelConj (conj.modelConj.symm ((a : ℂ) • vec)) =
        conj.modelConj ((a : ℂ) • conj.modelConj.symm vec)
      rw [conj.modelConj_smul]
      simp)
    cont := conj.modelConj.symm.continuous }
  intro point
  let old := @chartAt E _ M _ original point
  let new := @chartAt E _ M _ conj.chartedSpace point
  have hnew : new = old.trans conj.modelConj.toOpenPartialHomeomorph := conj.chartAt_eq point
  have hcoord : (old ∘ new.symm : E → E) =ᶠ[𝓝 (new point)] unreflect := by
    have hmem : conj.modelConj.symm (new point) ∈ old.target := by
      rw [hnew]
      change conj.modelConj.symm (conj.modelConj (old point)) ∈ old.target
      rw [Homeomorph.symm_apply_apply]
      have hpoint : point ∈ old.source := by
        let : ChartedSpace E M := original
        exact mem_chart_source E point
      exact old.map_source hpoint
    filter_upwards [conj.modelConj.symm.continuous.continuousAt (old.open_target.mem_nhds hmem)]
      with vec hvec
    change old (new.symm vec) = conj.modelConj.symm vec
    rw [hnew]
    exact old.right_inv hvec
  have hdiff : @MDifferentiableAt ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ conj.chartedSpace
      E _ _ E _ 𝓘(ℝ, E) M _ original id point := by
    apply (@mdifferentiableAt_iff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ conj.chartedSpace
      E _ _ E _ 𝓘(ℝ, E) M _ original id point).mpr
    change ContinuousAt (id : M → M) point ∧
      DifferentiableWithinAt ℝ (old ∘ new.symm : E → E) (Set.range 𝓘(ℝ, E)) (new point)
    refine ⟨continuousAt_id, ?_⟩
    simpa only [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] using
      (unreflect.differentiableAt.congr_of_eventuallyEq hcoord)
  refine ⟨hdiff, fun vec ↦ ?_⟩
  have hder : @mfderiv ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ conj.chartedSpace
      E _ _ E _ 𝓘(ℝ, E) M _ original id point = unreflect := by
    simp only [mfderiv, ite_eq_left hdiff, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    change fderiv ℝ (old ∘ new.symm) (new point) = unreflect
    rw [hcoord.fderiv_eq, unreflect.fderiv]
  change _ = -(Complex.I • (_ : E))
  unfold remarkConjDerivative
  rw [hder]
  apply conj.modelConj.injective
  rw [← neg_smul]
  change conj.modelConj (conj.modelConj.symm (Complex.I • vec)) =
    conj.modelConj ((-Complex.I) • conj.modelConj.symm vec)
  rw [conj.modelConj_smul]
  simp

end ConjugateChartCalculus

section ConjugateLocalTransport

variable {E F K M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [TopologicalSpace M] [cM : ChartedSpace E M]
  [TopologicalSpace N] [cN : ChartedSpace F N]
  [TopologicalSpace P] [cP : ChartedSpace K P]

theorem remarkConjPreLocal {proj : M → N} {map : N → P} {anti : Bool}
    (hproj : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ⊤ proj)
    (hsurj : Function.Surjective proj)
    (hcomp : remarkConjSigned (E := E) (F := K) anti (map ∘ proj)) :
    remarkConjSigned (E := F) (F := K) anti map := by
  intro targetPoint
  obtain ⟨point, rfl⟩ := hsurj targetPoint
  have hpd : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ⊤ proj point :=
    (hproj point).restrictScalars ℝ
  have hmap := (hpd.mdifferentiableAt_comp_iff (I' := 𝓘(ℝ, K)) (by simp)).mp (hcomp point).1
  refine ⟨hmap, fun vec ↦ ?_⟩
  have hsurjDeriv : Function.Surjective (remarkConjDerivative (E := E) (F := F) proj point) :=
    (hpd.mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨lift, rfl⟩ := hsurjDeriv vec
  have hholo := ((remarkConj_holo (E := E) (F := F)).mpr
    (hproj.contMDiff.mdifferentiable (by simp))) point
  have hlin : remarkConjDerivative (E := E) (F := F) proj point (Complex.I • lift) =
      Complex.I • remarkConjDerivative (E := E) (F := F) proj point lift := hholo.2 lift
  have hchain : remarkConjDerivative (E := E) (F := K) (map ∘ proj) point =
      (remarkConjDerivative (E := F) (F := K) map (proj point)).comp
        (remarkConjDerivative (E := E) (F := F) proj point) :=
    mfderiv_comp point hmap hholo.1
  simpa only [hchain, ContinuousLinearMap.comp_apply, hlin] using (hcomp point).2 lift

theorem remarkConjPostLocal {proj : N → P} {map : M → N} {anti : Bool}
    (hproj : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, K) ⊤ proj) (hct : Continuous map)
    (hcomp : remarkConjSigned (E := E) (F := K) anti (proj ∘ map)) :
    remarkConjSigned (E := E) (F := F) anti map := by
  intro point
  have hpd : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, K) ⊤ proj (map point) :=
    (hproj (map point)).restrictScalars ℝ
  have hmap : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) map point :=
    ((hpd.mdifferentiableAt_localInverse (by simp)).comp point (hcomp point).1).congr_of_eventuallyEq
      (hpd.localInverse_eventuallyEq_left.comp_tendsto (hct.continuousAt (x := point))).symm
  refine ⟨hmap, fun vec ↦ ?_⟩
  have hInjective : Function.Injective (remarkConjDerivative (E := F) (F := K) proj (map point)) :=
    (hpd.mfderivToContinuousLinearEquiv (by simp)).injective
  have hholo := ((remarkConj_holo (E := F) (F := K)).mpr
    (hproj.contMDiff.mdifferentiable (by simp))) (map point)
  have hlin (input : F) : remarkConjDerivative (E := F) (F := K) proj (map point) (Complex.I • input) =
      Complex.I • remarkConjDerivative (E := F) (F := K) proj (map point) input := hholo.2 input
  have hchain : remarkConjDerivative (E := E) (F := K) (proj ∘ map) point =
      (remarkConjDerivative (E := F) (F := K) proj (map point)).comp
        (remarkConjDerivative (E := E) (F := F) map point) :=
    mfderiv_comp point hholo.1 hmap
  apply hInjective
  cases anti <;>
    simpa only [Bool.false_eq_true, ↓reduceIte, hchain, ContinuousLinearMap.comp_apply, map_neg, hlin]
      using (hcomp point).2 vec

end ConjugateLocalTransport

section ConjugateCoordinateTransport

open TopologicalSpace
open scoped ComplexConjugate

abbrev remarkConjOpenChart {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (charts : ChartedSpace E M) (U : Opens M) : ChartedSpace E U :=
  haveI := charts
  inferInstance

theorem remarkConjOpenId {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] (old new : ChartedSpace E M) (U : Opens M) {anti : Bool}
    (h : @remarkConjSigned E E M M _ _ _ _ _ old _ new anti id) :
    @remarkConjSigned E E U U _ _ _ _ _ (remarkConjOpenChart old U) _
      (remarkConjOpenChart new U) anti id := by
  have oldLocal : letI := old; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (Subtype.val : U → M) := by
    let : ChartedSpace E M := old
    exact isLocalDiffeomorph_subtype_val
  have newLocal : letI := new; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (Subtype.val : U → M) := by
    let : ChartedSpace E M := new
    exact isLocalDiffeomorph_subtype_val
  have hval : @remarkConjSigned E E U M _ _ _ _ _ (remarkConjOpenChart old U) _ new anti
      Subtype.val := by
    have hOld : @remarkConjSigned E E U M _ _ _ _ _ (remarkConjOpenChart old U) _ old false
        Subtype.val := by
      letI : ChartedSpace E M := old
      exact (remarkConj_holo (E := E) (F := E)).mpr (oldLocal.contMDiff.mdifferentiable (by simp))
    have hcomp := remarkConj_comp (cM := remarkConjOpenChart old U) (cN := old) (cP := new) hOld h
    cases anti <;> exact hcomp
  exact remarkConjPostLocal (cM := remarkConjOpenChart old U)
    (cN := remarkConjOpenChart new U) (cP := new) newLocal continuous_id hval

theorem remarkConjScalarSigned : remarkConjSigned (E := ℂ) (F := ℂ) true (conj : ℂ → ℂ) := by
  intro point
  refine ⟨mdifferentiableAt_iff_differentiableAt.mpr Complex.conjCLE.differentiableAt, fun vec ↦ ?_⟩
  have hderiv : fderiv ℝ (conj : ℂ → ℂ) point = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.fderiv
  unfold remarkConjDerivative
  rw [mfderiv_eq_fderiv, hderiv]
  change conj (Complex.I * vec) = -(Complex.I * conj vec)
  rw [map_mul, Complex.conj_I, neg_mul]

def remarkConjPiLinear (ι : Type*) [Fintype ι] : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun index ↦ Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj index)

def remarkConjPiHomeo (ι : Type*) [Fintype ι] : (ι → ℂ) ≃ₜ (ι → ℂ) where
  toFun := remarkConjPiLinear ι
  invFun := remarkConjPiLinear ι
  left_inv point := by ext index; exact star_star (point index)
  right_inv point := by ext index; exact star_star (point index)
  continuous_toFun := (remarkConjPiLinear ι).continuous
  continuous_invFun := (remarkConjPiLinear ι).continuous

theorem remarkConjPiSigned (ι : Type*) [Fintype ι] :
    remarkConjSigned (E := ι → ℂ) (F := ι → ℂ) true (remarkConjPiLinear ι) := by
  intro point
  refine ⟨mdifferentiableAt_iff_differentiableAt.mpr (remarkConjPiLinear ι).differentiableAt, fun vec ↦ ?_⟩
  unfold remarkConjDerivative
  rw [mfderiv_eq_fderiv, (remarkConjPiLinear ι).fderiv]
  ext index
  change conj (Complex.I * vec index) = -(Complex.I * conj (vec index))
  rw [map_mul, Complex.conj_I, neg_mul]

abbrev remarkConjPiOpen {ι : Type*} [Fintype ι] (W : Opens (ι → ℂ)) : Opens (ι → ℂ) :=
  ⟨remarkConjPiHomeo ι '' (W : Set (ι → ℂ)), (remarkConjPiHomeo ι).isOpenMap _ W.isOpen⟩

theorem remarkConjPiOpenSigned {ι : Type*} [Fintype ι] (W : Opens (ι → ℂ)) :
    let Wbar := remarkConjPiOpen W
    let equiv : W ≃ₜ Wbar := (remarkConjPiHomeo ι).image W
    remarkConjSigned (E := ι → ℂ) (F := ι → ℂ) true (equiv : W → Wbar) ∧
      remarkConjSigned (E := ι → ℂ) (F := ι → ℂ) true (equiv.symm : Wbar → W) := by
  intro Wbar equiv
  have hW : IsLocalDiffeomorph 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) ⊤
      (Subtype.val : W → ι → ℂ) := isLocalDiffeomorph_subtype_val
  have hWbar : IsLocalDiffeomorph 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) ⊤
      (Subtype.val : Wbar → ι → ℂ) := isLocalDiffeomorph_subtype_val
  refine ⟨remarkConjPostLocal hWbar equiv.continuous ?_,
    remarkConjPostLocal hW equiv.symm.continuous ?_⟩
  · exact remarkConj_comp ((remarkConj_holo (E := ι → ℂ)).mpr
      (hW.contMDiff.mdifferentiable (by simp))) (remarkConjPiSigned ι)
  · exact remarkConj_comp ((remarkConj_holo (E := ι → ℂ)).mpr
      (hWbar.contMDiff.mdifferentiable (by simp))) (remarkConjPiSigned ι)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem remarkConjCoordinateDiffeomorph {E M ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [Fintype ι]
    (old new : ChartedSpace E M)
    (oldManifold : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ M _ old)
    (newManifold : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ M _ new)
    (hTo : @remarkConjSigned E E M M _ _ _ _ _ old _ new true id)
    (hFrom : @remarkConjSigned E E M M _ _ _ _ _ new _ old true id)
    (V : Opens M) (W : Opens (ι → ℂ))
    (coords : letI := old; Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) V W ⊤) :
    letI := new
    ∃ coordsBar : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) V (remarkConjPiOpen W) ⊤,
      ∀ point index, (coordsBar point).val index = star ((coords point).val index) := by
  let equiv : W ≃ₜ remarkConjPiOpen W := (remarkConjPiHomeo ι).image W
  have hTo' := remarkConjOpenId old new V hTo
  have hFrom' := remarkConjOpenId new old V hFrom
  obtain ⟨forward, hforward, hbackward⟩ := coords
  have hcoords := (remarkConj_holo (E := E) (F := ι → ℂ) (cM := remarkConjOpenChart old V)).mpr (by
    letI : ChartedSpace E V := remarkConjOpenChart old V
    exact ContMDiff.mdifferentiable hforward (by simp))
  have hcoords' := (remarkConj_holo (E := ι → ℂ) (F := E) (cN := remarkConjOpenChart old V)).mpr (by
    letI : ChartedSpace E V := remarkConjOpenChart old V
    exact ContMDiff.mdifferentiable hbackward (by simp))
  letI : ChartedSpace E M := new
  letI : IsManifold 𝓘(ℂ, E) ⊤ M := newManifold
  refine ⟨⟨forward.trans equiv.toEquiv, ?_, ?_⟩, fun _ _ ↦ rfl⟩
  · have hcomp := remarkConj_comp (cM := remarkConjOpenChart new V) (cN := remarkConjOpenChart old V)
      hFrom' (remarkConj_comp (cM := remarkConjOpenChart old V) hcoords (remarkConjPiOpenSigned W).1)
    exact ((remarkConj_holo (E := E) (F := ι → ℂ) (cM := remarkConjOpenChart new V)).mp hcomp).contMDiff
  · have hcomp := remarkConj_comp (cN := remarkConjOpenChart old V) (cP := remarkConjOpenChart new V)
      (remarkConj_comp (cP := remarkConjOpenChart old V) (remarkConjPiOpenSigned W).2 hcoords') hTo'
    exact ((remarkConj_holo (E := ι → ℂ) (F := E) (cN := remarkConjOpenChart new V)).mp hcomp).contMDiff

end ConjugateCoordinateTransport

/-- A holomorphic map on the conjugate source is antiholomorphic on the original source. -/
theorem mdifferentiable_conjugate_source_iff {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    (u : M → N) :
    let c := conjugateComplexStructure E M
    let Anti := Complex.IsAntiholomorphic E M F N u
    letI : ChartedSpace E M := c.chartedSpace
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) u ↔ Anti := by
  dsimp only
  let conj := conjugateComplexStructure E M
  constructor
  · intro h
    exact (remarkConj_anti (E := E)).mp (remarkConj_comp (cN := conj.chartedSpace)
      ((remarkConj_anti (E := E) (cN := conj.chartedSpace)).mpr conj.isAntiholomorphic_id)
      ((remarkConj_holo (E := E) (cM := conj.chartedSpace)).mpr h))
  · intro h
    exact (remarkConj_holo (E := E) (cM := conj.chartedSpace)).mp
      (remarkConj_comp (cM := conj.chartedSpace) (remarkConj_inverseId conj)
        ((remarkConj_anti (E := E)).mpr h))

/-- A biholomorphism with conjugate source is anti-biholomorphic in both directions
for the original charts. -/
theorem conjugate_source_biholomorph_is_anti {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [cM : ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace N] [cN : ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N] :
    let c := conjugateComplexStructure E M
    letI : ChartedSpace E M := c.chartedSpace
    ∀ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) M N ⊤,
      @Complex.IsAntiholomorphic E M F N _ _ _ cM _ _ _ cN e ∧
      @Complex.IsAntiholomorphic F N E M _ _ _ cN _ _ _ cM e.symm := by
  dsimp only
  intro e
  let conj := conjugateComplexStructure E M
  let inverse : N → M := by
    let : ChartedSpace E M := conj.chartedSpace
    exact (e.symm : N → M)
  have hf : @remarkConjSigned E F M N _ _ _ _ _ conj.chartedSpace _ cN false e := by
    let : ChartedSpace E M := conj.chartedSpace
    exact (remarkConj_holo (E := E)).mpr (e.contMDiff.mdifferentiable (by simp))
  have hg : @remarkConjSigned F E N M _ _ _ _ _ cN _ conj.chartedSpace false inverse := by
    let : ChartedSpace E M := conj.chartedSpace
    exact (remarkConj_holo (E := F)).mpr (e.symm.contMDiff.mdifferentiable (by simp))
  exact ⟨(remarkConj_anti (E := E)).mp (remarkConj_comp (cN := conj.chartedSpace)
      ((remarkConj_anti (E := E) (cN := conj.chartedSpace)).mpr conj.isAntiholomorphic_id) hf),
    (remarkConj_anti (E := F)).mp (remarkConj_comp (cN := conj.chartedSpace)
      hg (remarkConj_inverseId conj))⟩

/-- The original deck transformations are holomorphic also for the conjugate atlas. -/
theorem conjugate_deck_action {G E X : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction G X] [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X] :
    let c := conjugateComplexStructure E X
    letI : ChartedSpace E X := c.chartedSpace
    ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X := by
  dsimp only
  let conj := conjugateComplexStructure E X
  let old : ChartedSpace E X := inferInstance
  have hm := conj.isManifold
  have hbar (g : G) : @remarkConjSigned E E X X _ _ _ _ _ conj.chartedSpace _ conj.chartedSpace
      false (fun point : X ↦ g • point) := by
    have h : remarkConjSigned (E := E) (F := E) false (fun point : X ↦ g • point) :=
      (remarkConj_holo (E := E)).mpr
        ((contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ⊤) g).mdifferentiable (by simp))
    exact remarkConj_comp (cM := conj.chartedSpace) (cN := old) (cP := conj.chartedSpace)
      (remarkConj_inverseId conj)
      (remarkConj_comp (cP := conj.chartedSpace) h
        ((remarkConj_anti (E := E) (cN := conj.chartedSpace)).mpr conj.isAntiholomorphic_id))
  let : ChartedSpace E X := conj.chartedSpace
  let : IsManifold 𝓘(ℂ, E) ⊤ X := hm
  exact ⟨fun g ↦ ((remarkConj_holo (E := E)).mp (hbar g)).contMDiff⟩

section ConjugateSchemeTransport

open Limits PaperLib.AlgebraicGeometry

abbrev remarkConjSchemeOver (V : Scheme.{0}) [V.Over (Spec (.of ℂ))] :
    V.Over (Spec (.of ℂ)) :=
  ⟨(V ↘ Spec (.of ℂ)) ≫ specComplexConj⟩

def remarkConjSchemePointEquiv (V : Scheme.{0}) [V.Over (Spec (.of ℂ))] :
    QPComplexPoint V ≃ @QPComplexPoint V (remarkConjSchemeOver V) where
  toFun point := ⟨specComplexConj ≫ point.val, by
    change (specComplexConj ≫ point.val) ≫ (V ↘ Spec (.of ℂ)) ≫ specComplexConj = _
    rw [Category.assoc, ← Category.assoc point.val, point.property, Category.id_comp,
      specComplexConj_comp_self]⟩
  invFun point := ⟨specComplexConj ≫ point.val, by
    have hp : point.val ≫ (V ↘ Spec (.of ℂ)) ≫ specComplexConj = 𝟙 _ := point.property
    calc
      (specComplexConj ≫ point.val) ≫ (V ↘ Spec (.of ℂ)) =
          specComplexConj ≫ (point.val ≫ (V ↘ Spec (.of ℂ)) ≫ specComplexConj) ≫
            specComplexConj := by simp [Category.assoc]
      _ = 𝟙 _ := by rw [hp]; simp⟩
  left_inv point := Subtype.ext (by
    change specComplexConj ≫ specComplexConj ≫ point.val = point.val
    simp [← Category.assoc])
  right_inv point := Subtype.ext (by
    change specComplexConj ≫ specComplexConj ≫ point.val = point.val
    simp [← Category.assoc])

theorem remarkConjSchemePoint_point (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    (point : QPComplexPoint V) :
    @QPComplexPoint.point V (remarkConjSchemeOver V) (remarkConjSchemePointEquiv V point) =
      point.point := by
  change point.val (specComplexConj (IsLocalRing.closedPoint ℂ)) =
    point.val (IsLocalRing.closedPoint ℂ)
  exact congrArg (fun sourcePoint ↦ point.val sourcePoint) (Subsingleton.elim _ _)

def remarkConjSchemeIso (V : Scheme.{0}) [V.Over (Spec (.of ℂ))] :
    V ≅ complexConjugateScheme V :=
  haveI : IsIso specComplexConj := inferInstanceAs (IsIso specComplexConjIso.hom)
  (asIso (pullback.fst (V ↘ Spec (.of ℂ)) specComplexConj)).symm

theorem remarkConjSchemePoint_comp_iso (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    (point : QPComplexPoint V) :
    (remarkConjSchemePointEquiv V point).val ≫ (remarkConjSchemeIso V).hom =
      point.conjugate.val := by
  apply (cancel_mono (remarkConjSchemeIso V).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (QPComplexPoint.conjugate_fst point).symm

theorem remarkConjScheme_residue (point : Spec (.of ℂ)) :
    specComplexConj.residueFieldMap point ≫ (Scheme.Spec.residueFieldIsoOfField point).hom =
      (Scheme.Spec.residueFieldIsoOfField (specComplexConj point)).hom ≫
        CommRingCat.ofHom (starRingEnd ℂ) := by
  apply (cancel_epi (Scheme.Spec.residueFieldIsoOfField (specComplexConj point)).inv).mp
  rw [Scheme.Hom.residueFieldIsoOfField_inv_residueFieldMap_assoc,
    Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Scheme.Spec.residueFieldIsoOfField, Iso.trans_hom, Iso.symm_hom,
    asIso_inv, IsIso.hom_inv_id_assoc]
  rw [specComplexConj_def, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1200000 in
theorem remarkConjSchemePoint_eval (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    (point : QPComplexPoint V) (U : V.Opens) (hpt : point.point ∈ U)
    (hconj : @QPComplexPoint.point V (remarkConjSchemeOver V) (remarkConjSchemePointEquiv V point) ∈ U)
    (g : Γ(V, U)) :
    @QPComplexPoint.eval V (remarkConjSchemeOver V) (remarkConjSchemePointEquiv V point) U hconj g =
      star (point.eval U hpt g) := by
  let origin : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  let destination := specComplexConj origin
  have hcomp : (specComplexConj ≫ point.val).residueFieldMap origin ≫
      (Scheme.Spec.residueFieldIsoOfField origin).hom =
      point.val.residueFieldMap destination ≫ (Scheme.Spec.residueFieldIsoOfField destination).hom ≫
        CommRingCat.ofHom (starRingEnd ℂ) := by
    let first := point.val.residueFieldMap destination
    let second := specComplexConj.residueFieldMap origin
    let iso := (Scheme.Spec.residueFieldIsoOfField origin).hom
    have hc : (specComplexConj ≫ point.val).residueFieldMap origin = first ≫ second :=
      Scheme.residueFieldMap_comp specComplexConj point.val origin
    calc
      _ = (first ≫ second) ≫ iso := congrArg (· ≫ iso) hc
      _ = first ≫ second ≫ iso := Category.assoc _ _ _
      _ = _ := congrArg (first ≫ ·) (remarkConjScheme_residue origin)
  have heval (base : Spec (.of ℂ)) (hbase : point.val base ∈ U) :
      (V.evaluation U (point.val base) hbase ≫ point.val.residueFieldMap base ≫
        (Scheme.Spec.residueFieldIsoOfField base).hom ≫ CommRingCat.ofHom (starRingEnd ℂ)) g =
        star (point.eval U hpt g) := by
    have hbase' : base = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst base
    rfl
  have hDest : point.val destination ∈ U := hconj
  exact (congrArg (fun a : V.residueField (point.val destination) ⟶ CommRingCat.of ℂ ↦
    (V.evaluation U (point.val destination) hDest ≫ a) g) hcomp).trans (heval destination hDest)

def remarkConjProjectiveMap (dim : ℕ) : projectiveSpace ℂ dim ⟶ projectiveSpace ℂ dim :=
  letI : Algebra ℂ ℂ := (starRingEnd ℂ).toAlgebra
  projectiveSpaceBaseChange ℂ ℂ dim

theorem remarkConjProjectiveSquare (dim : ℕ) :
    IsPullback (remarkConjProjectiveMap dim) (projectiveSpace ℂ dim ↘ Spec (.of ℂ))
      (projectiveSpace ℂ dim ↘ Spec (.of ℂ)) specComplexConj := by
  letI : Algebra ℂ ℂ := (starRingEnd ℂ).toAlgebra
  exact isPullback_projectiveSpaceBaseChange ℂ ℂ dim

theorem remarkConjProjectivePointIdeal {dim : ℕ} (point : projectiveSpace ℂ dim)
    (poly : MvPolynomial (Fin (dim + 1)) ℂ) :
    poly ∈ qpProjectivePointIdeal (remarkConjProjectiveMap dim point) ↔
      MvPolynomial.map (starRingEnd ℂ) poly ∈ qpProjectivePointIdeal point := by
  rfl

end ConjugateSchemeTransport

section ConjugateQuasiProjective

open TopologicalSpace PaperLib.AlgebraicGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hmOld : IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]

theorem remarkConjOpenInclusion (V W : Opens M) (hV : ∀ point : V, point.val ∈ W) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun point : V ↦ (⟨point.val, hV point⟩ : W)) := by
  have hVlocal : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (Subtype.val : V → M) :=
    isLocalDiffeomorph_subtype_val
  intro point
  apply (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (J := 𝓘(ℂ, E)) (I := 𝓘(ℂ, E))).mp
  exact hVlocal.contMDiff.mdifferentiable (by simp) point

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
abbrev remarkConjQP (S : SmoothQuasiProjectiveStructure E M) (cNew : ChartedSpace E M)
    (hmNew : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ M _ cNew)
    (hTo : @remarkConjSigned E E M M _ _ _ _ _ cOld _ cNew true id)
    (hFrom : @remarkConjSigned E E M M _ _ _ _ _ cNew _ cOld true id) :
    @SmoothQuasiProjectiveStructure E M _ _ _ _ cNew hmNew _ := by
  letI : ChartedSpace E M := cOld
  letI : IsManifold 𝓘(ℂ, E) ⊤ M := hmOld
  let equiv := S.iota.trans (remarkConjSchemePointEquiv S.X_alg)
  have hpoint (point : M) :
      @QPComplexPoint.point S.X_alg (remarkConjSchemeOver S.X_alg) (equiv point) =
        (S.iota point).point := remarkConjSchemePoint_point _ _
  have hOpen (U : S.X_alg.Opens) : IsOpen {point |
      @QPComplexPoint.point S.X_alg (remarkConjSchemeOver S.X_alg) (equiv point) ∈ U} := by
    simpa only [hpoint] using S.isOpen_preimage U
  haveI : IsIso specComplexConj := inferInstanceAs (IsIso specComplexConjIso.hom)
  refine @SmoothQuasiProjectiveStructure.mk E M _ _ _ _ cNew hmNew _ S.X_alg
    (remarkConjSchemeOver S.X_alg) S.integral ?_ ?_ equiv hOpen ?_ ?_
  · change Smooth ((S.X_alg ↘ Spec (.of ℂ)) ≫ specComplexConj)
    infer_instance
  · exact (MorphismProperty.cancel_right_of_respectsIso @IsQuasiProjective _ _).mpr S.quasiProjective
  · intro U g
    let V : Opens M := ⟨_, hOpen U⟩
    let W : Opens M := ⟨_, S.isOpen_preimage U⟩
    have hV (point : V) : (S.iota point.val).point ∈ U := hpoint point.val ▸ point.property
    let oldEval : V → ℂ := fun point ↦ (S.iota point.val).eval U (hV point) g
    let newEval : V → ℂ := fun point ↦
      @QPComplexPoint.eval _ (remarkConjSchemeOver S.X_alg) (equiv point.val) U point.property g
    have hRegular := S.holomorphic_eval U g
    have hRestrict := remarkConjOpenInclusion (cOld := cOld) V W hV
    have hOrig := hRegular.comp hRestrict
    change MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) oldEval at hOrig
    have horiginal := (remarkConj_holo (E := E) (F := ℂ) (cM := remarkConjOpenChart cOld V)).mpr hOrig
    have hsource := remarkConjOpenId cNew cOld V hFrom
    have hnew := (remarkConj_holo (E := E) (F := ℂ) (cM := remarkConjOpenChart cNew V)).mp
      (remarkConj_comp (cM := remarkConjOpenChart cNew V) (cN := remarkConjOpenChart cOld V)
        hsource (remarkConj_comp (cM := remarkConjOpenChart cOld V) horiginal remarkConjScalarSigned))
    have hEval : newEval = star ∘ oldEval := by
      funext point
      exact remarkConjSchemePoint_eval S.X_alg _ U (hV point) point.property g
    letI : ChartedSpace E V := remarkConjOpenChart cNew V
    change MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) newEval
    rw [hEval]
    exact hnew
  · intro point
    obtain ⟨U, hU, V, hV, hVU, g, W, coords, hcoords⟩ := S.local_coordinates point
    obtain ⟨coordsBar, hcoordsBar⟩ := remarkConjCoordinateDiffeomorph cOld cNew
      inferInstance hmNew hTo hFrom V W coords
    refine ⟨U, hU, V, hV, fun point ↦ (hpoint point.val).symm ▸ hVU point,
      g, remarkConjPiOpen W, coordsBar, fun point index ↦ ?_⟩
    rw [hcoordsBar, hcoords]
    exact (remarkConjSchemePoint_eval S.X_alg _ U (hVU point) _ (g index)).symm

end ConjugateQuasiProjective

section ConjugateProjectiveAnalytic

open Projectivization TopologicalSpace Set Filter
open scoped ComplexConjugate Topology LinearAlgebra.Projectivization

def remarkConjPiSemilinear (ι : Type*) [Fintype ι] :
    (ι → ℂ) ≃SL[starRingEnd ℂ] (ι → ℂ) where
  toFun := remarkConjPiLinear ι
  invFun := remarkConjPiLinear ι
  left_inv := (remarkConjPiHomeo ι).left_inv
  right_inv := (remarkConjPiHomeo ι).right_inv
  map_add' := (remarkConjPiLinear ι).map_add
  map_smul' scalar point := by
    ext index
    exact map_mul (starRingEnd ℂ) scalar (point index)
  continuous_toFun := (remarkConjPiLinear ι).continuous
  continuous_invFun := (remarkConjPiLinear ι).continuous

def remarkConjProjectivization (dim : ℕ) :
    (ℙ ℂ (Fin (dim + 1) → ℂ)) ≃ₜ (ℙ ℂ (Fin (dim + 1) → ℂ)) :=
  (remarkConjPiSemilinear (Fin (dim + 1))).mapProjectivization

theorem remarkConjProjectivization_involutive (dim : ℕ) :
    Function.Involutive (remarkConjProjectivization dim) := by
  intro point
  induction point using Projectivization.ind with
  | h vec hvec =>
    unfold remarkConjProjectivization
    rw [ContinuousLinearEquiv.mapProjectivization_mk, ContinuousLinearEquiv.mapProjectivization_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact ((remarkConjPiHomeo _).left_inv vec).symm

theorem remarkConjProjectivization_affineChart {dim : ℕ} (index : Fin (dim + 1))
    (point : ℙ ℂ (Fin (dim + 1) → ℂ)) (hp : point ∈ affineOpen index) :
    remarkConjProjectivization dim point =
      (affineChart index).symm (remarkConjPiLinear (Fin dim) (affineChart index point)) := by
  induction point using Projectivization.ind with
  | h vec hvec =>
    have hval : vec index ≠ 0 := (mk_mem_affineOpen_iff index vec hvec).mp hp
    let refl := remarkConjPiSemilinear (Fin (dim + 1))
    have hne : refl vec ≠ 0 := refl.map_ne_zero_iff.mpr hvec
    have hIndex : refl vec index ≠ 0 := (starRingAut (R := ℂ)).map_ne_zero_iff.mpr hval
    have hMem : Projectivization.mk ℂ (refl vec) hne ∈ (affineChart index).source :=
      (mk_mem_affineOpen_iff index _ _).mpr hIndex
    unfold remarkConjProjectivization
    rw [ContinuousLinearEquiv.mapProjectivization_mk]
    refine ((affineChart index).left_inv hMem).symm.trans (congrArg (affineChart index).symm ?_)
    rw [affineChart_mk, affineChart_mk]
    ext coordinate
    exact (map_div₀ (starRingEnd ℂ) (vec (index.succAbove coordinate)) (vec index)).symm

theorem remarkConjProjectivization_signed (dim : ℕ) :
    remarkConjSigned (E := Fin dim → ℂ) (F := Fin dim → ℂ) true
      (remarkConjProjectivization dim) := by
  intro point
  obtain ⟨index, hindex⟩ := exists_mem_affineOpen point
  have hChart := remarkConj_holoAt
    ((contMDiffOn_affineChart index ⊤).contMDiffAt ((isOpen_affineOpen index).mem_nhds hindex)
      |>.mdifferentiableAt (by simp))
  have hInv := (remarkConj_holo (E := Fin dim → ℂ) (F := Fin dim → ℂ)).mpr
    ((contMDiff_affineChart_symm (𝕜 := ℂ) index ⊤).mdifferentiable (by simp))
  have hComp := remarkConj_compAt (a := true) (b := false)
    (remarkConj_compAt (a := false) (b := true) hChart (remarkConjPiSigned _ _))
    (hInv (remarkConjPiLinear _ (affineChart index point)))
  have hEq : (remarkConjProjectivization dim : _ → _) =ᶠ[𝓝 point]
      (affineChart index).symm ∘ (remarkConjPiLinear _ ∘ affineChart index) := by
    filter_upwards [(isOpen_affineOpen index).mem_nhds hindex] with x hx
    exact remarkConjProjectivization_affineChart index x hx
  refine ⟨hEq.mdifferentiableAt_iff.mpr hComp.1, fun vec ↦ ?_⟩
  unfold remarkConjDerivative
  rw [hEq.mfderiv_eq]
  exact hComp.2 vec

theorem remarkConjPolynomial_involutive (ι : Type*) :
    Function.Involutive (MvPolynomial.map (σ := ι) (starRingEnd ℂ)) :=
  MvPolynomial.map_leftInverse star_star

theorem remarkConjPolynomial_eval {ι : Type*} (vec : ι → ℂ) (poly : MvPolynomial ι ℂ) :
    MvPolynomial.eval (conj ∘ vec) (MvPolynomial.map (starRingEnd ℂ) poly) =
      conj (MvPolynomial.eval vec poly) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_comp (starRingEnd ℂ)]

theorem remarkConjProjectiveZeroLocus_iff {dim count : ℕ}
    (poly : Fin count → MvPolynomial (Fin (dim + 1)) ℂ) (degree : Fin count → ℕ)
    (hpoly : ∀ index, (poly index).IsHomogeneous (degree index))
    (point : ℙ ℂ (Fin (dim + 1) → ℂ)) :
    remarkConjProjectivization dim point ∈ qpProjectiveZeroLocus
      (MvPolynomial.map (starRingEnd ℂ) ∘ poly) ↔ point ∈ qpProjectiveZeroLocus poly := by
  induction point using Projectivization.ind with
  | h vec hvec =>
    have hpoly' : ∀ index, ((MvPolynomial.map (starRingEnd ℂ) ∘ poly) index).IsHomogeneous (degree index) :=
      fun index ↦ (hpoly index).map (starRingEnd ℂ)
    unfold remarkConjProjectivization
    rw [ContinuousLinearEquiv.mapProjectivization_mk, complexProjectiveZeroLocus_mk_iff hpoly',
      complexProjectiveZeroLocus_mk_iff hpoly]
    change (∀ index, MvPolynomial.eval (conj ∘ vec) (MvPolynomial.map (starRingEnd ℂ) (poly index)) = 0) ↔ _
    refine forall_congr' fun index ↦ ?_
    rw [remarkConjPolynomial_eval]
    exact (starRingAut (R := ℂ)).map_eq_zero_iff

def remarkConjProjectiveZeroLocusHomeo {dim count : ℕ}
    (poly : Fin count → MvPolynomial (Fin (dim + 1)) ℂ) (degree : Fin count → ℕ)
    (hpoly : ∀ index, (poly index).IsHomogeneous (degree index)) :
    (qpProjectiveZeroLocus poly : Type) ≃ₜ
      (qpProjectiveZeroLocus (MvPolynomial.map (starRingEnd ℂ) ∘ poly) : Type) where
  toFun point := ⟨remarkConjProjectivization dim point.val,
    (remarkConjProjectiveZeroLocus_iff poly degree hpoly point.val).mpr point.property⟩
  invFun point := ⟨remarkConjProjectivization dim point.val,
    (remarkConjProjectiveZeroLocus_iff poly degree hpoly _).mp (by
      rw [remarkConjProjectivization_involutive]; exact point.property)⟩
  left_inv point := Subtype.ext (remarkConjProjectivization_involutive dim point.val)
  right_inv point := Subtype.ext (remarkConjProjectivization_involutive dim point.val)
  continuous_toFun := ((remarkConjProjectivization dim).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((remarkConjProjectivization dim).continuous.comp continuous_subtype_val).subtype_mk _

end ConjugateProjectiveAnalytic

section ConjugateCompactification

open TopologicalSpace Limits PaperLib.AlgebraicGeometry Set
open scoped ComplexConjugate

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hmOld : IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]

theorem remarkConjInteriorAntiTest {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) {F B : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ⊤ B]
    (map : B → M) :
    remarkConjSigned (E := F) (F := E) true map ↔
      remarkConjSigned (E := F) (F := Fin C.N → ℂ) true (C.ambientMap ∘ C.inclusion ∘ map) := by
  let source := conjugateComplexStructure F B
  have hTest := @QPCompactification.interior_test_holomorphic E M _ _ _ _ cOld hmOld _ S C F B
    _ _ _ _ source.chartedSpace source.isManifold map
  exact ((mdifferentiable_conjugate_source_iff map).trans remarkConj_anti.symm).symm.trans
    (hTest.trans ((mdifferentiable_conjugate_source_iff
      (C.ambientMap ∘ C.inclusion ∘ map)).trans remarkConj_anti.symm))

variable (new : ChartedSpace E M) (hmNew : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ M _ new)
  (hTo : @remarkConjSigned E E M M _ _ _ _ _ cOld _ new true id)
  (hFrom : @remarkConjSigned E E M M _ _ _ _ _ new _ cOld true id)
  {S : @SmoothQuasiProjectiveStructure E M _ _ _ _ cOld hmOld _}
  (Sbar : @SmoothQuasiProjectiveStructure E M _ _ _ _ new hmNew _)
  (sourceIso : Sbar.X_alg ≅ (letI := cOld; S.X_alg))
  (hBase : sourceIso.hom ≫ (letI := cOld; S.X_alg ↘ Spec (.of ℂ)) ≫ specComplexConj =
    CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex)
  (hPoint : ∀ point : M, (Sbar.iota point).val ≫ sourceIso.hom =
    specComplexConj ≫ (letI := cOld; (S.iota point).val))
  (C : @QPCompactification E M _ _ _ _ cOld hmOld _ S)

abbrev remarkConjCompactDense :
    TauCeti.DenseCompactification (CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex) := by
  let base := CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex
  letI : ChartedSpace E M := cOld
  haveI : IsIso specComplexConj := inferInstanceAs (IsIso specComplexConjIso.hom)
  have hFactor : (sourceIso.hom ≫ C.j) ≫ (C.denseCompactification.obj.p ≫ specComplexConj) = base := by
    rw [Category.assoc, ← Category.assoc C.j, C.denseCompactification.obj.obj.ι_π, hBase]
  exact ⟨TauCeti.Compactification.ofHom (sourceIso.hom ≫ C.j)
    (C.denseCompactification.obj.p ≫ specComplexConj) hFactor, by
      change IsSchemeTheoreticallyDominant (sourceIso.hom ≫ C.j)
      infer_instance⟩

def remarkConjProjectiveIso (dim : ℕ) : projectiveSpace ℂ dim ≅ projectiveSpace ℂ dim := by
  haveI : IsIso specComplexConj := inferInstanceAs (IsIso specComplexConjIso.hom)
  haveI := (remarkConjProjectiveSquare dim).isIso_fst_of_isIso
  exact asIso (remarkConjProjectiveMap dim)

theorem remarkConjEmbedding_ideal {V : Scheme.{0}} {dim : ℕ} (embed : V ⟶ projectiveSpace ℂ dim)
    (poly : MvPolynomial (Fin (dim + 1)) ℂ) :
    poly ∈ qpEmbeddingIdeal (embed ≫ (remarkConjProjectiveIso dim).inv) ↔
      MvPolynomial.map (starRingEnd ℂ) poly ∈ qpEmbeddingIdeal embed := by
  simp only [qpEmbeddingIdeal, Ideal.mem_iInf]
  apply forall_congr'
  intro point
  have hMap : remarkConjProjectiveMap dim ((embed ≫ (remarkConjProjectiveIso dim).inv) point) =
      embed point := by
    change ((embed ≫ (remarkConjProjectiveIso dim).inv) ≫ (remarkConjProjectiveIso dim).hom) point = _
    simp [Category.assoc]
  have h := (remarkConjProjectivePointIdeal ((embed ≫ (remarkConjProjectiveIso dim).inv) point)
    (MvPolynomial.map (starRingEnd ℂ) poly)).symm
  rwa [hMap, remarkConjPolynomial_involutive] at h

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
abbrev remarkConjCompactification : @QPCompactification E M _ _ _ _ new hmNew _ Sbar := by
  let barIota := Sbar.iota
  let D := remarkConjCompactDense (cOld := cOld) (hmOld := hmOld) new hmNew Sbar sourceIso hBase C
  letI : ChartedSpace E M := cOld
  let embed := C.embedding ≫ (remarkConjProjectiveIso C.N).inv
  let pointEquiv : @QPComplexPoint C.Xbar_alg C.overComplex ≃
      @QPComplexPoint D.obj.Xbar (qpCompactificationOver D) :=
    @remarkConjSchemePointEquiv C.Xbar_alg C.overComplex
  let equiv := remarkConjProjectiveZeroLocusHomeo C.equations C.equationDegrees C.equations_homogeneous
  have hInc (point : M) :
      pointEquiv.symm (qpCompactificationInteriorPoint D (barIota point)) =
        qpCompactificationInteriorPoint C.denseCompactification (S.iota point) := by
    apply pointEquiv.injective
    refine (pointEquiv.apply_symm_apply _).trans ?_
    apply Subtype.ext
    change (barIota point).val ≫ sourceIso.hom ≫ C.j = specComplexConj ≫ (S.iota point).val ≫ C.j
    rw [← Category.assoc, hPoint, Category.assoc]
  have hEq : (fun point ↦ equiv (C.kappa (pointEquiv.symm
        (qpCompactificationInteriorPoint D (barIota point))))) = equiv ∘ C.inclusion := by
    funext point
    exact congrArg (fun q ↦ equiv (C.kappa q)) (hInc point)
  haveI : IsIso specComplexConj := inferInstanceAs (IsIso specComplexConjIso.hom)
  refine @QPCompactification.mk E M _ _ _ _ new hmNew _ Sbar D C.reduced ?_ C.N embed ?_
    (by dsimp [embed]; infer_instance) C.equationCount
    (MvPolynomial.map (starRingEnd ℂ) ∘ C.equations) C.equationDegrees
    (fun index ↦ (C.equations_homogeneous index).map _) ?_
    (pointEquiv.symm.trans (C.kappa.trans equiv.toEquiv)) ?_ ?_ ?_ ?_ ?_ ?_
  · change IsProjective (C.denseCompactification.obj.p ≫ specComplexConj)
    exact (MorphismProperty.cancel_right_of_respectsIso @IsProjective _ _).mpr C.projective
  · refine (@Scheme.Hom.isOver_iff _ _ (Spec (.of ℂ)) (qpCompactificationOver D) _ embed).mpr ?_
    change (C.embedding ≫ (remarkConjProjectiveIso C.N).inv) ≫
      (projectiveSpace ℂ C.N ↘ Spec (.of ℂ)) = C.denseCompactification.obj.p ≫ specComplexConj
    have hSquare := (remarkConjProjectiveSquare C.N).w
    change (remarkConjProjectiveIso C.N).hom ≫ (projectiveSpace ℂ C.N ↘ Spec (.of ℂ)) =
      (projectiveSpace ℂ C.N ↘ Spec (.of ℂ)) ≫ specComplexConj at hSquare
    have hEmb := (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp C.embeddingOver
    change C.embedding ≫ (projectiveSpace ℂ C.N ↘ Spec (.of ℂ)) = C.denseCompactification.obj.p at hEmb
    calc
      _ = (C.embedding ≫ (remarkConjProjectiveIso C.N).inv) ≫
          ((projectiveSpace ℂ C.N ↘ Spec (.of ℂ)) ≫ specComplexConj) ≫ specComplexConj := by
        simp only [Category.assoc, specComplexConj_comp_self, Category.comp_id]
      _ = _ := by
        rw [← hSquare]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, hEmb]
  · rw [Set.range_comp, ← Ideal.map_span, C.equations_generate]
    ext poly
    rw [Ideal.mem_map_iff_of_surjective _ (remarkConjPolynomial_involutive _).surjective,
      remarkConjEmbedding_ideal]
    exact ⟨fun ⟨q, hq, eq⟩ ↦ by rwa [← eq, remarkConjPolynomial_involutive],
      fun h ↦ ⟨_, h, remarkConjPolynomial_involutive _ _⟩⟩
  · intro point vec hvec hv degree poly hpoly
    obtain ⟨q, rfl⟩ := pointEquiv.surjective point
    rw [show @QPComplexPoint.point D.obj.Xbar (qpCompactificationOver D) (pointEquiv q) = q.point
      from @remarkConjSchemePoint_point C.Xbar_alg C.overComplex q]
    have hEmbed : remarkConjProjectiveMap C.N (embed q.point) = C.embedding q.point := by
      change (embed ≫ (remarkConjProjectiveIso C.N).hom) q.point = _
      simp [embed, Category.assoc]
    have hVec : (remarkConjPiSemilinear _ vec) ≠ 0 :=
      (remarkConjPiSemilinear _).map_ne_zero_iff.mpr hvec
    change Projectivization.mk ℂ vec hvec = (equiv (C.kappa (pointEquiv.symm (pointEquiv q)))).val at hv
    rw [Equiv.symm_apply_apply] at hv
    have hv' : Projectivization.mk ℂ (remarkConjPiSemilinear _ vec) hVec = (C.kappa q).val := by
      calc
        _ = remarkConjProjectivization C.N (Projectivization.mk ℂ vec hvec) :=
          (ContinuousLinearEquiv.mapProjectivization_mk (remarkConjPiSemilinear _) vec hvec).symm
        _ = _ := by
          rw [hv]
          exact remarkConjProjectivization_involutive C.N (C.kappa q).val
    have hIdeal := (remarkConjProjectivePointIdeal (embed q.point)
      (MvPolynomial.map (starRingEnd ℂ) poly)).symm
    rw [remarkConjPolynomial_involutive, hEmbed] at hIdeal
    rw [hIdeal, C.kappa_coordinates q _ hVec hv' degree _ (hpoly.map _)]
    change MvPolynomial.eval (conj ∘ vec) (MvPolynomial.map (starRingEnd ℂ) poly) = 0 ↔ _
    rw [remarkConjPolynomial_eval]
    exact (starRingAut (R := ℂ)).map_eq_zero_iff
  · change IsOpen (Set.range (fun point ↦ equiv (C.kappa (pointEquiv.symm
      (qpCompactificationInteriorPoint D (barIota point))))))
    rw [hEq, Set.range_comp]
    exact equiv.isOpenMap _ C.interior_open
  · change DenseRange (fun point ↦ equiv (C.kappa (pointEquiv.symm
      (qpCompactificationInteriorPoint D (barIota point)))))
    rw [hEq]
    exact equiv.surjective.denseRange.comp C.interior_dense equiv.continuous
  · change Topology.IsEmbedding (fun point ↦ equiv (C.kappa (pointEquiv.symm
      (qpCompactificationInteriorPoint D (barIota point)))))
    rw [hEq]
    exact equiv.isEmbedding.comp C.interior_embedding
  · change @MDifferentiable ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ new _ _ _ _ _ _ _ _ _
      (Subtype.val ∘ fun point ↦ equiv (C.kappa (pointEquiv.symm (qpCompactificationInteriorPoint D (barIota point)))))
    rw [hEq]
    have hOld := (remarkConj_holo (E := E) (F := Fin C.N → ℂ) (cM := cOld)
      (map := C.ambientMap ∘ C.inclusion)).mpr (QPCompactification.interior_holomorphic C)
    have hComp := remarkConj_comp (cM := new) (cN := cOld) hFrom
      (remarkConj_comp (cM := cOld) hOld (remarkConjProjectivization_signed C.N))
    exact (remarkConj_holo (cM := new)).mp hComp
  · intro F B _ _ _ _ _ _ map
    change _ ↔ MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, Fin C.N → ℂ)
      (Subtype.val ∘ (fun point ↦ equiv (C.kappa (pointEquiv.symm
        (qpCompactificationInteriorPoint D (barIota point))))) ∘ map)
    rw [hEq]
    have hProj := remarkConjProjectivization_signed C.N
    have hTest := @remarkConjInteriorAntiTest E M _ _ _ _ cOld hmOld _ S C F B _ _ _ _ _ _ map
    constructor
    · intro h
      have hNew := (remarkConj_holo (cN := new)).mpr h
      have hOld := remarkConj_comp (cN := new) (cP := cOld) hNew hFrom
      exact remarkConj_holo.mp (remarkConj_comp (hTest.mp hOld) hProj)
    · intro h
      have hAnti := remarkConj_comp (remarkConj_holo.mpr h) hProj
      have hInv : remarkConjProjectivization C.N ∘ (Subtype.val ∘ (equiv ∘ C.inclusion) ∘ map) =
          C.ambientMap ∘ C.inclusion ∘ map := funext fun point ↦ remarkConjProjectivization_involutive _ _
      rw [hInv] at hAnti
      have hNew := remarkConj_comp (cN := cOld) (cP := new) (hTest.mpr hAnti) hTo
      exact (remarkConj_holo (cN := new)).mp hNew

end ConjugateCompactification

section ConjugateMonodromy

open TopologicalSpace Set
open scoped ComplexConjugate

def remarkConjOpenScalar (U : Opens ℂ) (hU : MapsTo (conj : ℂ → ℂ) U U) : C(U, U) :=
  ⟨fun point ↦ ⟨conj point.val, hU point.property⟩,
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _⟩

theorem remarkConjOpenScalar_signed (U : Opens ℂ) (hU : MapsTo (conj : ℂ → ℂ) U U) :
    remarkConjSigned (E := ℂ) (F := ℂ) true (remarkConjOpenScalar U hU) := by
  have hLocal : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (Subtype.val : U → ℂ) :=
    isLocalDiffeomorph_subtype_val
  exact remarkConjPostLocal hLocal (remarkConjOpenScalar U hU).continuous <|
    remarkConj_comp (remarkConj_holo.mpr (hLocal.contMDiff.mdifferentiable (by simp)))
      remarkConjScalarSigned

theorem remarkConjDisc_mapsTo (radius : ℝ) :
    MapsTo (conj : ℂ → ℂ) (Metric.ball (0 : ℂ) radius) (Metric.ball (0 : ℂ) radius) := by
  intro point hp
  simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hp

def remarkConjPuncturedOpen (radius : ℝ) : Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) radius \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩

def remarkConjPunctured (radius : ℝ) : C(LocalMonodromyDisc radius, LocalMonodromyDisc radius) :=
  remarkConjOpenScalar (remarkConjPuncturedOpen radius) fun _ hp ↦
    ⟨remarkConjDisc_mapsTo radius hp.1, fun hz ↦ hp.2 (by simpa using hz)⟩

def remarkConjDisc (radius : ℝ) : C(GrowthDiscAt radius, GrowthDiscAt radius) :=
  remarkConjOpenScalar ⟨Metric.ball (0 : ℂ) radius, Metric.isOpen_ball⟩ (remarkConjDisc_mapsTo radius)

theorem remarkConjPunctured_signed (radius : ℝ) :
    @remarkConjSigned ℂ ℂ (LocalMonodromyDisc radius) (LocalMonodromyDisc radius) _ _ _ _ _
      (growthPuncturedDiscChartsAt radius) _ (growthPuncturedDiscChartsAt radius) true
      (remarkConjPunctured radius) :=
  remarkConjOpenScalar_signed (remarkConjPuncturedOpen radius) _

theorem remarkConjDisc_signed (radius : ℝ) :
    @remarkConjSigned ℂ ℂ (GrowthDiscAt radius) (GrowthDiscAt radius) _ _ _ _ _
      (growthDiscChartsAt radius) _ (growthDiscChartsAt radius) true (remarkConjDisc radius) :=
  remarkConjOpenScalar_signed ⟨Metric.ball (0 : ℂ) radius, Metric.isOpen_ball⟩ _

theorem remarkConjMeridianPoint (radius : ℝ) (hr : 0 < radius) :
    remarkConjPunctured radius (localMeridianPoint radius hr) = localMeridianPoint radius hr := by
  apply Subtype.ext
  exact Complex.conj_ofReal _

def remarkConjHalfPlane (radius : ℝ) : C(LocalMonodromyHalfPlane radius, LocalMonodromyHalfPlane radius) :=
  ⟨fun point ↦ ⟨conj point.val, by simpa only [Complex.conj_re] using point.property⟩,
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _⟩

theorem remarkConjHalfPlane_exp (radius : ℝ) (hr : 0 < radius) (z : LocalMonodromyHalfPlane radius) :
    localMonodromyExp radius hr (remarkConjHalfPlane radius z) =
      remarkConjPunctured radius (localMonodromyExp radius hr z) :=
  Subtype.ext (Complex.exp_conj z.val)

def remarkConjPuncturedLift {G : Type*} {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (L : PuncturedDiskLift f) :
    PuncturedDiskLift (f.comp (remarkConjPunctured 1)) where
  toContinuousMap := L.toContinuousMap.comp (remarkConjHalfPlane 1)
  projects := by
    funext point
    exact (congrFun L.projects (remarkConjHalfPlane 1 point)).trans
      (congrArg f (remarkConjHalfPlane_exp 1 zero_lt_one point))

theorem remarkConjHalfPlane_log (radius : ℝ) (hr : 0 < radius) :
    remarkConjHalfPlane radius (localMonodromyLogPoint radius hr) = localMonodromyLogPoint radius hr :=
  Subtype.ext (Complex.conj_ofReal _)

theorem remarkConjHalfPlane_shift {radius : ℝ} (point : LocalMonodromyHalfPlane radius) :
    localMonodromyShift (remarkConjHalfPlane radius (localMonodromyShift point)) =
      remarkConjHalfPlane radius point := by
  apply Subtype.ext
  change conj (point.val + 2 * (Real.pi : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I = conj point.val
  simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem remarkConjLogPoint_exp (radius : ℝ) (hr : 0 < radius) :
    localMonodromyExp radius hr (localMonodromyLogPoint radius hr) = localMeridianPoint radius hr := by
  apply Subtype.ext
  change Complex.exp ((Real.log (radius / 2) : ℝ) : ℂ) = ((radius / 2 : ℝ) : ℂ)
  rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]

theorem remarkConjLocalMonodromy {G : Type*} {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (f : C(LocalMonodromyDisc 1, GrowthQuotient G X))
    (base : {z : X // growthProjection G X z = f (localMeridianPoint 1 zero_lt_one)})
    (reflectedBase : {z : X // growthProjection G X z =
      f.comp (remarkConjPunctured 1) (localMeridianPoint 1 zero_lt_one)})
    (hBase : reflectedBase.val = base.val) :
    localMonodromy hp zero_lt_one (f.comp (remarkConjPunctured 1)) reflectedBase =
      (localMonodromy hp zero_lt_one f base)⁻¹ := by
  let logPoint := localMonodromyLogPoint 1 zero_lt_one
  have hconv := convex_halfSpace_re_lt (Real.log 1)
  letI : ContractibleSpace (LocalMonodromyHalfPlane 1) := hconv.contractibleSpace ⟨logPoint, logPoint.property⟩
  letI : LocallyPathConnectedSpace (LocalMonodromyHalfPlane 1) :=
    (isOpen_lt Complex.continuous_re continuous_const).locallyPathConnectedSpace
  have hStart : growthProjection G X base.val = (f.comp (localMonodromyExp 1 zero_lt_one)) logPoint := by
    rw [ContinuousMap.comp_apply, remarkConjLogPoint_exp]
    exact base.property
  obtain ⟨lift, ⟨hLift, hProj⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (f.comp (localMonodromyExp 1 zero_lt_one)) logPoint base.val hStart
  let L : PuncturedDiskLift f := ⟨lift, hProj⟩
  let Lbar := remarkConjPuncturedLift L
  have hLbar : Lbar.toContinuousMap logPoint = reflectedBase.val := by
    change lift (remarkConjHalfPlane 1 logPoint) = _
    rw [remarkConjHalfPlane_log, hLift, hBase]
  have hShift := (localMonodromy_eq_iff_shift hp zero_lt_one f base lift hProj hLift _).mp rfl
  apply (localMonodromy_eq_iff_shift hp zero_lt_one _ reflectedBase _ Lbar.projects hLbar _).mpr
  intro point
  have hSwap := hShift (remarkConjHalfPlane 1 (localMonodromyShift point))
  rw [remarkConjHalfPlane_shift] at hSwap
  change lift (remarkConjHalfPlane 1 (localMonodromyShift point)) = _ • lift (remarkConjHalfPlane 1 point)
  rw [hSwap, inv_smul_smul]

end ConjugateMonodromy

section ConjugateDiskTransport

open TopologicalSpace Set PaperLib.AlgebraicGeometry
open scoped ComplexConjugate

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hmOld : IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M]
  {cNew : ChartedSpace E M} {hmNew : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ M _ cNew}
  (hTo : @remarkConjSigned E E M M _ _ _ _ _ cOld _ cNew true id)
  (hFrom : @remarkConjSigned E E M M _ _ _ _ _ cNew _ cOld true id)
  {S : @SmoothQuasiProjectiveStructure E M _ _ _ _ cOld hmOld _}
  (Sbar : @SmoothQuasiProjectiveStructure E M _ _ _ _ cNew hmNew _)
  (sourceIso : Sbar.X_alg ≅ (letI := cOld; S.X_alg))
  (hBase : sourceIso.hom ≫ (letI := cOld; S.X_alg ↘ Spec (.of ℂ)) ≫ specComplexConj =
    CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex)
  (hPoint : ∀ point : M, (Sbar.iota point).val ≫ sourceIso.hom =
    specComplexConj ≫ (letI := cOld; (S.iota point).val))

theorem remarkConjPunctured_holomorphic
    (hTo : @remarkConjSigned E E M M _ _ _ _ _ cOld _ cNew true id) (f : LocalMonodromyDisc 1 → M)
    (hf : @IsHolomorphicPuncturedGrowthDisc E M _ _ _ cOld f) :
    @IsHolomorphicPuncturedGrowthDisc E M _ _ _ cNew (f ∘ remarkConjPunctured 1) := by
  letI : ChartedSpace ℂ (LocalMonodromyDisc 1) := growthPuncturedDiscCharts
  have hOld := (remarkConj_holo (cM := growthPuncturedDiscCharts) (cN := cOld)).mpr hf
  have hMid := remarkConj_comp (cN := cOld) (cP := cNew) hOld hTo
  have hNew := remarkConj_comp (cP := cNew) (remarkConjPunctured_signed 1) hMid
  exact (remarkConj_holo (cN := cNew)).mp hNew

abbrev remarkConjCompactHomeo (C : @QPCompactification E M _ _ _ _ cOld hmOld _ S) :
    (letI := cOld; C.analyticSpace) ≃ₜ
      (remarkConjCompactification (cOld := cOld) cNew hmNew hTo hFrom Sbar
        sourceIso hBase hPoint C).analyticSpace :=
  letI := cOld
  remarkConjProjectiveZeroLocusHomeo C.equations C.equationDegrees C.equations_homogeneous

theorem remarkConjCompactHomeo_inclusion
    (C : @QPCompactification E M _ _ _ _ cOld hmOld _ S) (point : M) :
    remarkConjCompactHomeo (cOld := cOld) hTo hFrom Sbar sourceIso hBase hPoint C
        (letI := cOld; C.inclusion point) =
      (remarkConjCompactification (cOld := cOld) cNew hmNew hTo hFrom Sbar
        sourceIso hBase hPoint C).inclusion point := by
  let barPoint := Sbar.iota point
  letI : ChartedSpace E M := cOld
  let D := remarkConjCompactDense cNew hmNew Sbar sourceIso hBase C
  let pointEquiv := remarkConjSchemePointEquiv C.Xbar_alg
  let q : @QPComplexPoint C.Xbar_alg (remarkConjSchemeOver C.Xbar_alg) :=
    qpCompactificationInteriorPoint D barPoint
  have hq : pointEquiv (qpCompactificationInteriorPoint C.denseCompactification (S.iota point)) = q := by
    apply Subtype.ext
    change specComplexConj ≫ (S.iota point).val ≫ C.j = barPoint.val ≫ sourceIso.hom ≫ C.j
    rw [← Category.assoc barPoint.val, hPoint, Category.assoc]
  have h : qpCompactificationInteriorPoint C.denseCompactification (S.iota point) = pointEquiv.symm q :=
    pointEquiv.injective (hq.trans (pointEquiv.apply_symm_apply q).symm)
  exact congrArg (fun p ↦ remarkConjCompactHomeo (cNew := cNew) hTo hFrom Sbar
    sourceIso hBase hPoint C (C.kappa p)) h

theorem remarkConjGrowthDisc_holomorphic {dim : ℕ}
    {A : Set (Projectivization ℂ (Fin (dim + 1) → ℂ))}
    {B : Set (Projectivization ℂ (Fin (dim + 1) → ℂ))}
    (map : A → B) (hMap : ∀ p : A, (map p).val = remarkConjProjectivization dim p.val)
    (disk : GrowthDisc → A)
    (hDisk : letI := growthDiscCharts
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin dim → ℂ) (Subtype.val ∘ disk)) :
    letI := growthDiscCharts
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin dim → ℂ) (Subtype.val ∘ map ∘ disk ∘ remarkConjDisc 1) := by
  letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
  have h := (remarkConj_holo (E := ℂ) (F := Fin dim → ℂ)).mp <|
    remarkConj_comp (remarkConjDisc_signed 1) <|
      remarkConj_comp (remarkConj_holo.mpr hDisk) (remarkConjProjectivization_signed dim)
  convert h using 1
  funext point
  exact hMap (disk (remarkConjDisc 1 point))

theorem remarkConjNoEssential
    (hTo : @remarkConjSigned E E M M _ _ _ _ _ cOld _ cNew true id)
    (hFrom : @remarkConjSigned E E M M _ _ _ _ _ cNew _ cOld true id)
    (Sbar : @SmoothQuasiProjectiveStructure E M _ _ _ _ cNew hmNew _)
    (sourceIso : Sbar.X_alg ≅ (letI := cOld; S.X_alg))
    (hBase : sourceIso.hom ≫ (letI := cOld; S.X_alg ↘ Spec (.of ℂ)) ≫ specComplexConj =
      CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex)
    (hPoint : ∀ point : M, (Sbar.iota point).val ≫ sourceIso.hom =
      specComplexConj ≫ (letI := cOld; (S.iota point).val))
    {f : LocalMonodromyDisc 1 → M}
    (hf : @HasNoEssentialSingularity E M _ _ _ _ cOld hmOld _ S f) :
    @HasNoEssentialSingularity E M _ _ _ _ cNew hmNew _ Sbar (f ∘ remarkConjPunctured 1) := by
  letI : ChartedSpace E M := cOld
  obtain ⟨C, hC, disk, hDisk, hAgree⟩ := hf
  let D := remarkConjCompactification cNew hmNew hTo hFrom Sbar sourceIso hBase hPoint C
  let equiv := remarkConjCompactHomeo hTo hFrom Sbar sourceIso hBase hPoint C
  refine ⟨D, ?_, equiv ∘ disk ∘ remarkConjDisc 1, ?_, ?_⟩
  · haveI : IsIso specComplexConj := inferInstanceAs (IsIso specComplexConjIso.hom)
    change Smooth ((C.Xbar_alg ↘ Spec (.of ℂ)) ≫ specComplexConj)
    letI : Smooth (C.Xbar_alg ↘ Spec (.of ℂ)) := hC
    infer_instance
  · exact remarkConjGrowthDisc_holomorphic equiv (fun _ ↦ rfl) disk hDisk
  · intro point
    change equiv (disk (growthDiscInclusionAt (remarkConjPunctured 1 point))) = _
    rw [hAgree]
    exact remarkConjCompactHomeo_inclusion (cNew := cNew) hTo hFrom Sbar sourceIso hBase hPoint C _

def remarkConjBoundary {R : @SmoothQuasiProjectiveStructure E M _ _ _ _ cNew hmNew _}
    {C : @QPCompactification E M _ _ _ _ cOld hmOld _ S}
    {D : @QPCompactification E M _ _ _ _ cNew hmNew _ R}
    (hTo : @remarkConjSigned E E M M _ _ _ _ _ cOld _ cNew true id)
    (equiv : (letI := cOld; C.analyticSpace) ≃ₜ D.analyticSpace)
    (hInc : ∀ point : M, equiv (letI := cOld; C.inclusion point) = D.inclusion point)
    (hHolo : ∀ f : GrowthDisc → (letI := cOld; C.analyticSpace),
      (letI := cOld; C.IsHolomorphicGrowthDisc f) → D.IsHolomorphicGrowthDisc (equiv ∘ f ∘ remarkConjDisc 1))
    (disk : @AnalyticBoundaryDisk E M _ _ _ _ cOld hmOld _ S C) :
    @AnalyticBoundaryDisk E M _ _ _ _ cNew hmNew _ R D := by
  letI : ChartedSpace E M := cOld
  refine @AnalyticBoundaryDisk.mk E M _ _ _ _ cNew hmNew _ R D
    (equiv ∘ disk.disk ∘ remarkConjDisc 1) (hHolo disk.disk disk.disk_holomorphic)
    (disk.punctured ∘ remarkConjPunctured 1) ?_ ?_ ?_
  · have hOld : @IsHolomorphicPuncturedGrowthDisc E M _ _ _ cOld disk.punctured := by
      unfold IsHolomorphicPuncturedGrowthDisc IsHolomorphicPuncturedGrowthDiscAt
      exact disk.holomorphic
    have hNew := remarkConjPunctured_holomorphic (cOld := cOld) (cNew := cNew) hTo _ hOld
    unfold IsHolomorphicPuncturedGrowthDisc IsHolomorphicPuncturedGrowthDiscAt at hNew
    exact hNew
  · intro point
    exact (hInc _).symm.trans (congrArg equiv (disk.agrees (remarkConjPunctured 1 point)))
  · rintro ⟨point, hpoint⟩
    apply disk.center_outside
    refine ⟨point, equiv.injective ?_⟩
    rw [hInc, hpoint]
    have hzero : remarkConjDisc 1 maximalityDiskCenter = maximalityDiskCenter := Subtype.ext (map_zero (starRingEnd ℂ))
    simp [hzero]

end ConjugateDiskTransport

section ConjugateMaximality

open Set

variable {G X E : Type} [Group G] [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [cOld : ChartedSpace E (GrowthQuotient G X)]
  [hmOld : IsManifold 𝓘(ℂ, E) ⊤ (GrowthQuotient G X)]
  [ConnectedSpace (GrowthQuotient G X)]
  {cNew : ChartedSpace E (GrowthQuotient G X)}
  {hmNew : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ (GrowthQuotient G X) _ cNew}
  {S : @SmoothQuasiProjectiveStructure E (GrowthQuotient G X) _ _ _ _ cOld hmOld _}
  {Sbar : @SmoothQuasiProjectiveStructure E (GrowthQuotient G X) _ _ _ _ cNew hmNew _}
  {C : @QPCompactification E (GrowthQuotient G X) _ _ _ _ cOld hmOld _ S}
  {D : @QPCompactification E (GrowthQuotient G X) _ _ _ _ cNew hmNew _ Sbar}

theorem remarkConjMaximal_of_transport
    (mirror : @AnalyticBoundaryDisk E (GrowthQuotient G X) _ _ _ _ cOld hmOld _ S C →
      @AnalyticBoundaryDisk E (GrowthQuotient G X) _ _ _ _ cNew hmNew _ Sbar D)
    (hMirror : ∀ a, (mirror a).restriction = (letI := cOld; a.restriction.comp (remarkConjPunctured 1)))
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    {point : GrowthQuotient G X} (base : (growthProjection G X) ⁻¹' {point})
    {P : Type} [Group P] (ρ : FundamentalGroup (GrowthQuotient G X) point →* P)
    (hMax : D.IsMaximal ρ) : (letI := cOld; C.IsMaximal ρ) := by
  letI : ChartedSpace E (GrowthQuotient G X) := cOld
  refine (isMaximalForAnalyticInclusion_deck_iff C hp ρ base).mpr fun disk e ↦ ?_
  let other : (growthProjection G X) ⁻¹'
      {(letI := cNew; (mirror disk).restriction (localMeridianPoint 1 zero_lt_one))} :=
    ⟨e.val, by rw [hMirror, ContinuousMap.comp_apply, remarkConjMeridianPoint]; exact e.property⟩
  have h := letI := cNew; (isMaximalForAnalyticInclusion_deck_iff D hp ρ base).mp hMax (mirror disk) other
  have hMonod (f : C(LocalMonodromyDisc 1, GrowthQuotient G X))
      (hf : f = disk.restriction.comp (remarkConjPunctured 1))
      (b : (growthProjection G X) ⁻¹' {f (localMeridianPoint 1 zero_lt_one)}) (hb : b.val = e.val) :
      localMonodromy hp zero_lt_one f b = (localMonodromy hp zero_lt_one disk.restriction e)⁻¹ := by
    subst f
    exact remarkConjLocalMonodromy hp _ e b hb
  rw [hMonod _ (hMirror disk) other rfl, map_inv, inv_ne_one] at h
  exact h

end ConjugateMaximality

section ConjugateDiskEnergy

open Set MeasureTheory
open scoped ComplexConjugate

def remarkDiskReflection (useShift : Bool) (point : ℂ) : ℂ :=
  conj point + if useShift then ⟨0, 2 * Real.pi⟩ else 0

theorem remarkDiskReflection_re (useShift : Bool) (point : ℂ) :
    (remarkDiskReflection useShift point).re = point.re := by
  cases useShift <;> simp [remarkDiskReflection]

theorem remarkDiskReflection_im (point : ℂ) :
    (remarkDiskReflection true point).im = 2 * Real.pi - point.im := by
  simp [remarkDiskReflection, sub_eq_neg_add]

theorem remarkDiskReflection_involutive (useShift : Bool) :
    Function.Involutive (remarkDiskReflection useShift) := by
  intro point
  apply Complex.ext
  · simp only [remarkDiskReflection_re]
  · cases useShift
    · simp [remarkDiskReflection]
    · simp [remarkDiskReflection_im]

def remarkDiskReflection_diffeomorph (useShift : Bool) :
    Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
  let inv := remarkDiskReflection_involutive useShift
  let smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (remarkDiskReflection useShift) :=
    contMDiff_iff_contDiff.mpr (Complex.conjCLE.contDiff.add contDiff_const)
  ⟨⟨_, _, inv, inv⟩, smooth, smooth⟩

theorem remarkDiskReflection_metric (useShift : Bool) (point left right : ℂ) :
    @inner ℝ ℂ _ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (remarkDiskReflection useShift) point left)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (remarkDiskReflection useShift) point right) =
      @inner ℝ ℂ _ left right := by
  have hderiv : fderiv ℝ (remarkDiskReflection useShift) point =
      Complex.conjCLE.toContinuousLinearMap := by
    unfold remarkDiskReflection
    rw [fderiv_add_const]
    exact Complex.conjCLE.fderiv
  rw [mfderiv_eq_fderiv, hderiv]
  exact Complex.conjLIE.inner_map_map left right

def remarkDiskMirror (point : diskHalfCylinder 1) : diskHalfCylinder 1 :=
  ⟨remarkDiskReflection false point.val, by
    simpa only [diskHalfCylinder, Set.mem_setOf_eq, remarkDiskReflection_re] using point.property⟩

theorem remarkDiskMirror_involutive : Function.Involutive remarkDiskMirror :=
  fun point ↦ Subtype.ext (remarkDiskReflection_involutive false point.val)

theorem remarkDiskMirror_shift (point : diskHalfCylinder 1) :
    diskAngularShift 1 (remarkDiskMirror (diskAngularShift 1 point)) = remarkDiskMirror point := by
  apply Subtype.ext
  apply Complex.ext <;> simp [remarkDiskMirror, remarkDiskReflection, diskAngularShift] <;> ring

def remarkDiskSectionMirror {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} (s : DiskSection 1 I) :
    DiskSection 1 I⁻¹ :=
  ⟨s.toFun ∘ remarkDiskMirror, fun point ↦ by
    have hs := s.equivariant (remarkDiskMirror (diskAngularShift 1 point))
    rw [remarkDiskMirror_shift] at hs
    change s.toFun (remarkDiskMirror (diskAngularShift 1 point)) =
      I⁻¹ (s.toFun (remarkDiskMirror point))
    rw [hs, IsometryEquiv.inv_apply_self]⟩

theorem remarkDiskReflection_image (r r₀ : ℝ) :
    remarkDiskReflection true '' diskAnnulusRect r r₀ = diskAnnulusRect r r₀ := by
  have hmem (point : ℂ) : remarkDiskReflection true point ∈ diskAnnulusRect r r₀ ↔
      point ∈ diskAnnulusRect r r₀ := by
    simp only [diskAnnulusRect, diskCylinderRect, Set.mem_setOf_eq, remarkDiskReflection_re,
      remarkDiskReflection_im, Set.mem_Ioo]
    constructor <;> rintro ⟨ht, hlow, hhigh⟩ <;> exact ⟨ht, by linarith, by linarith⟩
  ext point
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hmem w).mpr hw
  · intro hp
    exact ⟨remarkDiskReflection true point, (hmem point).mpr hp,
      remarkDiskReflection_involutive true point⟩

theorem remarkDiskSectionMirror_energy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient) :
    ∃ ht : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (remarkDiskSectionMirror s).ambient,
      ∀ (r r₀ : ℝ), 0 < r → r < r₀ → r₀ ≤ 1 →
        ksEnergy 𝓘(ℝ, ℂ) ht (diskAnnulusRect r r₀) =
          ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r r₀) := by
  classical
  let U := diskHalfCylinder 1
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have href : MapsTo (remarkDiskReflection true) U U := fun point hp ↦ by
    simpa only [U, diskHalfCylinder, Set.mem_setOf_eq, remarkDiskReflection_re] using hp
  letI : Nonempty Z := ⟨s.ambient 0⟩
  obtain ⟨hcomp, hecomp⟩ := shellCrossing_ksEnergy_localDiffeomorph hs hU href rfl
    (fun point _ v w ↦ remarkDiskReflection_metric true point v w)
    (fun point _ ↦ isLocalDiffeomorphAt_of_eqOn
      (Φ := (remarkDiskReflection_diffeomorph true).toPartialDiffeomorph)
      (show point ∈ (Set.univ : Set ℂ) from Set.mem_univ point) (fun _ _ ↦ rfl))
  obtain ⟨hiso, heiso⟩ := ksPullbackTensor_comp_target_isometry 𝓘(ℝ, ℂ) hcomp I⁻¹
  have hagree : EqOn ((⇑(I⁻¹)) ∘ (s.ambient ∘ remarkDiskReflection true))
      (remarkDiskSectionMirror s).ambient U := by
    intro point hp
    change point ∈ diskHalfCylinder 1 at hp
    have hp' : remarkDiskReflection true point ∈ diskHalfCylinder 1 := href hp
    simp only [Function.comp_apply, DiskSection.ambient, dite_eq_left hp, dite_eq_left hp']
    have hval : (⟨remarkDiskReflection true point, hp'⟩ : diskHalfCylinder 1) =
        diskAngularShift 1 (remarkDiskMirror ⟨point, hp⟩) := by
      apply Subtype.ext
      simp [remarkDiskMirror, remarkDiskReflection, diskAngularShift]
    rw [hval, s.equivariant]
    exact IsometryEquiv.inv_apply_self _ _
  obtain ⟨ht, het⟩ := ksPullbackTensor_restrict_open 𝓘(ℝ, ℂ) hiso hU Subset.rfl hagree
  refine ⟨ht, fun r r₀ hr hrr₀ hr₀ ↦ ?_⟩
  have hrect : IsOpen (diskAnnulusRect r r₀) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hsub : diskAnnulusRect r r₀ ⊆ U := by
    intro point hp
    exact (Real.log_le_log (by norm_num) (one_div_le_one_div_of_le (hr.trans hrr₀) hr₀)).trans_lt hp.1.1
  have hAE := ae_mono (Measure.restrict_mono_set (riemannianVolume 𝓘(ℝ, ℂ) ℂ) hsub)
  calc
    _ = ksEnergy 𝓘(ℝ, ℂ) hcomp (diskAnnulusRect r r₀) := by
      unfold ksEnergy ksEnergyDensity
      apply lintegral_congr_ae
      filter_upwards [het.filter_mono hAE, heiso.filter_mono hAE] with point hpoint hpoint'
      rw [hpoint, hpoint']
    _ = ksEnergy 𝓘(ℝ, ℂ) hs (remarkDiskReflection true '' diskAnnulusRect r r₀) :=
      (hecomp _ hrect.measurableSet hsub
        (remarkDiskReflection_involutive true).injective.injOn).2
    _ = _ := by rw [remarkDiskReflection_image]

/-- In logarithmic coordinates complex conjugation reflects the angle, taking
 the holonomy to its inverse and preserving the annular KS energy. -/
theorem diskSection_reflection_logarithmic_growth {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (s : DiskSection 1 I) :
    ∃ t : DiskSection 1 I⁻¹,
      (∀ (w : diskHalfCylinder 1) (v : diskHalfCylinder 1),
        v.val = star w.val → t.toFun w = s.toFun v) ∧
      Metric.translationLength I⁻¹ = Metric.translationLength I ∧
      (t.HasLogarithmicEnergyGrowth ↔ s.HasLogarithmicEnergyGrowth) ∧
      ∀ (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient),
        ∃ ht : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) t.ambient,
          ∀ (r r₀ : ℝ), 0 < r → r < r₀ → r₀ ≤ 1 →
            ksEnergy 𝓘(ℝ, ℂ) ht (diskAnnulusRect r r₀) =
              ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r r₀) := by
  let t := remarkDiskSectionMirror s
  refine ⟨t, ?_, Metric.translationLength_inv I, ?_, remarkDiskSectionMirror_energy s⟩
  · intro w v hv
    exact congrArg s.toFun (Subtype.ext (by simpa [remarkDiskMirror, remarkDiskReflection] using hv.symm))
  · have hmirror : remarkDiskSectionMirror t = s := by
      cases s
      simp only [t, remarkDiskSectionMirror, Function.comp_def]
      congr 1
      exact funext fun point ↦ congrArg _ (remarkDiskMirror_involutive point)
    have transfer {J : Z ≃ᵢ Z} (q : DiskSection 1 J) :
        q.HasLogarithmicEnergyGrowth → (remarkDiskSectionMirror q).HasLogarithmicEnergyGrowth := by
      intro h
      obtain ⟨he, C, hC⟩ := q.hasLogarithmicEnergyGrowth_iff.mp h
      obtain ⟨he', hEq⟩ := remarkDiskSectionMirror_energy q he
      refine (DiskSection.hasLogarithmicEnergyGrowth_iff _).mpr ⟨he', C, fun r r₀ hr hrr₀ hr₀ ↦ ?_⟩
      rw [hEq r r₀ hr hrr₀ (hr₀.trans (by norm_num)), circleEnergy_eq_of_translationLength_eq _ _
        (Metric.translationLength_inv J)]
      exact hC r r₀ hr hrr₀ hr₀
    exact ⟨fun h ↦ hmirror ▸ transfer t h, transfer s⟩

end ConjugateDiskEnergy

section ConjugateGrowth

open Set
open scoped ComplexConjugate

theorem remarkConjDiskSection_growth_congr {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {I J : Z ≃ᵢ Z} (h : I = J)
    (s : DiskSection 1 I) (t : DiskSection 1 J) (heq : s.toFun = t.toFun) :
    s.HasLogarithmicEnergyGrowth ↔ t.HasLogarithmicEnergyGrowth := by
  subst J
  cases s
  cases t
  cases heq
  rfl

theorem remarkConjPullbackGrowth {G Z : Type*} {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (hp : IsQuotientCoveringMap (growthProjection G X) G) (ρ : G →* (Z ≃ᵢ Z))
    {u : X → Z} (hu : IsRhoEquivariant ρ u)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (L : PuncturedDiskLift f) :
    ((remarkConjPuncturedLift L).pullbackSection hp ρ hu).HasLogarithmicEnergyGrowth ↔
      (L.pullbackSection hp ρ hu).HasLogarithmicEnergyGrowth := by
  have hBase : (remarkConjPuncturedLift L).baseLift.val = L.baseLift.val := by
    change L.toContinuousMap (remarkConjHalfPlane 1 (localMonodromyLogPoint 1 zero_lt_one)) =
      L.toContinuousMap (localMonodromyLogPoint 1 zero_lt_one)
    rw [remarkConjHalfPlane_log]
  have hMono := remarkConjLocalMonodromy hp f L.baseLift (remarkConjPuncturedLift L).baseLift hBase
  have hIsom : ρ (localMonodromy hp zero_lt_one _ (remarkConjPuncturedLift L).baseLift) =
      (ρ (localMonodromy hp zero_lt_one f L.baseLift))⁻¹ := by rw [hMono, map_inv]
  obtain ⟨t, ht, -, hGrowth, -⟩ := diskSection_reflection_logarithmic_growth (L.pullbackSection hp ρ hu)
  refine (remarkConjDiskSection_growth_congr hIsom _ t ?_).trans hGrowth
  funext point
  have hLog : growthDiskLogCoordinate (remarkDiskMirror point) =
      remarkConjHalfPlane 1 (growthDiskLogCoordinate point) := by
    apply Subtype.ext
    apply Complex.ext <;> simp [growthDiskLogCoordinate, remarkDiskMirror, remarkDiskReflection,
      remarkConjHalfPlane]
  rw [ht point (remarkDiskMirror point) (by simp [remarkDiskMirror, remarkDiskReflection])]
  change u (L.toContinuousMap (remarkConjHalfPlane 1 (growthDiskLogCoordinate point))) =
    u (L.toContinuousMap (growthDiskLogCoordinate (remarkDiskMirror point)))
  rw [hLog]

end ConjugateGrowth

set_option maxHeartbeats 2500000 in
/-- The conjugate source uses the same contractible covering space, properly
 discontinuous deck action, projection, and complex model dimension. The algebraic
 model and compactification are conjugated over `Spec ℂ`; the orbit atlas is
 formed upstairs using the conjugate charts. -/
theorem conjugate_source_maximality_and_growth {G E X Z : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [ContractibleSpace X] [MulAction G X] [ProperlyDiscontinuousSMul G X]
    [ContinuousConstSMul G X] [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (C : QPCompactification S) (x : X)
    (ρ : FundamentalGroup (GrowthQuotient G X) (growthProjection G X x) →* (Z ≃ᵢ Z))
    (hs : HasSemisimpleLocalMonodromies
      (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G)) ⟨x, rfl⟩ ρ S) :
    let hp : IsQuotientCoveringMap (growthProjection G X) G :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    let e : (growthProjection G X) ⁻¹' {growthProjection G X x} := ⟨x, rfl⟩
    let Max := C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient G X) (growthProjection G X x)))
    let OldGrowth := fun (u : X → Z) (hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u) =>
      IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρ S hs hu
    let XbarAlg := PaperLib.AlgebraicGeometry.complexConjugateScheme C.Xbar_alg
    let XAlg := PaperLib.AlgebraicGeometry.complexConjugateScheme S.X_alg
    let oldPoint : GrowthQuotient G X → QPComplexPoint XAlg := fun y => (S.iota y).conjugate
    let c := conjugateComplexStructure E X
    let hm := c.isManifold
    let hc := conjugate_deck_action (G := G) (E := E) (X := X)
    letI : ChartedSpace E X := c.chartedSpace
    letI : IsManifold 𝓘(ℂ, E) ⊤ X := hm
    letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X := hc
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection G X) ∧
    ∃ (Sbar : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
      (Cbar : QPCompactification Sbar)
      (j : Sbar.X_alg ≅ XAlg)
      (_k : Cbar.Xbar_alg ≅ XbarAlg),
      (∀ y, (Sbar.iota y).val ≫ j.hom = (oldPoint y).val) ∧
      (Cbar.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient G X) (growthProjection G X x))) ↔ Max) ∧
      ∃ hsbar : HasSemisimpleLocalMonodromies hp e ρ Sbar,
        ∀ (u : X → Z) (hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u),
          IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρ Sbar hsbar hu ↔ OldGrowth u hu := by
  intro hp e Max OldGrowth XbarAlg XAlg oldPoint conj hm hc
  let Q := GrowthQuotient G X
  let oldUp : ChartedSpace E X := inferInstance
  let oldDown : ChartedSpace E Q := inferInstance
  let oldManifold : IsManifold 𝓘(ℂ, E) ⊤ Q := inferInstance
  let oldScheme := S.X_alg
  let oldBase := S.X_alg ↘ Spec (.of ℂ)
  let oldIota := S.iota
  let oldInclusion := C.inclusion
  let modelIso := remarkConjSchemeIso S.X_alg
  let compactIso := remarkConjSchemeIso C.Xbar_alg
  have hModelIso (point : Q) := remarkConjSchemePoint_comp_iso S.X_alg (S.iota point)
  let p : X → Q := growthProjection G X
  have hOld : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p := TauCeti.isLocalDiffeomorph_quotientMk
  have hOldSigned := (remarkConj_holo (E := E) (F := E)).mpr (hOld.contMDiff.mdifferentiable (by simp))
  have hUpTo := (remarkConj_anti (E := E) (cM := oldUp) (cN := conj.chartedSpace)).mpr
    conj.isAntiholomorphic_id
  have hUpFrom := remarkConj_inverseId conj
  let newUp := conj.chartedSpace
  letI : ChartedSpace E X := newUp
  letI : IsManifold 𝓘(ℂ, E) ⊤ X := hm
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X := hc
  let newDown : ChartedSpace E Q := MulAction.instChartedSpaceQuotient
  let newManifold : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) ⊤ Q _ newDown :=
    TauCeti.instIsManifoldQuotient
  have hNew := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ⊤) (G := G) (M := X)
  refine ⟨hNew, ?_⟩
  have hNewSigned := (remarkConj_holo (cM := newUp) (cN := newDown)).mpr
    (hNew.contMDiff.mdifferentiable (by simp))
  have hTo : @remarkConjSigned E E Q Q _ _ _ _ _ oldDown _ newDown true id :=
    remarkConjPreLocal (cM := oldUp) (cN := oldDown) (cP := newDown) hOld Quotient.mk_surjective
      (remarkConj_comp (cM := oldUp) (cN := newUp) (cP := newDown) hUpTo hNewSigned)
  have hFrom : @remarkConjSigned E E Q Q _ _ _ _ _ newDown _ oldDown true id :=
    remarkConjPreLocal (cM := newUp) (cN := newDown) (cP := oldDown) hNew Quotient.mk_surjective
      (remarkConj_comp (cM := newUp) (cN := oldUp) (cP := oldDown) hUpFrom hOldSigned)
  letI : ChartedSpace E Q := newDown
  letI : IsManifold 𝓘(ℂ, E) ⊤ Q := newManifold
  let Sbar := remarkConjQP (cOld := oldDown) (hmOld := oldManifold) S newDown newManifold hTo hFrom
  let sourceIso : Sbar.X_alg ≅ oldScheme := Iso.refl _
  have hBase : sourceIso.hom ≫ oldBase ≫ PaperLib.AlgebraicGeometry.specComplexConj =
      CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex := Category.id_comp _
  have hPoint (point : Q) : (Sbar.iota point).val ≫ sourceIso.hom =
      PaperLib.AlgebraicGeometry.specComplexConj ≫ (oldIota point).val := Category.comp_id _
  let Cbar := remarkConjCompactification (cOld := oldDown) (hmOld := oldManifold)
    newDown newManifold hTo hFrom Sbar sourceIso hBase hPoint C
  refine ⟨Sbar, Cbar, modelIso, compactIso, hModelIso, ?_, ?_⟩
  · let equiv := remarkConjCompactHomeo (cOld := oldDown) (cNew := newDown)
      hTo hFrom Sbar sourceIso hBase hPoint C
    have hInc := remarkConjCompactHomeo_inclusion (cOld := oldDown) (cNew := newDown)
      hTo hFrom Sbar sourceIso hBase hPoint C
    have hIncInv (point : Q) : equiv.symm (Cbar.inclusion point) = oldInclusion point :=
      (congrArg equiv.symm (hInc point).symm).trans (equiv.symm_apply_apply _)
    let forth := remarkConjBoundary (cOld := oldDown) (cNew := newDown) (C := C) (D := Cbar)
      hTo equiv hInc (fun disk h ↦
      remarkConjGrowthDisc_holomorphic equiv (fun _ ↦ rfl) disk h)
    let back := remarkConjBoundary (cOld := newDown) (cNew := oldDown) (C := Cbar) (D := C)
      hFrom equiv.symm hIncInv (fun disk h ↦
      remarkConjGrowthDisc_holomorphic equiv.symm (fun _ ↦ rfl) disk h)
    exact ⟨remarkConjMaximal_of_transport (cOld := oldDown) (cNew := newDown) forth (fun _ ↦ rfl) hp e _,
      remarkConjMaximal_of_transport (cOld := newDown) (cNew := oldDown) back (fun _ ↦ rfl) hp e _⟩
  · let oppositeIso : oldScheme ≅ Sbar.X_alg := sourceIso.symm
    have hBaseInv : oppositeIso.hom ≫ CategoryTheory.over Sbar.X_alg (Spec (.of ℂ)) Sbar.overComplex ≫
        PaperLib.AlgebraicGeometry.specComplexConj = oldBase := by
      change (𝟙 _) ≫ (oldBase ≫ PaperLib.AlgebraicGeometry.specComplexConj) ≫
        PaperLib.AlgebraicGeometry.specComplexConj = _
      simp [Category.assoc, PaperLib.AlgebraicGeometry.specComplexConj_comp_self]
    have hPointInv (point : Q) : (oldIota point).val ≫ oppositeIso.hom =
        PaperLib.AlgebraicGeometry.specComplexConj ≫ (Sbar.iota point).val := by
      change (oldIota point).val ≫ (𝟙 _) =
        PaperLib.AlgebraicGeometry.specComplexConj ≫ PaperLib.AlgebraicGeometry.specComplexConj ≫
          (oldIota point).val
      simp [← Category.assoc, PaperLib.AlgebraicGeometry.specComplexConj_comp_self]
    have hsbar : HasSemisimpleLocalMonodromies hp e ρ Sbar := by
      intro f hHol hExt base
      have hExt' := remarkConjNoEssential (cOld := newDown) (cNew := oldDown)
        hFrom hTo S oppositeIso hBaseInv hPointInv hExt
      let f' := f.comp (remarkConjPunctured 1)
      let base' : (growthProjection G X) ⁻¹' {f' (localMeridianPoint 1 zero_lt_one)} :=
        ⟨base.val, by
          change growthProjection G X base.val = f' (localMeridianPoint 1 zero_lt_one)
          simpa only [f', ContinuousMap.comp_apply, remarkConjMeridianPoint] using base.property⟩
      have hSem := hs f'
        (remarkConjPunctured_holomorphic (cOld := newDown) (cNew := oldDown) hFrom f hHol) hExt' base'
      rw [remarkConjLocalMonodromy hp f base base' rfl, map_inv,
        Metric.isSemisimple_def, Metric.minSet_inv] at hSem
      exact hSem
    refine ⟨hsbar, fun u hu ↦ ?_⟩
    constructor
    · intro h f hHol hExt lift
      have hExt' := remarkConjNoEssential (cOld := oldDown) (cNew := newDown)
        hTo hFrom Sbar sourceIso hBase hPoint hExt
      exact (remarkConjPullbackGrowth hp _ hu lift).mp
        (h (f.comp (remarkConjPunctured 1))
          (remarkConjPunctured_holomorphic (cOld := oldDown) (cNew := newDown) hTo f hHol)
          hExt' (remarkConjPuncturedLift lift))
    · intro h f hHol hExt lift
      have hExt' := remarkConjNoEssential (cOld := newDown) (cNew := oldDown)
        hFrom hTo S oppositeIso hBaseInv hPointInv hExt
      exact (remarkConjPullbackGrowth hp _ hu lift).mp
        (h (f.comp (remarkConjPunctured 1))
          (remarkConjPunctured_holomorphic (cOld := newDown) (cNew := oldDown) hFrom f hHol)
          hExt' (remarkConjPuncturedLift lift))
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nremark_d6dc6eb3c7_884883a3"
  let nodes := parse "AwmState"
  let stamps := parse "AwmBuild"
  -- The module's own constants, and the index of the module that holds them: imported, the
  -- module's; at the end of its own source (`inline`), none, as Lean has for whatever the
  -- file being elaborated declares.
  let _ := modName
  let ownIdx : Option ModuleIdx := Option.none
  let ownNames : Array Name := env.constants.map₂.toList.toArray.map (·.1)
  let moduleNames := env.header.moduleNames
  -- Everything a constant refers to, a theorem's proof included: the compiled module holds it.
  let refsOf : ConstantInfo → Array Name := fun ci =>
    let base := ci.type.getUsedConstants
    let more : Array Name :=
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else if let .thmInfo tv := ci then tv.value.getUsedConstants
      else if let .inductInfo iv := ci then iv.ctors.toArray ++ iv.all.toArray
      else if let .ctorInfo cv := ci then #[cv.induct]
      else if let .recInfo rv := ci then rv.all.toArray
        ++ (rv.rules.toArray.map (fun r => r.rhs.getUsedConstants.push r.ctor)).flatten
      else #[]
    base ++ more
  -- A theorem Lean made up for another declaration (an equation lemma, a matcher's, a
  -- `simp` auxiliary, a proof it abstracted out of a definition) is no declaration of the
  -- text: it is written wherever it is first needed, so which module holds it depends on
  -- what that module imports, and Lean lets several modules hold the same one (only while
  -- they state the same: one kept from a declaration's earlier body is refused beside the
  -- new one, see below and `STALE_AXIOMS_QUERY`). It has no
  -- place in the source and its name extends the declaration's; it stands for that
  -- declaration here.
  let baseOf : Name → Option Name := fun c => Id.run do
    for start in [c, privateToUserName c] do
      let mut p := start.getPrefix
      for _ in [0:64] do
        if p.isAnonymous then break
        if env.contains p then return Option.some p
        p := p.getPrefix
    return Option.none
  let isAux : Name → CommandElabM Bool := fun c => do
    if !((env.find? c).any (fun ci => ci matches .thmInfo _)) then return false
    if (← findDeclarationRanges? c).isSome then return false
    return (baseOf c).isSome
  -- An interface twin (`name.mcInterface`) is how `name` was read off its signature: a proof
  -- Lean abstracted out of that signature is written under the twin, and `name`'s type cites
  -- it, so a proof restating that type refers to it (2026-11-29, project 28). It is `name`'s.
  let written : Name → CommandElabM Name := fun c => do
    let mut r := c
    for _ in [0:8] do
      if let .str p "mcInterface" := r then
        r := p
        continue
      if !(← isAux r) then break
      r := (baseOf r).getD r
    return r
  let mut decls : Array (Name × ConstantInfo) := #[]
  -- Of `decls`, those Lean made up for a declaration and wrote no source for (a `match`'s
  -- auxiliary definition, a recursor): their names depend on what the environment already
  -- held, so two builds of one text on different imports may name them differently
  -- (2026-12-21, project 48: `….match_1_1` on every earlier node, `….match_1_3` on the
  -- nodes the text names). Reported apart; no fingerprint covers the list.
  let mut generated : NameSet := {}
  let mut openData : NameSet := {}
  let mut ownRefs : Array (Name × Array Name) := #[]
  let mut seen : NameSet := {}
  let mut used : Array (Name × Name) := #[]
  -- Of each own constant naming `sorryAx`: the declaration it stands for, whether the `sorry`
  -- is in that declaration's own type, and whether it is synthetic (`sorryAx _ true`, Lean's
  -- mark for a term it failed to elaborate). Only words the refusal; `sorried` is the verdict.
  let mut sorryParts : Array (Name × Bool × Bool) := #[]
  for (c, ci) in ownNames.filterMap (fun c => (env.find? c).map (fun ci => (c, ci))) do
    -- the module's stamp is the build's, not the text's
    if stamps.isPrefixOf c then continue
    -- nor are the twins the interface commands elaborate to read a type off
    if (`McInterface).isPrefixOf c then continue
    if let .str _ "mcInterface" := c then continue
    let mut owner := c
    if ← isAux c then
      -- A proof Lean took out of one of this module's declarations is part of it: what the
      -- proof refers to, the declaration does (2026-11-25, project 9: a definition used an
      -- earlier node's theorem only inside such a proof, and the node was not imported).
      owner ← written c
      if owner == c then continue
    else
      decls := decls.push (c, ci)
      if (← findDeclarationRanges? c).isNone && (baseOf c).isSome then
        generated := generated.insert c
      if let .axiomInfo _ := ci then
        if !(← liftTermElabM (Meta.isProp ci.type)) then
          openData := openData.insert c
    -- One Lean made up here for a declaration of another module (an equation lemma a proof
    -- here unfolded it by) states that declaration as it was when this module was built, and
    -- whatever imports this module reads it so. So what it refers to, this module rests on,
    -- the declaration itself above all, though no term of this module names either: a
    -- definitional unfolding leaves no trace in a proof (2026-12-18, project 48:
    -- `SymSurface.kappaM.eq_1`, kept from the definition's earlier body by a close that
    -- did not move when it was redrafted, and refused beside a module built on the new
    -- one). It is no declaration of this module, so nothing else here counts it.
    if owner == c || env.getModuleIdxFor? owner == ownIdx then
      ownRefs := ownRefs.push (owner, refsOf ci)
      if (refsOf ci).contains ``sorryAx then
        let val? : Option Expr :=
          if let .defnInfo dv := ci then Option.some dv.value
          else if let .opaqueInfo ov := ci then Option.some ov.value
          else if let .thmInfo tv := ci then Option.some tv.value
          else Option.none
        sorryParts := sorryParts.push (owner, owner == c && ci.type.hasSorry,
          ci.type.hasSyntheticSorry || val?.any (·.hasSyntheticSorry))
    for r0 in refsOf ci do
      let r ← written r0
      if seen.contains r then continue
      seen := seen.insert r
      if let Option.some j := env.getModuleIdxFor? r then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          used := used.push (moduleNames[j.toNat]!, r)
  -- A made-up theorem a term refers to counts by what it states, not by its name: Lean
  -- shares one abstracted proof among every declaration of a module that needs the same
  -- fact, under the name of whichever came first, so the name says what else the module
  -- holds (2026-11-25, project 3: a definition's term named a proof of the line above it in
  -- the draft and one of a helper the close added). Every term hashed below refers only to
  -- the constants listed here.
  let mut auxKeys : Std.HashMap Name UInt64 := {}
  let mut looked : NameSet := {}
  for (_, rs) in ownRefs ++ (used.filterMap fun (_, r) => (env.find? r).map ((r, refsOf ·))) do
    for r in rs do
      if looked.contains r then continue
      looked := looked.insert r
      if ← isAux r then
        if let Option.some ci := env.find? r then
          auxKeys := auxKeys.insert r (mixHash 13 (hash ci.type))
  let binfo : BinderInfo → UInt64 := fun bi =>
    if bi matches .default then 1 else if bi matches .implicit then 2
    else if bi matches .strictImplicit then 3 else 4
  let kids : Expr → List Expr := fun e =>
    if let .app f a := e then [f, a] else if let .lam _ t b _ := e then [t, b]
    else if let .forallE _ t b _ := e then [t, b]
    else if let .letE _ t v b _ := e then [t, v, b] else if let .mdata _ b := e then [b]
    else if let .proj _ _ b := e then [b] else []
  -- A binder Lean named itself (`[Fintype n]`) has a name made from where the text stood,
  -- another one in every text: only the name as written is the declaration's.
  let bname : Name → UInt64 := fun n => hash n.eraseMacroScopes
  let node : Expr → List UInt64 → UInt64 := fun x hs =>
    let sub := hs.foldl mixHash 31
    if let .bvar i := x then mixHash 1 (hash i)
    else if let .fvar f := x then mixHash 2 (hash f.name)
    else if let .mvar m := x then mixHash 3 (hash m.name)
    else if let .sort l := x then mixHash 4 (hash l)
    else if let .const n ls := x then mixHash 5 (mixHash ((auxKeys.get? n).getD (hash n)) (hash ls))
    else if x matches .app .. then mixHash 6 sub
    else if let .lam n _ _ bi := x then mixHash 7 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .forallE n _ _ bi := x then mixHash 8 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .letE n _ _ _ nd := x then mixHash 9 (mixHash (bname n) (mixHash (hash nd) sub))
    else if let .lit l := x then mixHash 10 (hash l)
    else if x matches .mdata .. then sub
    else if let .proj s i _ := x then mixHash 12 (mixHash (hash s) (mixHash (hash i) sub))
    else sub   -- unreachable: every constructor of `Expr` is above
  let _strictBEq : BEq Expr := ⟨Expr.equal⟩
  let strict : Expr → StateM (Std.HashMap Expr UInt64) (Option UInt64) := fun e => do
    let mut stack : List (Expr × Bool) := [(e, false)]
    for _ in [0:4000000] do
      if let (x, ready) :: rest := stack then
        stack := rest
        let memo ← get
        if memo.contains x then continue
        let ks := kids x
        if !ready && !ks.isEmpty then
          stack := (ks.map (·, false)) ++ ((x, true) :: stack)
        else
          let hs := ks.filterMap memo.get?
          if hs.length != ks.length then return Option.none
          modify (·.insert x (node x hs))
      else
        break
    if !stack.isEmpty then return Option.none
    return (← get).get? e
  let constHash : Name → ConstantInfo → StateM (Std.HashMap Expr UInt64) (Option UInt64) :=
    fun c ci => do
      let ty? ← strict ci.type
      if ty?.isNone then return Option.none
      let base := mixHash (hash c) (mixHash (ty?.getD 0) (hash ci.levelParams))
      let mut kindPart : UInt64 := 28           -- `.quotInfo`
      if let .defnInfo dv := ci then
        let v? ← strict dv.value
        if v?.isNone then return Option.none
        kindPart := mixHash 21 (mixHash (v?.getD 0) (hash (dv.safety == .safe, dv.safety == .unsafe)))
      else if let .opaqueInfo ov := ci then
        let v? ← strict ov.value
        if v?.isNone then return Option.none
        kindPart := mixHash 22 (mixHash (v?.getD 0) (hash ov.isUnsafe))
      -- proved or assumed: the same to whoever uses it
      else if ci matches .thmInfo _ then
        kindPart := 23
      else if let .axiomInfo av := ci then
        kindPart := if av.isUnsafe then 24 else 23
      else if let .inductInfo iv := ci then
        kindPart := mixHash 25 (mixHash (hash (iv.numParams, iv.numIndices,
            iv.isRec, iv.isUnsafe, iv.numNested)) (mixHash (hash iv.ctors) (hash iv.all)))
      else if let .ctorInfo cv := ci then
        kindPart := mixHash 26 (hash (cv.induct, cv.cidx, cv.numParams, cv.numFields))
      else if let .recInfo rv := ci then
        kindPart := mixHash 27 (hash (rv.numParams, rv.numIndices, rv.numMotives,
            rv.numMinors, rv.k))
      return Option.some (mixHash base kindPart)
  let show_ : Option UInt64 → Json := fun h? =>
    if let Option.some h := h? then Json.str (toString h) else Json.str ""
  let mut memo : Std.HashMap Expr UInt64 := {}
  let mut declares : Array (String × Json) := #[]
  let mut unknown : Array Json := #[]
  for (c, ci) in decls do
    let (h, memo') := (constHash c ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString c))
    declares := declares.push (toString c, show_ h)
  let mut uses : Array Json := #[]
  for (m, r, ci) in used.filterMap (fun (m, r) => (env.find? r).map (fun ci => (m, r, ci))) do
    let (h, memo') := (constHash r ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString r))
    uses := uses.push (Json.mkObj [("module", Json.str (toString m)),
      ("name", Json.str (toString r)), ("fingerprint", show_ h)])
  -- A declaration whose terms still name `sorryAx` (a `sorry` that was not built as its axiom)
  -- is no module: everything that imports it would rest on `sorry` without a word.
  let mut sorried : NameSet := {}
  for (c, rs) in ownRefs do
    if rs.contains ``sorryAx then sorried := sorried.insert c
  let mut sorryKinds : Std.HashMap Name (Bool × Bool) := {}
  for (c, inType, synth) in sorryParts do
    let was := (sorryKinds.get? c).getD (false, false)
    sorryKinds := sorryKinds.insert c (was.1 || inType, was.2 || synth)
  -- what rests on open data, here: its fingerprint moves with theirs
  let mut grew := !openData.isEmpty
  while grew do
    grew := false
    for (c, rs) in ownRefs do
      if !openData.contains c && rs.any openData.contains then
        openData := openData.insert c
        grew := true
  -- The library constants the module's declarations name in their statements and in their
  -- definitions' bodies (not in proofs, and not Lean's core): which of the plan's carriers a
  -- text uses, for carrier tracking (owner, 2026-12-15). Read by `read_library_refs`; no
  -- fingerprint covers it, so adding it moved no recorded verdict.
  let mut libRefs : NameSet := {}
  for (_, ci) in decls do
    let rs := ci.type.getUsedConstants ++ (
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else #[])
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !nodes.isPrefixOf mn && !stamps.isPrefixOf mn && !(`Init).isPrefixOf mn
            && !(`Std).isPrefixOf mn && !(`Lean).isPrefixOf mn then
          libRefs := libRefs.insert r
  -- The modules declaring what the module's own constants refer to, proofs included, that
  -- the prelude does not bring (it and what it imports, Lean's core with them) and that are
  -- no node's nor stamp: the library modules the text needs imported of its own (owner,
  -- 2026-12-22). Read by `read_library_modules`; no fingerprint covers it.
  let prelude := parse "AwmPrelude"
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:moduleNames.size] do
    index := index.insert moduleNames[i]! i
  let mut base : NameSet := {}
  let mut todo : Array Name := moduleNames.filter (prelude.isPrefixOf ·)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if base.contains m then continue
    base := base.insert m
    if let Option.some i := index.get? m then
      for imp in env.header.moduleData[i]!.imports do
        if !base.contains imp.module then todo := todo.push imp.module
  let mut libMods : NameSet := {}
  for (_, rs) in ownRefs do
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !base.contains mn && !nodes.isPrefixOf mn && !stamps.isPrefixOf mn then
          libMods := libMods.insert mn
  -- The axioms of other node modules the module's declarations rest on, as Lean collects
  -- them (`collectAxioms`, which for an imported constant reads what its module kept), and
  -- every axiom among the module's own constants. A module keeps the axioms its
  -- declarations reached when it was built, and was elaborated with them opaque: once one
  -- is a definition or a theorem in its owner's module, the module is built again (owner,
  -- 2026-12-27, project 59; `axiom_record`). Read by `read_axiom_record`; no fingerprint
  -- covers either list.
  let mut ownAxioms : NameSet := {}
  for c in ownNames do
    if stamps.isPrefixOf c then continue
    if let Option.some (.axiomInfo _) := env.find? c then
      ownAxioms := ownAxioms.insert c
  let mut reached : NameSet := {}
  for (c, _) in decls do
    for a in (← collectAxioms c) do
      if reached.contains a then continue
      if let Option.some j := env.getModuleIdxFor? a then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          reached := reached.insert a
  let reachedJson : Array Json := reached.toArray.filterMap fun a =>
    (env.getModuleIdxFor? a).map fun j => Json.mkObj [
      ("module", Json.str (toString moduleNames[j.toNat]!)), ("name", Json.str (toString a))]
  IO.println (Json.compress (Json.mkObj [("awm_module_facts", Json.num 1),
    ("axioms", Json.arr (ownAxioms.toArray.map (fun c => Json.str (toString c)))),
    ("reached_axioms", Json.arr reachedJson),
    ("declares", Json.mkObj declares.toList), ("uses", Json.arr uses),
    ("unknown", Json.arr unknown), ("open_data", Json.arr (openData.toArray.map (fun c => Json.str (toString c)))),
    ("sorried", Json.arr (sorried.toArray.map (fun c => Json.str (toString c)))),
    ("sorry_kinds", Json.mkObj (sorryKinds.toList.map (fun p => (toString p.1,
      Json.mkObj [("type", Json.bool p.2.1), ("synthetic", Json.bool p.2.2)])))),
    ("library_refs", Json.arr (libRefs.toArray.map (fun c => Json.str (toString c)))),
    ("library_modules", Json.arr (libMods.toArray.map (fun c => Json.str (toString c)))),
    ("generated", Json.arr (generated.toArray.map (fun c => Json.str (toString c))))]))
