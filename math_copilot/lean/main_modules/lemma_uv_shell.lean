-- lemma_uv_shell: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_uv_shell_79f08c42) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal BigOperators TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  (hSurface : Module.finrank ℂ E = 2)
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} (N : C.NormalTubes B) (hBoundary : C.boundary.Nonempty)
  {P : C.PoincareKahlerInput N} (K : C.PoincareKahler P)
  {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} (hproj : IsQuotientCoveringMap proj G)
  (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
  (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
    let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
    inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
  {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
  {ρ : G →* (Z ≃ᵢ Z)} {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
  (hproper : IsProperNPCRepresentation ρ Λ hgen)
  (hss : ∀ g : G, Metric.IsSemisimple (ρ g))
  (k : FlatBundleSection ρ X) (hk : PrototypeLocallyLipschitz E proj (k : X → Z))

theorem uvShell_openRegion {Ambient : Type} [TopologicalSpace Ambient]
    [ChartedSpace (ℂ × ℂ) Ambient] {Divisor : Set Ambient} [ChartedSpace ℂ Divisor]
    (tube : UnitaryNormalTube Divisor) (radius : ℝ) : IsOpen (tube.openRegionAtRadius radius) := by
  apply isOpen_iUnion
  intro center
  let chart := tube.productChart center
  have hset : {point | ∃ hp : point ∈ chart.target,
      ‖tube.normalCoordinate center ⟨point, hp⟩‖ < radius} =
      chart.target ∩ (fun point => ‖(chart.symm point).2‖) ⁻¹' Set.Iio radius := by
    ext point
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨hp, hn⟩
    · rintro ⟨hp, hn⟩
      exact ⟨hp, hn⟩
  rw [hset]
  exact chart.symm.continuousOn.snd.norm.isOpen_inter_preimage chart.open_target isOpen_Iio

theorem uvShell_coreCompact (radius : ℝ) (hpos : 0 < radius) :
    IsCompact (N.truncatedManifold radius) := by
  letI := N.ambientCharts
  let tubes := ⋃ j, letI := N.componentCharts j; (N.tube j).openRegionAtRadius radius
  have htubes : IsOpen tubes := isOpen_iUnion (fun j =>
    letI := N.componentCharts j; uvShell_openRegion (N.tube j) radius)
  have hboundary : C.boundary ⊆ tubes := by
    rw [B.boundary_eq]
    intro point hpoint
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpoint
    letI := N.componentCharts j
    let center : B.component j := ⟨point, hj⟩
    let tube := N.tube j
    have hsrc : (center, (0 : ℂ)) ∈ (tube.productChart center).source := by
      rw [tube.source_eq]
      exact ⟨tube.base_mem center, Metric.mem_ball_self zero_lt_one⟩
    have hz : tube.productChart center (center, 0) = point :=
      tube.zero_section center center (tube.base_mem center)
    have htgt : point ∈ (tube.productChart center).target :=
      hz ▸ (tube.productChart center).map_source hsrc
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨center, htgt, ?_⟩⟩
    change ‖((tube.productChart center).symm point).2‖ < radius
    rw [← hz, (tube.productChart center).left_inv hsrc, norm_zero]
    exact hpos
  have hin : tubesᶜ ⊆ Set.range C.inclusion := by
    intro point hp
    by_contra hn
    exact hp (hboundary hn)
  have hcompact : IsCompact tubesᶜ := htubes.isClosed_compl.isCompact
  change IsCompact (C.inclusion ⁻¹' tubesᶜ)
  apply C.interior_embedding.isCompact_iff.mpr
  change IsCompact (C.inclusion '' (C.inclusion ⁻¹' tubesᶜ))
  rwa [Set.image_preimage_eq_of_subset hin]

theorem uvShell_closureRegion {Ambient : Type} [TopologicalSpace Ambient] [T2Space Ambient]
    [ChartedSpace (ℂ × ℂ) Ambient] {Divisor : Set Ambient} [ChartedSpace ℂ Divisor]
    [CompactSpace Divisor] (tube : UnitaryNormalTube Divisor) {inner outer : ℝ}
    (hinner : 0 < inner) (hlt : inner < outer) (houter : outer ≤ 1) :
    closure (tube.openRegionAtRadius inner) ⊆ tube.openRegionAtRadius outer := by
  classical
  choose cap hcap hcent hsub using fun center : Divisor =>
    exists_compact_subset (tube.base center).isOpen (tube.base_mem center)
  obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover (fun center => interior (cap center))
    (fun _ => isOpen_interior) (fun point _ => Set.mem_iUnion.mpr ⟨point, hcent point⟩)
  let patch (center : Divisor) := (tube.extendedChart center : Divisor × ℂ → Ambient) ''
    (cap center ×ˢ Metric.closedBall 0 inner)
  have hpSource (center : Divisor) : cap center ×ˢ Metric.closedBall (0 : ℂ) inner ⊆
      (tube.extendedChart center).source := by
    rw [tube.extended_source_eq]
    exact Set.prod_mono (hsub center) (Metric.closedBall_subset_ball
      ((hlt.trans_le houter).trans tube.one_lt_extensionRadius))
  have hpCompact (center : Divisor) : IsCompact (patch center) :=
    ((hcap center).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((tube.extendedChart center).continuousOn.mono (hpSource center))
  have hcoverTube : tube.openRegionAtRadius inner ⊆ ⋃ center ∈ cover, patch center := by
    intro point hp
    obtain ⟨center, htgt, hnorm⟩ := Set.mem_iUnion.mp hp
    let pre := (tube.productChart center).symm point
    have hsrc := (tube.productChart center).map_target htgt
    rw [tube.source_eq] at hsrc
    obtain ⟨next, hnext, hpre⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ pre.1))
    have hpreCap := interior_subset hpre
    have heq : tube.extendedChart center pre = point := by
      rw [tube.extended_agrees center ((tube.productChart center).map_target htgt),
        (tube.productChart center).right_inv htgt]
    let coord := (tube.frame next ⟨pre.1, hsub next hpreCap⟩).symm
      (tube.frame center ⟨pre.1, hsrc.1⟩ pre.2)
    have hcoord : ‖coord‖ = ‖pre.2‖ := by
      have hn := tube.normSq_frame next ⟨pre.1, hsub next hpreCap⟩ coord
      rw [LinearEquiv.apply_symm_apply] at hn
      have he := tube.normSq_frame center ⟨pre.1, hsrc.1⟩ pre.2
      change tube.normSq pre.1 (tube.frame center ⟨pre.1, hsrc.1⟩ pre.2) = ‖pre.2‖ ^ 2 at he
      change tube.normSq pre.1 (tube.frame center ⟨pre.1, hsrc.1⟩ pre.2) = ‖coord‖ ^ 2 at hn
      nlinarith [norm_nonneg coord, norm_nonneg pre.2]
    have hnorm' : ‖pre.2‖ < inner := hnorm
    refine Set.mem_iUnion₂.mpr ⟨next, hnext, ⟨(pre.1, coord), ⟨hpreCap, ?_⟩, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hcoord]
      exact hnorm'.le
    · rw [← heq]
      exact (tube.extended_transition center next pre.1 hsrc.1 (hsub next hpreCap) pre.2
        (hnorm'.trans ((hlt.trans_le houter).trans tube.one_lt_extensionRadius))).symm
  refine (closure_minimal hcoverTube (cover.isCompact_biUnion (fun center _ => hpCompact center)).isClosed).trans ?_
  intro point hp
  obtain ⟨center, _, pair, hpair, rfl⟩ := Set.mem_iUnion₂.mp hp
  have hball : pair.2 ∈ Metric.ball (0 : ℂ) outer :=
    Metric.closedBall_subset_ball hlt hpair.2
  have hrad := (tube.productChart_radialLevels center outer (hinner.trans hlt) houter).1
  have hmem : tube.extendedChart center pair ∈
      (tube.extendedChart center : Divisor × ℂ → Ambient) ''
        ((tube.base center : Set Divisor) ×ˢ Metric.ball (0 : ℂ) outer) :=
    ⟨pair, ⟨hsub center hpair.1, hball⟩, rfl⟩
  rw [hrad] at hmem
  exact hmem.1

theorem uvShell_closureTube {inner outer : ℝ} (hinner : 0 < inner) (hlt : inner < outer)
    (houter : outer ≤ 1) : closure (N.openTubeUnion inner) ⊆ N.openTubeUnion outer := by
  letI := N.ambientCharts
  let regions (radius : ℝ) (j : Fin B.numComponents) :=
    letI := N.componentCharts j; (N.tube j).openRegionAtRadius radius
  have hsub : closure (⋃ j, regions inner j) ⊆ ⋃ j, regions outer j := by
    rw [closure_iUnion_of_finite]
    refine Set.iUnion_mono fun j => ?_
    letI := N.componentCharts j
    letI : CompactSpace (B.component j) := isCompact_iff_compactSpace.mp (B.component_closed j).isCompact
    exact uvShell_closureRegion (N.tube j) hinner hlt houter
  exact (C.interior_embedding.continuous.closure_preimage_subset _).trans (Set.preimage_mono hsub)

theorem uvShell_compareMeasures {Base : Type*} [TopologicalSpace Base] [MeasurableSpace Base]
    [BorelSpace Base] (tube : ℝ → Set Base) (htube : ∀ radius, IsOpen (tube radius))
    (cutoff : ℝ) (hnest : ∀ {inner outer}, 0 < inner → inner < outer → outer ≤ cutoff →
      closure (tube inner) ⊆ tube outer)
    (harmonic proto : Measure Base) (hcore : proto (tube cutoff)ᶜ < ⊤)
    (coreError shellError : ℝ) (hcoreError : 0 ≤ coreError) (hshellError : 0 ≤ shellError)
    (hupper : ∀ radius, 0 < radius → radius ≤ cutoff →
      harmonic (tube radius)ᶜ ≤ proto (tube radius)ᶜ + ENNReal.ofReal coreError)
    (profile : ℝ → ℝ)
    (happrox : ∀ radius, 0 < radius → radius < cutoff →
      ∃ smaller, 0 < smaller ∧ smaller < radius ∧ profile smaller ≤ profile radius + 1)
    (hest : ∀ inner outer, 0 < inner → inner < outer → outer ≤ cutoff →
      let shell := tube outer \ closure (tube inner)
      (proto shell < ⊤ ∧ |(proto shell).toReal - (profile inner - profile outer)| ≤ shellError) ∧
        proto shell ≤ harmonic shell + ENNReal.ofReal shellError) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ inner outer, 0 < inner → inner < outer → outer ≤ cutoff →
      let shell := tube outer \ closure (tube inner)
      harmonic shell < ⊤ ∧ proto shell < ⊤ ∧ |(harmonic shell).toReal - (proto shell).toReal| ≤ bound := by
  let bound := (proto (tube cutoff)ᶜ).toReal + coreError + 1 + 6 * shellError
  have houter : ∀ radius, 0 < radius → radius < cutoff →
      let shell := tube cutoff \ closure (tube radius)
      harmonic shell < ⊤ ∧
        (harmonic shell).toReal ≤ (proto (tube cutoff)ᶜ).toReal + coreError +
          profile radius - profile cutoff + 1 + shellError := by
    intro radius hr hrc
    obtain ⟨smaller, hs, hsr, hprof⟩ := happrox radius hr hrc
    let shell := tube cutoff \ closure (tube radius)
    let expanded := tube cutoff \ closure (tube smaller)
    have hle : harmonic shell ≤ harmonic (tube radius)ᶜ :=
      measure_mono (fun _ hx => fun hmem => hx.2 (subset_closure hmem))
    have hcover : (tube radius)ᶜ ⊆ (tube cutoff)ᶜ ∪ expanded := by
      intro point hp
      by_cases hc : point ∈ tube cutoff
      · exact Or.inr ⟨hc, fun ht => hp (hnest hs hsr hrc.le ht)⟩
      · exact Or.inl hc
    have hle' : harmonic shell ≤ proto (tube cutoff)ᶜ + proto expanded + ENNReal.ofReal coreError :=
      hle.trans ((hupper radius hr hrc.le).trans (add_le_add_left
        ((measure_mono hcover).trans (measure_union_le _ _)) _))
    have he := (hest smaller cutoff hs (hsr.trans hrc) le_rfl).1
    have hfin : proto (tube cutoff)ᶜ + proto expanded + ENNReal.ofReal coreError < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hcore, he.1⟩, ENNReal.ofReal_lt_top⟩
    refine ⟨hle'.trans_lt hfin, ?_⟩
    have hreal := ENNReal.toReal_mono hfin.ne hle'
    rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hcore, he.1⟩).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hcore.ne he.1.ne, ENNReal.toReal_ofReal hcoreError] at hreal
    linarith [(abs_le.mp he.2).2]
  refine ⟨bound, by dsimp [bound]; positivity, ?_⟩
  intro inner outer hi hio hoc
  let shell := tube outer \ closure (tube inner)
  have hrc := hio.trans_le hoc
  obtain ⟨hfinR, hboundR⟩ := houter inner hi hrc
  have hnestle : tube outer ⊆ tube cutoff := by
    rcases hoc.lt_or_eq with hlt | rfl
    · exact subset_closure.trans (hnest (hi.trans hio) hlt le_rfl)
    · exact fun _ hx => hx
  have hfin : harmonic shell < ⊤ := (measure_mono (Set.sdiff_subset_sdiff_left hnestle)).trans_lt hfinR
  obtain ⟨⟨hvfin, hvapprox⟩, hlower⟩ := hest inner outer hi hio hoc
  have hlowerReal := ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩).ne hlower
  rw [ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hshellError] at hlowerReal
  change (proto shell).toReal ≤ (harmonic shell).toReal + shellError at hlowerReal
  change harmonic shell < ⊤ ∧ proto shell < ⊤ ∧ |(harmonic shell).toReal - (proto shell).toReal| ≤ bound
  refine ⟨hfin, hvfin, abs_le.mpr ⟨?_, ?_⟩⟩
  · dsimp only [bound]
    linarith only [hlowerReal, hcoreError, hshellError,
      ENNReal.toReal_nonneg (a := proto (tube cutoff)ᶜ)]
  change |(proto shell).toReal - (profile inner - profile outer)| ≤ shellError at hvapprox
  rcases hoc.lt_or_eq with hlt | rfl
  · let outerShell := tube cutoff \ closure (tube outer)
    have hdisj : Disjoint shell outerShell := Set.disjoint_left.mpr fun _ hx hy =>
      hy.2 (subset_closure hx.1)
    have hsub : shell ∪ outerShell ⊆ tube cutoff \ closure (tube inner) := by
      intro point hp
      rcases hp with hs | hs
      · exact ⟨hnestle hs.1, hs.2⟩
      · exact ⟨hs.1, fun hmem => hs.2 (subset_closure (hnest hi hio hoc hmem))⟩
    have hmo := measure_mono (μ := harmonic) hsub
    rw [measure_union hdisj ((htube cutoff).sdiff isClosed_closure).measurableSet] at hmo
    have hsum := ENNReal.toReal_mono hfinR.ne hmo
    have hfinOuter := (houter outer (hi.trans hio) hlt).1
    rw [ENNReal.toReal_add hfin.ne hfinOuter.ne] at hsum
    obtain ⟨⟨hvOuterFin, hvOuterApprox⟩, hlowOuter⟩ := hest outer cutoff (hi.trans hio) hlt le_rfl
    have hlow := ENNReal.toReal_mono
      (ENNReal.add_lt_top.mpr ⟨hfinOuter, ENNReal.ofReal_lt_top⟩).ne hlowOuter
    rw [ENNReal.toReal_add hfinOuter.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hshellError] at hlow
    dsimp [bound]
    linarith [(abs_le.mp hvOuterApprox).1, (abs_le.mp hvapprox).1]
  · dsimp [bound]
    linarith [(abs_le.mp hvapprox).1]

open Filter
open scoped Pointwise CompactlySupported

theorem uvShell_openTube (radius : ℝ) : IsOpen (N.openTubeUnion radius) := by
  letI := N.ambientCharts
  exact (isOpen_iUnion fun j => letI := N.componentCharts j; uvShell_openRegion (N.tube j) radius).preimage
    C.interior_embedding.continuous

def uvShell_energyMeasure [MeasurableSpace M] (proj : X → M) (F : Set X)
    {f : X → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f) : Measure M :=
  (((riemannianVolume 𝓘(ℝ, E) X).restrict F).withDensity
    (fun point => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf point))).map proj

theorem uvShell_energyMeasure_apply [MeasurableSpace M] (hprojMeas : Measurable proj)
    {f : X → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f)
    {region : Set M} (hregion : MeasurableSet region) :
    uvShell_energyMeasure proj F hf region = ksEnergy 𝓘(ℝ, E) hf (proj ⁻¹' region ∩ F) := by
  rw [uvShell_energyMeasure, Measure.map_apply hprojMeas hregion,
    withDensity_apply _ (hprojMeas hregion), Measure.restrict_restrict (hprojMeas hregion)]
  rfl

include hproj hsmooth hmetric in
theorem uvShell_deckDifferential (element : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun point : X => element • point) ∧
    ∀ (point : X) (vel dir : TangentSpace 𝓘(ℝ, E) point),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : X => element • x) point vel)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : X => element • x) point dir) = inner ℝ vel dir := by
  let I := 𝓘(ℝ, E)
  have hs : ContMDiff I I 1 (fun point : X => element • point) := by
    intro point
    let hinv := hsmooth (element • point)
    have hloc := hinv.localInverse_eventuallyEq_left
    have hcont := (hproj.continuous_const_smul element).continuousAt (x := point)
    have heq : (hinv.localInverse ∘ proj) =ᶠ[𝓝 point] (fun y => element • y) := by
      filter_upwards [hcont.tendsto.eventually hloc] with y hy
      simpa only [Function.comp_apply, Function.id_def, hproj.map_smul] using hy
    have hmem : proj point ∈ hinv.localInverse.source :=
      hproj.map_smul element ▸ hinv.localInverse_mem_source
    exact (((hinv.contMDiffOn_localInverse).contMDiffAt
      (hinv.localInverse_open_source.mem_nhds hmem)).comp point
        ((hsmooth point).contMDiffAt)).congr_of_eventuallyEq heq.symm
  refine ⟨hs, fun point vel dir => ?_⟩
  have hder := mfderiv_comp point ((hsmooth (element • point)).mdifferentiableAt one_ne_zero)
    (hs.mdifferentiable one_ne_zero point)
  have heq : proj ∘ (fun point : X => element • point) = proj := funext fun _ => hproj.map_smul element
  rw [heq] at hder
  have happ (vec : TangentSpace I point) : mfderiv I I proj point vec =
      mfderiv I I proj (element • point) (mfderiv I I (fun x : X => element • x) point vec) :=
    DFunLike.congr_fun hder vec
  have hleft := hmetric (element • point)
    (mfderiv I I (fun x : X => element • x) point vel)
    (mfderiv I I (fun x : X => element • x) point dir)
  dsimp only at hleft ⊢
  rw [hleft, ← happ vel, ← happ dir]
  rw [hproj.map_smul element (e := point)]
  exact (hmetric point vel dir).symm

theorem uvShell_riemannianDist_le {φ : X → X} (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ)
    (hnorm : ∀ (point : X) (vel : TangentSpace 𝓘(ℝ, E) point),
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ point vel‖ = ‖vel‖) (point target : X) :
    edist (φ point) (φ target) ≤ edist point target := by
  let I := 𝓘(ℝ, E)
  rw [IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I)]
  simp only [riemannianEDist_def]
  refine le_iInf₂ fun path hpath => ?_
  refine (iInf₂_le (path.map hs.continuous) (hs.comp hpath)).trans_eq ?_
  apply lintegral_congr
  intro time
  change ‖mfderiv _ I (φ ∘ path) time 1‖ₑ = ‖mfderiv _ I path time 1‖ₑ
  rw [mfderiv_comp time (hs.mdifferentiable one_ne_zero _) (hpath.mdifferentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ofReal_norm, hnorm]

include hproj hsmooth hmetric in
theorem uvShell_deckIsometry (element : G) : Isometry (fun point : X => element • point) := by
  have hle (g : G) (point target : X) : edist (g • point) (g • target) ≤ edist point target := by
    obtain ⟨hs, hi⟩ := uvShell_deckDifferential N K hproj hsmooth hmetric g
    refine uvShell_riemannianDist_le hs (fun base vel => ?_) point target
    have heq := hi base vel vel
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at heq
    nlinarith [norm_nonneg vel,
      norm_nonneg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun point : X => g • point) base vel)]
  intro point target
  exact le_antisymm (hle element point target) (by
    simpa only [inv_smul_smul] using hle element⁻¹ (element • point) (element • target))

theorem uvShell_ballVolume_pos (dim : ℕ) : 0 < ksEuclideanUnitBallVolume dim := by
  exact Metric.measure_ball_pos _ _ zero_lt_one

theorem uvShell_ballVolume_ne_top (dim : ℕ) : ksEuclideanUnitBallVolume dim ≠ ⊤ := by
  exact measure_ball_lt_top.ne

def uvShell_liftMeasure {f : X → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f) : Measure X :=
  (riemannianVolume 𝓘(ℝ, E) X).withDensity
    (fun point => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf point))

theorem uvShell_liftMeasure_compact {f : X → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f)
    {region : Set X} (hc : IsCompact region) : uvShell_liftMeasure hf region < ⊤ := by
  let vol := ksEuclideanUnitBallVolume (Module.finrank ℝ E)
  have hw := (ksSphereApproxEnergy_weakLimit 𝓘(ℝ, E) hf).2.1 region hc (Set.subset_univ _)
  rw [Measure.restrict_univ] at hw
  change ((riemannianVolume 𝓘(ℝ, E) X).withDensity
    (vol • (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf x)))) region < ⊤ at hw
  rw [withDensity_smul' vol _ (uvShell_ballVolume_ne_top _)] at hw
  change vol * uvShell_liftMeasure hf region < ⊤ at hw
  by_contra! htop
  rw [top_unique htop, ENNReal.mul_top (uvShell_ballVolume_pos _).ne'] at hw
  exact lt_irrefl _ hw

theorem uvShell_liftMeasure_preserving {f : X → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f) (φ : X ≃ᵢ X) (ψ : Z ≃ᵢ Z)
    (hvolume : MeasurePreserving φ (riemannianVolume 𝓘(ℝ, E) X) (riemannianVolume 𝓘(ℝ, E) X))
    (heq : ∀ point, f (φ point) = ψ (f point)) :
    MeasurePreserving φ (uvShell_liftMeasure hf) (uvShell_liftMeasure hf) := by
  let μ := riemannianVolume 𝓘(ℝ, E) X
  let ν := uvShell_liftMeasure hf
  let dim := Module.finrank ℝ E
  let vol := ksEuclideanUnitBallVolume dim
  let approx := ksSphereApproxEnergy dim Set.univ f
  have hh := (ksSphereApproxEnergy_weakLimit 𝓘(ℝ, E) hf).2.2
  rw [Measure.restrict_univ] at hh
  have hscale : μ.withDensity (fun x => vol * ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf x)) = vol • ν :=
    withDensity_smul' vol _ (uvShell_ballVolume_ne_top _)
  rw [hscale] at hh
  change ∀ test : X → NNReal, Continuous test → HasCompactSupport test → tsupport test ⊆ Set.univ →
    _ ∧ Tendsto (fun r : ℝ => ∫⁻ x, (test x : ℝ≥0∞) * approx r x ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ x, (test x : ℝ≥0∞) ∂(vol • ν))) at hh
  have happ (radius : ℝ) (point : X) : approx radius (φ point) = approx radius point := by
    have hpre : φ ⁻¹' {y | edist (φ point) y = ENNReal.ofReal radius} =
        {y | edist point y = ENNReal.ofReal radius} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, φ.isometry.edist_eq]
    have hinner := (φ.measurePreserving_hausdorffMeasure ((dim - 1 : ℕ) : ℝ)).setLIntegral_comp_preimage_emb
      φ.toHomeomorph.measurableEmbedding (fun y => edist (f (φ point)) (f y) ^ 2)
        {y | edist (φ point) y = ENNReal.ofReal radius}
    rw [hpre] at hinner
    simp only [heq, ψ.isometry.edist_eq] at hinner
    unfold approx ksSphereApproxEnergy
    simp only [Set.inter_univ, heq, hinner]
  refine ⟨φ.continuous.measurable, ?_⟩
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  letI : IsFiniteMeasureOnCompacts ν := ⟨fun _ => uvShell_liftMeasure_compact hf⟩
  letI : IsFiniteMeasureOnCompacts (ν.map φ) := ⟨fun region hc => by
    rw [Measure.map_apply φ.continuous.measurable hc.isClosed.measurableSet, ← φ.image_symm]
    exact (hc.image φ.symm.continuous).measure_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro test
  let test' : X → NNReal := test ∘ φ
  have htest' : Continuous test' := test.continuous.comp φ.continuous
  have hsupport' : HasCompactSupport test' := test.hasCompactSupport.comp_homeomorph φ.toHomeomorph
  have lim := (hh test test.continuous test.hasCompactSupport (Set.subset_univ _)).2
  have lim' := (hh test' htest' hsupport' (Set.subset_univ _)).2
  have hapEq (radius : ℝ) :
      (∫⁻ x, (test' x : ℝ≥0∞) * approx radius x ∂μ) =
        ∫⁻ x, (test x : ℝ≥0∞) * approx radius x ∂μ := by
    simpa only [test', Function.comp_apply, happ] using
      hvolume.lintegral_comp_emb φ.toHomeomorph.measurableEmbedding
        (fun x => (test x : ℝ≥0∞) * approx radius x)
  simp_rw [hapEq] at lim'
  have hl := tendsto_nhds_unique lim' lim
  rw [lintegral_smul_measure, lintegral_smul_measure] at hl
  have hlin := (ENNReal.mul_right_inj (uvShell_ballVolume_pos dim).ne'
    (uvShell_ballVolume_ne_top dim)).mp hl
  have hmap := (show MeasurePreserving φ ν (ν.map φ) from ⟨φ.continuous.measurable, rfl⟩).lintegral_comp_emb
    φ.toHomeomorph.measurableEmbedding (fun x => (test x : ℝ≥0∞))
  have hlin' := hmap.symm.trans hlin
  have hreal (measure : Measure X) :
      (∫ x, (test x : ℝ) ∂measure) = (∫⁻ x, (test x : ℝ≥0∞) ∂measure).toReal := by
    have hm : AEMeasurable (fun x => (test x : ℝ≥0∞)) measure := (by fun_prop :
      Measurable (fun x => (test x : ℝ≥0∞))).aemeasurable
    simpa only [ENNReal.coe_toReal] using integral_toReal hm
      (Filter.Eventually.of_forall fun x => ENNReal.coe_lt_top)
  change (∫ x, (test x : ℝ) ∂(ν.map φ)) = ∫ x, (test x : ℝ) ∂ν
  rw [hreal, hreal, hlin']

include hproj hsmooth hmetric hF in
theorem uvShell_sectionEnergy_compact {f : X → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f)
    (heq : ∀ (g : G) (point : X), f (g • point) = ρ g (f point))
    {region : Set M} (hc : IsCompact region) : sectionEnergy 𝓘(ℝ, E) proj heq hf hF region < ⊤ := by
  classical
  letI : ContinuousConstSMul G X := hproj.toContinuousConstSMul
  letI : MeasurableConstSMul G X := ⟨fun g => (continuous_const_smul g).measurable⟩
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let point : X := Classical.choice (inferInstance : Nonempty X)
  let coverMap : IsCoveringMap proj := hproj.isCoveringMap
  letI := (coverMap (proj point)).discreteTopology_fiber
  letI : Countable (proj ⁻¹' {proj point}) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  letI : Countable G := (hproj.fiberEquivGroup ⟨point, rfl⟩).symm.injective.countable
  let ν := uvShell_liftMeasure hf
  have hpres (g : G) : MeasurePreserving (fun x : X => g • x) ν ν := by
    let φ : X ≃ᵢ X := ⟨MulAction.toPerm g, uvShell_deckIsometry N K hproj hsmooth hmetric g⟩
    have hv : MeasurePreserving φ (riemannianVolume 𝓘(ℝ, E) X) (riemannianVolume 𝓘(ℝ, E) X) :=
      φ.toHomeomorph.measurePreserving_riemannianVolume
        (uvShell_deckDifferential N K hproj hsmooth hmetric g).2
    exact uvShell_liftMeasure_preserving hf φ (ρ g) hv (heq g)
  letI : SMulInvariantMeasure G X ν := ⟨fun g _ ht => (hpres g).measure_preimage ht.nullMeasurableSet⟩
  choose patches hcompact hneigh using fun x : X => exists_compact_mem_nhds x
  obtain ⟨cover, hcover⟩ := hc.elim_finite_subcover
    (fun x => proj '' interior (patches x))
    (fun x => hproj.isOpenQuotientMap.isOpenMap _ isOpen_interior) (by
      intro y _
      obtain ⟨x, rfl⟩ := hproj.surjective y
      exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hneigh x), rfl⟩)
  let lifts := ⋃ x ∈ cover, patches x
  have hlifts : IsCompact lifts := cover.isCompact_biUnion fun x _ => hcompact x
  have hsat : proj ⁻¹' region ∩ F ⊆ ⋃ g : G, g • lifts ∩ F := by
    intro x hx
    obtain ⟨y, hy, w, hw, hwx⟩ := Set.mem_iUnion₂.mp (hcover hx.1)
    obtain ⟨g, hg⟩ := hproj.apply_eq_iff_mem_orbit.mp hwx.symm
    exact Set.mem_iUnion.mpr ⟨g, ⟨⟨w, Set.mem_iUnion₂.mpr ⟨y, hy, interior_subset hw⟩, hg⟩, hx.2⟩⟩
  have hνF : IsFundamentalDomain G F ν := hF.mono (withDensity_absolutelyContinuous (riemannianVolume 𝓘(ℝ, E) X)
    (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf x)))
  have hbound : ν (proj ⁻¹' region ∩ F) ≤ ν lifts := by
    rw [hνF.measure_eq_tsum lifts]
    exact (measure_mono hsat).trans (measure_iUnion_le _)
  haveI : T2Space M := C.interior_embedding.t2Space
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  rw [sectionEnergy, ksEnergy, ← withDensity_apply₀ _
    ((hc.isClosed.measurableSet.preimage hproj.continuous.measurable).nullMeasurableSet.inter
      hF.nullMeasurableSet)]
  exact hbound.trans_lt (uvShell_liftMeasure_compact hf hlifts)

theorem uvShell_logProfile {radius : ℝ} (hpos : 0 < radius) (hsmall : radius ≤ normalTubeCutoffRadius) :
    0 < diskLogRadius radius := by
  apply Real.log_pos
  apply (lt_div_iff₀ hpos).2
  have hcut : normalTubeCutoffRadius < 1 := by norm_num [normalTubeCutoffRadius]
  simpa using hsmall.trans_lt hcut

theorem uvShell_profileApprox (linear curvature : ℝ) {radius : ℝ}
    (hr : 0 < radius) (hrc : radius < normalTubeCutoffRadius) :
    ∃ smaller, 0 < smaller ∧ smaller < radius ∧
      linear * diskLogRadius smaller - curvature * Real.log (diskLogRadius smaller) ≤
        linear * diskLogRadius radius - curvature * Real.log (diskLogRadius radius) + 1 := by
  let profile := fun r => linear * diskLogRadius r - curvature * Real.log (diskLogRadius r)
  have hlog : ContinuousAt diskLogRadius radius :=
    (Real.continuousAt_log (div_ne_zero one_ne_zero hr.ne')).comp
      (continuousAt_const.div continuousAt_id hr.ne')
  have hcont : ContinuousAt profile radius :=
    (continuousAt_const.mul hlog).sub (continuousAt_const.mul
      ((Real.continuousAt_log (uvShell_logProfile hr hrc.le).ne').comp hlog))
  have hevent := hcont.tendsto.eventually (gt_mem_nhds (lt_add_one (profile radius)))
  have hleft : ∀ᶠ smaller in 𝓝[Set.Iio radius] radius,
      0 < smaller ∧ smaller < radius ∧ profile smaller < profile radius + 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr)).and
      ((show ∀ᶠ s in 𝓝[Set.Iio radius] radius, s < radius from self_mem_nhdsWithin).and
        (eventually_nhdsWithin_of_eventually_nhds hevent))
  obtain ⟨smaller, hs, hsr, hprof⟩ := hleft.exists
  exact ⟨smaller, hs, hsr, hprof.le⟩

include hSurface hBoundary hsmooth hmetric hproper in
theorem uvShell_boundsWithMeridians
    (J : letI := N.ambientCharts; ∀ j : Fin B.numComponents,
      letI := N.componentCharts j
      CurveDivisorRestriction (B.component j))
    (meridian : Fin B.numComponents → G)
    (hmeridian : letI := N.ambientCharts; ∀ j : Fin B.numComponents,
      letI := N.componentCharts j
      ∃ (point : B.smoothComponent j) (radius : ℝ) (lift : ℝ → X),
        0 < radius ∧ radius < 1 ∧ ContinuousOn lift (Set.Icc 0 1) ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ radius →
          (N.tube j).extendedChart point.1 (point.1, z) ∈ Set.range C.inclusion) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, C.inclusion (proj (lift s)) =
          (N.tube j).extendedChart point.1
            (point.1, ksLogPolarPoint (diskLogRadius radius) (2 * Real.pi * s))) ∧
        lift 1 = meridian j • lift 0)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) :
    let hper : PrototypePeripheralSemisimple N proj ρ := by
      intro j a p hp r hr hr' θ lift g hl he hg
      exact hss g
    let V := buildPrototypeSection N k hproj hk hper
    let v := prototypeSection N k V
    let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ)
      (fun g x => u.map_smul' g x) hu.hasLocallyFiniteKSEnergy hF
    let Asigma := ∑ j : Fin B.numComponents, circleEnergy (ρ (meridian j)) * poincareComponentArea K j
    let Bsigma := (Real.pi / 2) * ∑ j : Fin B.numComponents,
      circleEnergy (ρ (meridian j)) * (letI := N.ambientCharts; letI := N.componentCharts j
        ((J j).selfIntersection : ℝ))
    ∀ (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ (v : X → Z)),
      let Ev := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (prototypeSection_equivariant V) hv hF
      (∃ A : NNReal, ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
        Eu (N.truncatedManifold s) ≤ Ev (N.truncatedManifold s) + (A : ℝ≥0∞)) →
      ∃ bound shellError : ℝ, 0 ≤ bound ∧ 0 ≤ shellError ∧
        ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
          let D := N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂
          let model := Asigma * (diskLogRadius r₁ - diskLogRadius r₂) -
            Bsigma * Real.log (diskLogRadius r₁ / diskLogRadius r₂)
          Eu D < ⊤ ∧ Ev D < ⊤ ∧ |(Eu D).toReal - (Ev D).toReal| ≤ bound ∧
            |(Ev D).toReal - model| ≤ shellError := by
  intro hper V v Eu Asigma Bsigma hv Ev hupper
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have hmeas := hproj.continuous.measurable
  let harmonic := uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy
  let proto := uvShell_energyMeasure proj F hv
  have hU {region : Set M} (hm : MeasurableSet region) : harmonic region = Eu region :=
    uvShell_energyMeasure_apply hmeas hu.hasLocallyFiniteKSEnergy hm
  have hV {region : Set M} (hm : MeasurableSet region) : proto region = Ev region :=
    uvShell_energyMeasure_apply hmeas hv hm
  have hcut : normalTubeCutoffRadius ≤ 1 := by norm_num [normalTubeCutoffRadius]
  have hpos : 0 < normalTubeCutoffRadius := by norm_num [normalTubeCutoffRadius]
  have hcore : proto (N.openTubeUnion normalTubeCutoffRadius)ᶜ < ⊤ := by
    rw [hV (uvShell_openTube N _).measurableSet.compl]
    exact uvShell_sectionEnergy_compact N K hproj hsmooth hmetric hF hv (prototypeSection_equivariant V)
      (uvShell_coreCompact N _ hpos)
  obtain ⟨coreError, hupper⟩ := hupper
  have hupper' : ∀ radius, 0 < radius → radius ≤ normalTubeCutoffRadius →
      harmonic (N.openTubeUnion radius)ᶜ ≤ proto (N.openTubeUnion radius)ᶜ +
        ENNReal.ofReal (coreError : ℝ) := by
    intro radius hr hc
    rw [hU (uvShell_openTube N _).measurableSet.compl,
      hV (uvShell_openTube N _).measurableSet.compl, ENNReal.ofReal_coe_nnreal]
    exact hupper radius hr hc
  obtain ⟨_, shellError, herror, hest⟩ :=
    prototypeSection_shell_estimates hSurface N hBoundary K J hproj hsmooth hmetric
      hF hproper hss meridian hmeridian k hk
  let profile := fun r => Asigma * diskLogRadius r - Bsigma * Real.log (diskLogRadius r)
  have hprofile (inner outer : ℝ) (hi : 0 < inner) (hio : inner < outer)
      (ho : outer ≤ normalTubeCutoffRadius) :
      profile inner - profile outer = Asigma * (diskLogRadius inner - diskLogRadius outer) -
        Bsigma * Real.log (diskLogRadius inner / diskLogRadius outer) := by
    dsimp only [profile]
    rw [Real.log_div (uvShell_logProfile hi (hio.le.trans ho)).ne'
      (uvShell_logProfile (hi.trans hio) ho).ne']
    ring
  have hest' : ∀ inner outer, 0 < inner → inner < outer → outer ≤ normalTubeCutoffRadius →
      let shell := N.openTubeUnion outer \ closure (N.openTubeUnion inner)
      (proto shell < ⊤ ∧ |(proto shell).toReal - (profile inner - profile outer)| ≤ shellError) ∧
        proto shell ≤ harmonic shell + ENNReal.ofReal shellError := by
    intro inner outer hi hio ho shell
    have hopen : IsOpen shell := normalTubeAnnulus_isOpen N hi hio ho
    rw [hU hopen.measurableSet, hV hopen.measurableSet, hprofile inner outer hi hio ho]
    obtain ⟨⟨hfin, hexp⟩, hmin⟩ := hest inner outer hi hio ho
    refine ⟨⟨hfin, ?_⟩, ?_⟩
    · have halg : (Ev shell).toReal - (Asigma * (diskLogRadius inner - diskLogRadius outer) -
          Bsigma * Real.log (diskLogRadius inner / diskLogRadius outer)) =
          (Ev shell).toReal - Asigma * (diskLogRadius inner - diskLogRadius outer) +
            Bsigma * Real.log (diskLogRadius inner / diskLogRadius outer) := by ring
      rw [halg]
      exact hexp
    · have hopenLift := hopen.preimage hproj.continuous
      have hf := HasLocallyFiniteKSEnergy.restrict 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy
        hopenLift (Set.subset_univ _)
      have hlow := hmin (u : X → Z) (fun g x _ => u.map_smul' g x) hf
      have hdensity := ksEnergyDensity_restrict 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy
        hopenLift (Set.subset_univ _)
      have hequal : ksEnergy 𝓘(ℝ, E) hf (proj ⁻¹' shell ∩ F) = Eu shell := by
        apply lintegral_congr_ae
        exact (hdensity.filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))).fun_comp
          ENNReal.ofReal
      change Ev shell ≤ ksEnergy 𝓘(ℝ, E) hf (proj ⁻¹' shell ∩ F) + ENNReal.ofReal shellError at hlow
      rwa [hequal] at hlow
  obtain ⟨bound, hbound, hcompare⟩ := uvShell_compareMeasures N.openTubeUnion (uvShell_openTube N)
    normalTubeCutoffRadius (fun hi hio ho => uvShell_closureTube N hi hio (ho.trans hcut))
    harmonic proto hcore (coreError : ℝ) shellError coreError.coe_nonneg herror hupper'
    profile (fun _ hr hc => uvShell_profileApprox Asigma Bsigma hr hc) hest'
  refine ⟨bound, shellError, hbound, herror, ?_⟩
  intro inner outer hi hio ho shell model
  have hm : MeasurableSet shell := (normalTubeAnnulus_isOpen N hi hio ho).measurableSet
  have hcomp := hcompare inner outer hi hio ho
  have hexp := (hest' inner outer hi hio ho).1.2
  change harmonic shell < ⊤ ∧ proto shell < ⊤ ∧ |(harmonic shell).toReal - (proto shell).toReal| ≤ bound at hcomp
  change |(proto shell).toReal - (profile inner - profile outer)| ≤ shellError at hexp
  rw [hU hm, hV hm] at hcomp
  rw [hV hm, hprofile inner outer hi hio ho] at hexp
  exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2, hexp⟩

open AlgebraicGeometry.Kollar TopologicalSpace

def uvShell_divisorRestriction (input : C.PoincareKahlerInput N) (j : Fin B.numComponents) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    CurveDivisorRestriction (B.component j) := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.componentCharts j
  letI := N.componentComplex j
  let H := input.sectionNorm j
  let L := H.line
  let D := B.component j
  let ambient (i : L.Index) : Opens C.analyticSpace := ⟨L.domain i, L.isOpen_domain i⟩
  let cover (i : L.Index) : Opens D := ⟨Subtype.val ⁻¹' L.domain i,
    (L.isOpen_domain i).preimage continuous_subtype_val⟩
  have hone (i : L.Index) (point : C.analyticSpace) (hi : point ∈ L.domain i) :
      L.transition i i point = 1 := by
    letI := L.frameLinear point
    letI := L.frameModule point
    simpa only [mul_one] using ((L.frame i point hi).injective
      (L.transition_frame i i point hi hi 1)).symm
  have hmul (i j l : L.Index) (point : C.analyticSpace) (hi : point ∈ L.domain i)
      (hj : point ∈ L.domain j) (hl : point ∈ L.domain l) :
      L.transition i j point * L.transition j l point = L.transition i l point := by
    letI := L.frameLinear point
    letI := L.frameModule point
    apply (L.frame i point hi).injective
    rw [← L.transition_frame i j point hi hj]
    simpa only [mul_one] using
      (L.transition_frame j l point hj hl 1).symm.trans (L.transition_frame i l point hi hl 1)
  let line : HolomorphicLineBundle ℂ D := {
    ι := L.Index
    cover := cover
    iSup_cover := by
      ext point
      obtain ⟨i, hi⟩ := L.covers point.1
      exact ⟨fun _ => trivial, fun _ => Opens.mem_iSup.mpr ⟨i, hi⟩⟩
    cocycle := fun i j point => L.transition i j point.1
    holomorphic_cocycle := by
      intro i j
      apply MDifferentiable.contMDiff
      intro point
      have hmem : point.1.1 ∈ L.domain i ∩ L.domain j := point.2
      exact ((L.holomorphic_transition i j).mdifferentiableAt
        (((L.isOpen_domain i).inter (L.isOpen_domain j)).mem_nhds hmem)).comp point
          ((N.component_holo _ point.1).comp point
            ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1)).mdifferentiableAt one_ne_zero))
    cocycle_ne_zero := fun i j point hi hj => L.transition_ne_zero i j point.1 ⟨hi, hj⟩
    cocycle_self := fun i point hi => hone i point.1 hi
    cocycle_mul := fun i j l point hi hj hl => hmul i j l point.1 hi hj hl }
  have hsurj (i : L.Index) (point : D) (hi : point.1 ∈ L.domain i) :
      Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (H.equation i) point.1) := by
    let deriv : (ℂ × ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (H.equation i) point.1
    change Function.Surjective deriv.toLinearMap
    apply LinearMap.surjective_of_ne_zero
    have hn : deriv ≠ 0 := (H.reduced i).2.2.2 point.1 ⟨hi, point.2⟩
    intro hzero
    exact hn (ContinuousLinearMap.coe_injective hzero)
  refine {
    isClosed := B.component_closed j
    inclusion_holo := N.component_holo j
    line := line
    ambientOpen := ambient
    cover_eq := fun _ => rfl
    equation := H.equation
    holo_equation := fun i => (H.reduced i).2.1
    zero_equation := fun i => (H.reduced i).2.2.1
    submersion := hsurj
    tangent_eq_ker := ?_
    equation_ratio := ?_ }
  · intro i point hi
    let incl : D → C.analyticSpace := Subtype.val
    let ambientModel := 𝓘(ℂ, ℂ × ℂ)
    let curveModel := 𝓘(ℂ, ℂ)
    let deq := mfderiv ambientModel curveModel (H.equation i) point.1
    let dincl := mfderiv curveModel ambientModel incl point
    have hl : (H.equation i ∘ incl) =ᶠ[𝓝 point] (fun _ => (0 : ℂ)) := by
      filter_upwards [((L.isOpen_domain i).preimage continuous_subtype_val).mem_nhds hi] with x hx
      exact ((H.reduced i).2.2.1 x.1 hx).2 x.2
    have hder := mfderiv_comp point ((H.reduced i).2.1.mdifferentiableAt
      ((L.isOpen_domain i).mem_nhds hi)) (N.component_holo j point)
    rw [hl.mfderiv_eq, mfderiv_const] at hder
    change LinearMap.range dincl.toLinearMap = LinearMap.ker deq.toLinearMap
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨vel, rfl⟩
      exact (DFunLike.congr_fun hder vel).symm
    · have hquot : Module.finrank ℂ ((ℂ × ℂ) ⧸ LinearMap.range dincl.toLinearMap) +
          Module.finrank ℂ (LinearMap.range dincl.toLinearMap) = Module.finrank ℂ (ℂ × ℂ) :=
        (LinearMap.range dincl.toLinearMap).finrank_quotient_add_finrank
      have hframe := ((N.tube j).frame point ⟨point, (N.tube j).base_mem point⟩).finrank_eq
      change Module.finrank ℂ ℂ = Module.finrank ℂ ((ℂ × ℂ) ⧸ LinearMap.range dincl.toLinearMap) at hframe
      have hnull := deq.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (hsurj i point hi), finrank_top] at hnull
      change Module.finrank ℂ ℂ + Module.finrank ℂ (LinearMap.ker deq.toLinearMap) =
        Module.finrank ℂ (ℂ × ℂ) at hnull
      have heq' := hnull.trans ((congrArg (fun dim => dim +
        Module.finrank ℂ (LinearMap.range dincl.toLinearMap)) hframe).trans hquot).symm
      exact (Nat.add_left_cancel heq').le
  · intro i j
    refine ⟨L.transition i j, L.holomorphic_transition i j, ?_, fun _ _ _ => rfl⟩
    intro point hp
    have hi : point ∈ L.domain i := hp.1
    have hj : point ∈ L.domain j := hp.2
    letI := L.frameLinear point
    letI := L.frameModule point
    refine ⟨L.transition_ne_zero i j point ⟨hi, hj⟩, (L.frame i point hi).injective ?_⟩
    exact (H.section_eq i point hi).symm.trans ((H.section_eq j point hj).trans
      (L.transition_frame i j point hi hj (H.equation j point)))

theorem uvShell_smoothPoint (j : Fin B.numComponents) : Nonempty (B.smoothComponent j) := by
  classical
  obtain ⟨base, hb⟩ := (B.component_connected j).nonempty
  have hbdy : base ∈ C.boundary := by
    rw [B.boundary_eq]
    exact Set.mem_iUnion.mpr ⟨j, hb⟩
  obtain ⟨D⟩ := B.localChart base hbdy
  let index := D.coordinate ⟨j, hb⟩
  let ray : ℝ → Fin D.reference.dim → ℂ := fun t i => if i = index then 0 else (t : ℂ)
  have hray : Continuous ray := continuous_pi fun i => by
    by_cases hi : i = index
    · simpa only [ray, hi, if_true] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · simpa only [ray, hi, if_false] using Complex.continuous_ofReal
  have hzero : ray 0 = D.chart base := by ext i; simp [ray, D.center_zero]
  have htarget : ∀ᶠ t in 𝓝[>] (0 : ℝ), ray t ∈ D.chart.target :=
    eventually_nhdsWithin_of_eventually_nhds (hray.continuousAt.eventually_mem
      (D.chart.open_target.mem_nhds (hzero ▸ D.chart.map_source D.center_mem)))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hmem⟩ := (hpos.and htarget).exists
  let point := D.chart.symm (ray t)
  have hsrc : point ∈ D.chart.source := D.chart.map_target hmem
  have hcoord : D.chart point = ray t := D.chart.right_inv hmem
  have hj : point ∈ B.component j := (D.component_eq ⟨j, hb⟩ point).2
    (by simp [hcoord, ray, index]) hsrc
  refine ⟨⟨⟨point, hj⟩, ?_⟩⟩
  change ¬ (⟨point, hj⟩ : B.component j) ∈ ⋃ l : {l : Fin B.numComponents // l ≠ j},
    (Subtype.val : B.component j → C.analyticSpace) ⁻¹' B.component l.1
  intro h
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
  have hl' : point ∈ B.component l.1 := hl
  by_cases hbase : base ∈ B.component l.1
  · have hne : D.coordinate ⟨l.1, hbase⟩ ≠ index := fun he => l.2 (congrArg Subtype.val (D.coordinate.injective he))
    have hz := (D.component_eq ⟨l.1, hbase⟩ point).1 (fun _ => hl')
    rw [hcoord] at hz
    exact (Complex.ofReal_ne_zero.mpr ht.ne') (by simpa only [ray, hne, if_false] using hz)
  · exact Set.disjoint_left.mp (D.absent l.1 hbase) hl' hsrc

theorem uvShell_normalRadius (j : Fin B.numComponents) (point : B.smoothComponent j) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    ∃ radius : ℝ, 0 < radius ∧ radius < 1 ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ radius →
        (N.tube j).extendedChart point.1 (point.1, z) ∈ Set.range C.inclusion := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  let tube := N.tube j
  let base := point.1
  let chart := tube.productChart base
  obtain ⟨W, hW, hWbase⟩ := isOpen_induced_iff.mp (tube.base base).isOpen
  let other := ⋃ l : {l : Fin B.numComponents // l ≠ j}, B.component l.1
  have hotherClosed : IsClosed other := isClosed_iUnion_of_finite fun l => B.component_closed l.1
  have hnot : base.1 ∉ other := by
    intro h
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
    exact point.2 (Set.mem_iUnion.mpr ⟨l, hl⟩)
  have hbaseW : base.1 ∈ W := by
    change base ∈ Subtype.val ⁻¹' W
    rw [hWbase]
    exact tube.base_mem base
  have hsrc (z : ℂ) (hz : ‖z‖ < 1) : (base, z) ∈ chart.source := by
    rw [tube.source_eq]
    exact ⟨tube.base_mem base, by simpa only [Metric.mem_ball, dist_zero_right] using hz⟩
  have hzero : chart (base, 0) = base.1 := tube.zero_section base base (tube.base_mem base)
  have hnear : ContinuousAt (fun z : ℂ => chart (base, z)) 0 :=
    (chart.continuousOn.continuousAt (chart.open_source.mem_nhds (hsrc 0 (by simp)))).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hm : chart (base, 0) ∈ W ∩ otherᶜ := by rw [hzero]; exact ⟨hbaseW, hnot⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hnear.eventually_mem
    ((hW.inter hotherClosed.isOpen_compl).mem_nhds hm))
  let radius := min δ 1 / 2
  have hr : 0 < radius := half_pos (lt_min hδ zero_lt_one)
  have hδ' : radius < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have h1 : radius < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  refine ⟨radius, hr, h1, ?_⟩
  intro z hz hzr
  have hsz := hsrc z (hzr.trans_lt h1)
  rw [tube.extended_agrees base hsz]
  have hy := hball (show z ∈ Metric.ball 0 δ from by
    simpa only [Metric.mem_ball, dist_zero_right] using hzr.trans_lt hδ')
  by_contra hbad
  change chart (base, z) ∈ C.boundary at hbad
  rw [B.boundary_eq] at hbad
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hbad
  have heq : l = j := by
    by_contra hne
    exact hy.2 (Set.mem_iUnion.mpr ⟨⟨l, hne⟩, hl⟩)
  subst l
  let target : B.component j := ⟨chart (base, z), hl⟩
  have ht : target ∈ tube.base base := by
    change target ∈ (tube.base base : Set (B.component j))
    rw [← hWbase]
    exact hy.1
  have hszero : (target, (0 : ℂ)) ∈ chart.source := by
    rw [tube.source_eq]
    exact ⟨ht, Metric.mem_ball_self zero_lt_one⟩
  have he := chart.injOn hsz hszero (tube.zero_section base target ht).symm
  have hz0 : z = 0 := congrArg Prod.snd he
  exact hz.ne' (by rw [hz0, norm_zero])

include hproj in
theorem uvShell_meridians : ∃ meridian : Fin B.numComponents → G,
    letI := N.ambientCharts
    ∀ j : Fin B.numComponents, letI := N.componentCharts j
      ∃ (point : B.smoothComponent j) (radius : ℝ) (lift : ℝ → X),
        0 < radius ∧ radius < 1 ∧ ContinuousOn lift (Set.Icc 0 1) ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ radius →
          (N.tube j).extendedChart point.1 (point.1, z) ∈ Set.range C.inclusion) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, C.inclusion (proj (lift s)) =
          (N.tube j).extendedChart point.1
            (point.1, ksLogPolarPoint (diskLogRadius radius) (2 * Real.pi * s))) ∧
        lift 1 = meridian j • lift 0 := by
  classical
  letI := N.ambientCharts
  suffices h : ∀ j : Fin B.numComponents, letI := N.componentCharts j
      ∃ (g : G) (point : B.smoothComponent j) (radius : ℝ) (lift : ℝ → X),
        0 < radius ∧ radius < 1 ∧ ContinuousOn lift (Set.Icc 0 1) ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ radius →
          (N.tube j).extendedChart point.1 (point.1, z) ∈ Set.range C.inclusion) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, C.inclusion (proj (lift s)) =
          (N.tube j).extendedChart point.1
            (point.1, ksLogPolarPoint (diskLogRadius radius) (2 * Real.pi * s))) ∧ lift 1 = g • lift 0 by
    choose meridian hmeridian using h
    exact ⟨meridian, hmeridian⟩
  intro j
  letI := N.componentCharts j
  obtain ⟨point⟩ := uvShell_smoothPoint (B := B) j
  obtain ⟨radius, hr, hr₁, hball⟩ := uvShell_normalRadius N j point
  let tube := N.tube j
  let coord (s : ℝ) := ksLogPolarPoint (diskLogRadius radius) (2 * Real.pi * s)
  have hcoord (s : ℝ) : ‖coord s‖ = radius := by
    rw [show coord s = Complex.exp (-(diskLogRadius radius : ℂ) +
      ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) from rfl, Complex.norm_exp]
    simp [Complex.mul_re, diskLogRadius, one_div, Real.exp_log hr]
  have hsrc (s : ℝ) : (point.1, coord s) ∈ (tube.extendedChart point.1).source := by
    rw [tube.extended_source_eq]
    refine ⟨tube.base_mem _, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, hcoord]
    exact hr₁.trans tube.one_lt_extensionRadius
  let domainPath (s : unitInterval) : B.component j × ℂ := (point.1, coord s.1)
  have hcon : Continuous domainPath := by unfold domainPath coord ksLogPolarPoint; fun_prop
  let inclusion := C.interior_embedding.toHomeomorph
  let path : C(unitInterval, M) := ⟨fun s => inclusion.symm ⟨tube.extendedChart point.1 (domainPath s),
    hball _ (by rw [hcoord]; exact hr) (by rw [hcoord])⟩,
    inclusion.symm.continuous.comp (Continuous.subtype_mk
      (continuousOn_univ.mp ((tube.extendedChart point.1).continuousOn.comp
        hcon.continuousOn (fun s _ => hsrc s.1))) _)⟩
  have hpath (s : unitInterval) : C.inclusion (path s) = tube.extendedChart point.1 (domainPath s) :=
    congrArg Subtype.val (inclusion.apply_symm_apply _)
  have hloop : path 1 = path 0 := by
    apply C.interior_embedding.injective
    change C.inclusion (path 1) = C.inclusion (path 0)
    rw [hpath, hpath]
    have hc : coord 1 = coord 0 := by
      simp [coord, ksLogPolarPoint, Complex.exp_add, Complex.exp_two_pi_mul_I]
    exact congrArg (tube.extendedChart point.1) (Prod.ext rfl hc)
  obtain ⟨initial, hinitial⟩ := hproj.surjective (path 0)
  let cov : IsCoveringMap proj := hproj.isCoveringMap
  let lifted := cov.liftPath path initial hinitial.symm
  have hlift (s : unitInterval) : proj (lifted s) = path s := congrFun
    (cov.liftPath_lifts path initial hinitial.symm) s
  obtain ⟨g, hg⟩ := hproj.apply_eq_iff_mem_orbit.mp ((hlift 1).trans (hloop.trans (hlift 0).symm))
  let lift : ℝ → X := lifted ∘ Set.projIcc 0 1 zero_le_one
  refine ⟨g, point, radius, lift, hr, hr₁, (lifted.continuous.comp continuous_projIcc).continuousOn, hball, ?_, ?_⟩
  · intro s hs
    change C.inclusion (proj (lifted (Set.projIcc 0 1 zero_le_one s))) = _
    rw [Set.projIcc_of_mem _ hs, hlift, hpath]
  · change lifted (Set.projIcc 0 1 zero_le_one 1) = g • lifted (Set.projIcc 0 1 zero_le_one 0)
    have hone : Set.projIcc 0 1 zero_le_one 1 = (1 : unitInterval) :=
      Set.projIcc_val zero_le_one (1 : unitInterval)
    have hzero : Set.projIcc 0 1 zero_le_one 0 = (0 : unitInterval) :=
      Set.projIcc_val zero_le_one (0 : unitInterval)
    rw [hone, hzero]
    exact hg.symm

include hSurface hBoundary hsmooth hmetric hproper in
/-- The harmonic section with the truncated-core comparison has uniformly bounded
energy difference from the prototype on shells. -/
theorem harmonicSection_shell_comparison
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) :
    let hper : PrototypePeripheralSemisimple N proj ρ := by
      intro j a p hp r hr hr' θ l g hl he hg
      exact hss g
    let V := buildPrototypeSection N k hproj hk hper
    let v := prototypeSection N k V
    let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ)
      (fun g x => u.map_smul' g x) hu.hasLocallyFiniteKSEnergy hF
    ∀ (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ (v : X → Z)),
      let Ev := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (prototypeSection_equivariant V) hv hF
      (∃ A : NNReal, ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
        Eu (N.truncatedManifold s) ≤ Ev (N.truncatedManifold s) + (A : ℝ≥0∞)) →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
          let D := N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂
          Eu D < ⊤ ∧ Ev D < ⊤ ∧ |(Eu D).toReal - (Ev D).toReal| ≤ C₀ := by
  intro hper V v Eu hv Ev hupper
  obtain ⟨meridian, hmeridian⟩ := uvShell_meridians N hproj
  obtain ⟨bound, shellError, hbound, herror, hshell⟩ :=
    uvShell_boundsWithMeridians hSurface N hBoundary K hproj hsmooth hmetric hF hproper hss
      k hk (uvShell_divisorRestriction N P) meridian hmeridian u hu hv hupper
  exact ⟨bound, hbound, fun inner outer hi hio ho =>
    let h := hshell inner outer hi hio ho
    ⟨h.1, h.2.1, h.2.2.1⟩⟩

include hSurface hBoundary hsmooth hmetric hproper in
/-- The corrected shell asymptotic for the harmonic section, with a uniform bounded remainder. -/
theorem harmonicSection_shell_expansion
    (J : letI := N.ambientCharts; ∀ j : Fin B.numComponents,
      letI := N.componentCharts j
      CurveDivisorRestriction (B.component j))
    (meridian : Fin B.numComponents → G)
    (_hmeridian : letI := N.ambientCharts; ∀ j : Fin B.numComponents,
      letI := N.componentCharts j
      ∃ (p : B.smoothComponent j) (r : ℝ) (l : ℝ → X),
        0 < r ∧ r < 1 ∧ ContinuousOn l (Set.Icc 0 1) ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r →
          (N.tube j).extendedChart p.1 (p.1, z) ∈ Set.range C.inclusion) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, C.inclusion (proj (l s)) =
          (N.tube j).extendedChart p.1
            (p.1, ksLogPolarPoint (diskLogRadius r) (2 * Real.pi * s))) ∧
        l 1 = meridian j • l 0)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) :
    let hper : PrototypePeripheralSemisimple N proj ρ := by
      intro j a p hp r hr hr' θ l g hl he hg
      exact hss g
    let V := buildPrototypeSection N k hproj hk hper
    let v := prototypeSection N k V
    let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ)
      (fun g x => u.map_smul' g x) hu.hasLocallyFiniteKSEnergy hF
    let Asigma := ∑ j : Fin B.numComponents, circleEnergy (ρ (meridian j)) * poincareComponentArea K j
    let Bsigma := (Real.pi / 2) * ∑ j : Fin B.numComponents,
      circleEnergy (ρ (meridian j)) * (letI := N.ambientCharts; letI := N.componentCharts j
        ((J j).selfIntersection : ℝ))
    ∀ (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ (v : X → Z)),
      let Ev := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (prototypeSection_equivariant V) hv hF
      (∃ A : NNReal, ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
        Eu (N.truncatedManifold s) ≤ Ev (N.truncatedManifold s) + (A : ℝ≥0∞)) →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
          let D := N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂
          let t₁ := diskLogRadius r₁
          let t₂ := diskLogRadius r₂
          Eu D < ⊤ ∧ |(Eu D).toReal - (Asigma * (t₁ - t₂) - Bsigma * Real.log (t₁ / t₂))| ≤ C₀ := by
  intro hper V v Eu Asigma Bsigma hv Ev hupper
  obtain ⟨bound, shellError, hbound, herror, hshell⟩ :=
    uvShell_boundsWithMeridians hSurface N hBoundary K hproj hsmooth hmetric hF hproper hss
      k hk J meridian _hmeridian u hu hv hupper
  refine ⟨bound + shellError, add_nonneg hbound herror, ?_⟩
  intro inner outer hi hio ho shell depthInner depthOuter
  obtain ⟨hfin, _, hcomp, hexp⟩ := hshell inner outer hi hio ho
  refine ⟨hfin, ?_⟩
  let model := Asigma * (depthInner - depthOuter) - Bsigma * Real.log (depthInner / depthOuter)
  change |(Eu shell).toReal - model| ≤ bound + shellError
  rw [show (Eu shell).toReal - model = ((Eu shell).toReal - (Ev shell).toReal) +
    ((Ev shell).toReal - model) by ring]
  exact (abs_add_le _ _).trans (add_le_add hcomp hexp)