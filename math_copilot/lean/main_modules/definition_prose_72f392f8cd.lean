-- definition_prose_72f392f8cd: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_72f392f8cd_9e21b279) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal

/-- Euclidean coordinates `(x,y,t,θ)` on the logarithmic covering of a normal tube patch. -/
abbrev NormalTubeCylinder := EuclideanSpace ℝ (Fin 4)

/-- Pack the base coordinate and the two cylinder coordinates. -/
noncomputable def normalTubeCylinderPoint (p : ℂ) (t θ : ℝ) : NormalTubeCylinder :=
  WithLp.toLp 2 ![p.re, p.im, t, θ]

/-- The normal coordinate downstairs is `exp(-t + iθ)`. The chart coordinate
of the base disk is `x + iy`. -/
noncomputable def normalTubeCylinderProjection (q : NormalTubeCylinder) : ℂ × ℂ :=
  (⟨q 0, q 1⟩, Complex.exp (-(q 2 : ℂ) + (q 3 : ℂ) * Complex.I))

/-- The cylinder parametrization in the ambient manifold. Here `c` is the base
coordinate chart, used on a disk in its target whose inverse lies in `T.base a`. -/
noncomputable def UnitaryNormalTube.cylinderParametrization
    {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    {D : Set A} [ChartedSpace ℂ D] (T : UnitaryNormalTube D) (a : D)
    (c : OpenPartialHomeomorph D ℂ) (q : NormalTubeCylinder) : A :=
  let pz := normalTubeCylinderProjection q
  T.productChart a (c.symm pz.1, pz.2)

/-- The lift of the coordinate disk times the punctured unit disk. -/
def normalTubeCylinderDomain (Ω : Set ℂ) : Set NormalTubeCylinder :=
  {q | (⟨q 0, q 1⟩ : ℂ) ∈ Ω ∧ 0 < q 2}

/-- A section written in a flat trivialization on the logarithmic covering.
The angle increases by `2π` under the positive meridian. -/
structure NormalTubeCylinderSection (Ω : Set ℂ) (Z : Type*) [MetricSpace Z] where
  lift : NormalTubeCylinder → Z
  monodromy : Z ≃ᵢ Z
  twist : ∀ p ∈ Ω, ∀ t > 0, ∀ θ : ℝ,
    lift (normalTubeCylinderPoint p t (θ + 2 * Real.pi)) =
      monodromy (lift (normalTubeCylinderPoint p t θ))

instance instNormalTubeCylinderContinuousRiemannianBundle :
    IsContinuousRiemannianBundle NormalTubeCylinder
      (fun q : NormalTubeCylinder => TangentSpace (modelWithCornersSelf ℝ NormalTubeCylinder) q) :=
  Bundle.instIsContinuousRiemannianBundle
    (riemannianMetricVectorSpace NormalTubeCylinder).toContinuousRiemannianMetric

variable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {f : NormalTubeCylinderSection Ω Z}

/-- The squared directional derivative in the indicated cylinder coordinate.
This is the real KS diagonal; its a.e. nonnegativity is supplied by
`ksPullbackTensor_ae_symmetric_nonnegative`. -/
noncomputable def normalTubeDirectionalEnergy
    (hf : HasLocallyFiniteKSEnergy (modelWithCornersSelf ℝ NormalTubeCylinder)
      (normalTubeCylinderDomain Ω) f.lift)
    (i : Fin 4) (q : NormalTubeCylinder) : ℝ :=
  ksDirectionalEnergy ((ksPullbackTensor (modelWithCornersSelf ℝ NormalTubeCylinder) hf).form q)
    (EuclideanSpace.single i 1)

/-- The sum of the squared logarithmic radial and angular derivatives. -/
noncomputable def normalTubePerpEnergy
    (hf : HasLocallyFiniteKSEnergy (modelWithCornersSelf ℝ NormalTubeCylinder)
      (normalTubeCylinderDomain Ω) f.lift) (q : NormalTubeCylinder) : ℝ :=
  normalTubeDirectionalEnergy hf 2 q + normalTubeDirectionalEnergy hf 3 q

/-- The sum of the squared real base-coordinate derivatives. -/
noncomputable def normalTubeParallelEnergy
    (hf : HasLocallyFiniteKSEnergy (modelWithCornersSelf ℝ NormalTubeCylinder)
      (normalTubeCylinderDomain Ω) f.lift) (q : NormalTubeCylinder) : ℝ :=
  normalTubeDirectionalEnergy hf 0 q + normalTubeDirectionalEnergy hf 1 q

/-- The area measure `dx dy` in the base coordinate. -/
noncomputable def normalTubeBaseArea : Measure ℂ := volume

/-- Restriction of the lift to the logarithmic cover of the normal disk at `p`. -/
noncomputable def NormalTubeCylinderSection.diskSlice
    (f : NormalTubeCylinderSection Ω Z) (p : Ω) : DiskSection 1 f.monodromy where
  toFun w := f.lift (normalTubeCylinderPoint p.1 w.1.re w.1.im)
  equivariant w := by
    have hw : 0 < w.1.re := by
      simpa [diskHalfCylinder, diskLogRadius] using w.2
    simpa [diskAngularShift] using f.twist p.1 p.2 w.1.re hw w.1.im

/-- The radial and angular KS density of a single restricted disk, computed
from its own two-variable pullback tensor, not the ambient tensor. -/
noncomputable def normalTubeSlicePerpEnergy {g : Z ≃ᵢ Z} {s : DiskSection 1 g}
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient)
    (w : ℂ) : ℝ :=
  let form := (ksPullbackTensor 𝓘(ℝ, ℂ) hs).form w
  ksDirectionalEnergy form (1 : ℂ) + ksDirectionalEnergy form Complex.I

/-- The excess is a functional of the restricted disk section, including its
peripheral holonomy. The angular integral uses the nonnegative representative
of the slice density. Its values for Sobolev slices are used up to a.e. equality
in logarithmic time. Non-Sobolev slices are assigned `+∞` at every time. -/
noncomputable def normalTubeDiskEnergyExcess {g : Z ≃ᵢ Z} (s : DiskSection 1 g)
    (t : ℝ) : EReal := by
  classical
  exact if hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient then
    ((∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (normalTubeSlicePerpEnergy hs ⟨t, θ⟩)) : EReal) -
        (circleEnergy g : EReal)
    else ⊤

/-- The angular normal energy minus the circle energy, evaluated on the
restriction to the normal disk at `p`. -/
noncomputable def normalTubeEnergyExcess
    (f : NormalTubeCylinderSection Ω Z) (p : Ω) (t : ℝ) : EReal :=
  normalTubeDiskEnergyExcess (f.diskSlice p) t

theorem normalTubeEnergyExcess_eq (p : Ω) (t : ℝ)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (f.diskSlice p).ambient) :
    normalTubeEnergyExcess f p t =
      ((∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (normalTubeSlicePerpEnergy hs ⟨t, θ⟩)) : EReal) -
          (circleEnergy f.monodromy : EReal) := by
  simp [normalTubeEnergyExcess, normalTubeDiskEnergyExcess, hs]

theorem normalTubeEnergyExcess_congr {f' : NormalTubeCylinderSection Ω Z} (p : Ω)
    (hg : f.monodromy = f'.monodromy)
    (hs : (f.diskSlice p).toFun = (f'.diskSlice p).toFun) :
    normalTubeEnergyExcess f p = normalTubeEnergyExcess f' p := by
  have pack {g g' : Z ≃ᵢ Z} (s : DiskSection 1 g) (s' : DiskSection 1 g')
      (h : g = g') (he : s.toFun = s'.toFun) :
      (⟨g, s⟩ : Σ k : Z ≃ᵢ Z, DiskSection 1 k) = ⟨g', s'⟩ := by
    cases h
    cases s with
    | mk a ha =>
      cases s' with
      | mk b hb =>
        change a = b at he
        cases he
        rfl
  exact congrArg (fun s : Σ k : Z ≃ᵢ Z, DiskSection 1 k => normalTubeDiskEnergyExcess s.2)
    (pack (f.diskSlice p) (f'.diskSlice p) hg hs)

theorem normalTubeEnergyExcess_eq_top (p : Ω)
    (hs : ¬HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (f.diskSlice p).ambient)
    (t : ℝ) : normalTubeEnergyExcess f p t = ⊤ := by
  simp [normalTubeEnergyExcess, normalTubeDiskEnergyExcess, hs]