-- fact_removable_singularity: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_removable_singularity_75b0af33) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti Filter Asymptotics
open scoped Topology

/-- The open unit disc, equipped with the structures of an open subset of `ℂ`. -/
noncomputable abbrev ksOpenUnitDisc : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

noncomputable def ksOpenUnitDiscCenter : ksOpenUnitDisc :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

instance ksOpenUnitDiscIsRiemannianManifold :
    IsRiemannianManifold (modelWithCornersSelf ℝ ℂ) ksOpenUnitDisc :=
  ksOpenUnitDisc.isRiemannianManifold_of_convex (convex_ball (0 : ℂ) 1)

/-- Interior harmonicity, without any extension requirement outside the domain. -/
def IsKSHarmonicLocallyOnComplex {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (D : Set ℂ) (u : ℂ → Z) : Prop :=
  ∀ z ∈ D, ∃ (V : Set ℂ) (U : ℂ → Z),
    IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧ Set.EqOn U u V ∧
      IsKSHarmonicOn (modelWithCornersSelf ℝ ℂ) V U

/-- Daskalopoulos–Mese, Lemma 3.10, for trivial monodromy: harmonic maps
of sub-logarithmic growth with the same outer boundary values coincide. -/
theorem ksHarmonic_puncturedDisc_unique {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {R : ℝ} (hR : 0 < R) (u v : ℂ → Z)
    (hu : IsKSHarmonicLocallyOnComplex (Metric.ball (0 : ℂ) R \ {0}) u)
    (hv : IsKSHarmonicLocallyOnComplex (Metric.ball (0 : ℂ) R \ {0}) v)
    (huc : ContinuousOn u (Metric.closedBall (0 : ℂ) R \ {0}))
    (hvc : ContinuousOn v (Metric.closedBall (0 : ℂ) R \ {0}))
    (hug : ∃ P : Z, (fun z : ℂ => dist (u z) P)
      =o[𝓝[Metric.ball (0 : ℂ) R \ {0}] (0 : ℂ)] (fun z => diskLogRadius ‖z‖))
    (hvg : ∃ P : Z, (fun z : ℂ => dist (v z) P)
      =o[𝓝[Metric.ball (0 : ℂ) R \ {0}] (0 : ℂ)] (fun z => diskLogRadius ‖z‖))
    (hb : Set.EqOn u v (Metric.sphere (0 : ℂ) R)) :
    Set.EqOn u v (Metric.ball (0 : ℂ) R \ {0}) := by sorry