-- definition_curve_growth: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_curve_growth_ef28d1a5) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

/-- Logarithmic disk coordinates with the angle oriented for the inverse-endpoint
left deck action. -/
noncomputable def curveDiskCoordinate (x : diskHalfCylinder 1) :
    ↥(Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ)) := by
  refine ⟨Complex.exp (-(x : ℂ)), ?_, ?_⟩
  · have hx : 0 < x.1.re := by simpa [diskHalfCylinder, diskLogRadius] using x.2
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re]
    simpa using (Real.exp_lt_exp.mpr (neg_neg_of_pos hx))
  · simp

/-- Basepoint of the logarithmic disk lift (over the disk point `1/2`). -/
noncomputable def curveDiskBaseLift : diskHalfCylinder 1 :=
  ⟨⟨Real.log 2, 0⟩, by
    change diskLogRadius 1 < Real.log 2
    simpa [diskLogRadius] using Real.log_pos (show (1 : ℝ) < 2 by norm_num)⟩

/-- The based meridian, transported to the basepoint of the surface. -/
noncomputable def PuncturedSurfaceRepresentation.peripheralLoop
    (A : PuncturedSurfaceRepresentation M Z n) (j : Fin n) :
    FundamentalGroup A.surface.carrier A.basepoint :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath (A.toBasepoint j)
    (FundamentalGroup.map (A.surface.discInclusion j) TauCeti.puncturedDiscBasepoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk TauCeti.puncturedDiscCircle)))

variable {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]

/-- A based universal cover with normalized lifts of the punctured coordinates.
The left action uses inverse endpoints so that the representation acts by `rho`,
not by an antihomomorphism. -/
structure PuncturedSurfaceCover (A : PuncturedSurfaceRepresentation M Z n) (Mt : Type*)
    [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
    [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt] where
  projection : Mt → A.surface.carrier
  projection_localBiholomorph : IsLocalDiffeomorph (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) ⊤
    (fun x : Mt => (projection x : M))
  quotientCover : IsQuotientCoveringMap projection (FundamentalGroup A.surface.carrier A.basepoint)
  baseLift : projection ⁻¹' {A.basepoint}
  endpoint : ∀ γ, quotientCover.fundamentalGroupEquiv baseLift γ = MulOpposite.op γ⁻¹
  diskLift : Fin n → C(diskHalfCylinder 1, Mt)
  diskLift_projects : ∀ j x, projection (diskLift j x) = A.surface.discInclusion j (curveDiskCoordinate x)
  diskLift_period : ∀ j x, diskLift j (diskAngularShift 1 x) = A.peripheralLoop j • diskLift j x
  diskLift_base : ∀ j, diskLift j curveDiskBaseLift =
    (quotientCover.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (A.toBasepoint j).symm)
      baseLift : Mt)

variable {A : PuncturedSurfaceRepresentation M Z n}
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- An equivariant representative of a locally finite energy section. -/
structure PuncturedSurfaceSection (U : PuncturedSurfaceCover A Mt) where
  toFun : Mt → Z
  equivariant : ∀ γ x, toFun (γ • x) = A.rho γ (toFun x)
  locallyFiniteEnergy : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) Set.univ toFun

/-- Restrict a section by pulling back its equivariant representative to the lifted disk. -/
noncomputable def PuncturedSurfaceSection.restrictDisk (f : PuncturedSurfaceSection U)
    (j : Fin n) : DiskSection 1 (A.peripheral j) where
  toFun x := f.toFun (U.diskLift j x)
  equivariant x := by
    rw [U.diskLift_period]
    exact f.equivariant (A.peripheralLoop j) (U.diskLift j x)

variable (f : PuncturedSurfaceSection U)

/-- Sub-logarithmic growth means sub-logarithmic growth on every punctured coordinate disk. -/
def PuncturedSurfaceSection.HasSublogarithmicGrowth : Prop :=
  ∀ j, (f.restrictDisk j).HasSublogarithmicGrowth

/-- Logarithmic energy growth means logarithmic energy growth on every punctured
coordinate disk. -/
def PuncturedSurfaceSection.HasLogarithmicEnergyGrowth : Prop :=
  ∀ j, (f.restrictDisk j).HasLogarithmicEnergyGrowth

 theorem PuncturedSurfaceSection.hasLogarithmicEnergyGrowth_iff :
    f.HasLogarithmicEnergyGrowth ↔
      ∀ j, (f.restrictDisk j).HasLogarithmicEnergyGrowth := Iff.rfl

 theorem PuncturedSurfaceSection.hasSublogarithmicGrowth_iff :
    f.HasSublogarithmicGrowth ↔ ∀ j, (f.restrictDisk j).HasSublogarithmicGrowth := Iff.rfl