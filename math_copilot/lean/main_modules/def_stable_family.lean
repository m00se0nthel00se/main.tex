-- def_stable_family: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_stable_family_b9189c90) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace WeilPetersson
open scoped unitInterval

/-- The analytic base of a disk family. -/
noncomputable def stableFamilyDisk (r : ℝ) : ComplexAnalyticSpace :=
  ComplexAnalyticSpace.ofManifold ℂ (⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩ : Opens ℂ)

/-- A local analytic chart over the disk, with the last coordinate equal to the base parameter. -/
structure StableFamilyChart {r : ℝ} {X : ComplexAnalyticSpace}
    (p : X ⟶ stableFamilyDisk r) (a : X) (n : ℕ) where
  neighborhood : Opens X.carrier
  center_mem : a ∈ neighborhood
  model : LocalModelSpace (n + 1)
  chart : X.restrictOpen neighborhood ≅ model.toComplexAnalyticSpace
  overDisk : ∀ z : X.restrictOpen neighborhood,
    (model.ambientι.base (chart.hom.toLRSHom.base z)).val (Fin.last n) =
      (p.toLRSHom.base ((X.ofRestrictOpen neighborhood).toLRSHom.base z)).val

/-- The submersion chart for a smooth point of a relative curve. -/
def IsStableFamilySmoothAt {r : ℝ} {X : ComplexAnalyticSpace}
    (p : X ⟶ stableFamilyDisk r) (a : X) : Prop :=
  ∃ c : StableFamilyChart p a 1, c.model.numEqs = 0

/-- At a central node the analytic chart has exactly the equation `xy = t^m u(t)`. -/
structure StableFamilyNodeChart {r : ℝ} {X : ComplexAnalyticSpace}
    (p : X ⟶ stableFamilyDisk r) (a : X) where
  localChart : StableFamilyChart p a 2
  center_zero : (localChart.model.ambientι.base
    (localChart.chart.hom.toLRSHom.base ⟨a, localChart.center_mem⟩)).val = 0
  exponent : ℕ
  exponent_pos : 1 ≤ exponent
  radius : ℝ
  radius_pos : 0 < radius
  unitFactor : ℂ → ℂ
  holomorphicUnit : DifferentiableOn ℂ unitFactor (Metric.ball 0 radius)
  unitAtZero : unitFactor 0 ≠ 0
  withinRadius : ∀ z : localChart.model.domain, z.val 2 ∈ Metric.ball 0 radius
  oneEquation : localChart.model.numEqs = 1
  equation : ∀ (i : Fin localChart.model.numEqs) (z : localChart.model.domain),
    localChart.model.equations i ⟨z, Opens.mem_top z⟩ =
      z.val 0 * z.val 1 - z.val 2 ^ exponent * unitFactor (z.val 2)

/-- A genus-`g` stable analytic fiber, specified by a pullback over the point `t`,
with an algebraic stable-curve model over `ℂ`. -/
def IsStableFamilyFiber {r : ℝ} {X : ComplexAnalyticSpace}
    (g : ℕ) (p : X ⟶ stableFamilyDisk r) (t : stableFamilyDisk r) : Prop :=
  let P := ComplexAnalyticSpace.ofManifold (Fin 0 → ℂ) (Fin 0 → ℂ)
  ∃ (C : PaperLib.AlgebraicGeometry.Stack.StablePointedFamily g 0 (Spec (.of ℂ)))
    (A : ComplexAnalyticSpace) (i : A ⟶ X) (q : A ⟶ P) (b : P ⟶ stableFamilyDisk r),
    (∀ x : P, b.toLRSHom.base x = t) ∧ IsPullback i q p b ∧
    (letI : C.obj.total.Over (Spec (.of ℂ)) := ⟨C.obj.toBase⟩
     ∃ j : A.toLocallyRingedSpace ⟶ C.obj.total.toLocallyRingedSpace,
       PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.IsAnalyticSpaceAnalytification C.obj.total A j)

/-- Reference surface with the genus-`g` surface-group marking. -/
abbrev StableFamilyReference (g : ℕ) (hg : 2 ≤ g) :=
  MulAction.orbitRel.Quotient (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) UpperHalfPlane

/-- Counterclockwise traversal of the circle through `t`. -/
noncomputable def stableFamilyMeridian (t : ℂ) (s : unitInterval) : ℂ :=
  t * Complex.exp (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Proper flat analytic families of stable curves, smooth off the central fiber.
The marking and trivialization along the positive meridian specify a monodromy
representative. The core circles in the node charts use the same marking. -/
structure StableFamily (g : ℕ) (r : ℝ) where
  genus_ge : 2 ≤ g
  radius_pos : 0 < r
  total : ComplexAnalyticSpace
  hausdorff : T2Space total.carrier
  projection : total ⟶ stableFamilyDisk r
  proper : IsProperMap projection.toLRSHom.base
  flat : ∀ a : total, RingHom.Flat (projection.toLRSHom.stalkMap a).hom
  stableFiber : ∀ t : stableFamilyDisk r, IsStableFamilyFiber g projection t
  smoothOffCenter : ∀ a : total, (projection.toLRSHom.base a).val ≠ 0 →
    IsStableFamilySmoothAt projection a
  nodes : Set total
  nodes_spec : ∀ a : total, a ∈ nodes ↔ (projection.toLRSHom.base a).val = 0 ∧
    ¬ IsStableFamilySmoothAt projection a
  finite_nodes : nodes.Finite
  nodeChart : ∀ i : nodes, StableFamilyNodeChart projection i.val
  basepoint : stableFamilyDisk r
  basepoint_ne_zero : basepoint.val ≠ 0
  /-- Trivialization of the pullback family to the meridian interval, in the chosen marking. -/
  meridianTrivialization :
    (unitInterval × StableFamilyReference g genus_ge) ≃ₜ
      {z : unitInterval × total.carrier //
        (projection.toLRSHom.base z.2).val = stableFamilyMeridian basepoint.val z.1}
  trivialization_over : ∀ s x, (meridianTrivialization (s, x)).val.1 = s
  monodromyAut : orientableAutSubgroup g
  monodromyLift : UpperHalfPlane ≃ₜ UpperHalfPlane
  monodromy_equivariant : ∀ (γ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup genus_ge) z,
    monodromyLift (γ.val • z) =
      ((TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv genus_ge).symm
        (monodromyAut.val (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv genus_ge γ))).val •
        monodromyLift z
  monodromy_endpoint : ∀ z : UpperHalfPlane,
    (meridianTrivialization (1, Quotient.mk _ z)).val.2 =
      (meridianTrivialization (0, Quotient.mk _ (monodromyLift z))).val.2
  vanishingCycle : nodes → Curve g
  /-- In the marked fiber, the lifted core circle joins a point to its translate by
  a representative of the unoriented vanishing-cycle class. -/
  vanishingCycle_core : ∀ i : nodes,
    ∃ (γ : {x : TauCeti.SurfaceGroup.Orientable g 0 // IsPrimitiveIn x})
      (lift : C(unitInterval, UpperHalfPlane)) (coreRadius : ℝ),
      (vanishingCycle i).val = Quotient.mk (primOrientableSetoid g) γ ∧
      lift 1 = ((TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv genus_ge).symm γ.val).val • lift 0 ∧
      0 < coreRadius ∧
      ∀ s : unitInterval,
        let c := (nodeChart i).localChart
        ∃ z : c.model.toComplexAnalyticSpace,
          (total.ofRestrictOpen c.neighborhood).toLRSHom.base
            (c.chart.inv.toLRSHom.base z) =
            (meridianTrivialization (0, Quotient.mk _ (lift s))).val.2 ∧
          let w := (c.model.ambientι.base z).val
          w 0 = stableFamilyMeridian (coreRadius : ℂ) s ∧ w 2 = basepoint.val

/-- Monodromy in `Γ` with the chosen marking. -/
def StableFamily.monodromy {g : ℕ} {r : ℝ} (F : StableFamily g r) : MappingClassGroup g :=
  QuotientGroup.mk' (innerAutSubgroup g) F.monodromyAut

/-- The marking-independent monodromy conjugacy class. -/
def StableFamily.monodromyClass {g : ℕ} {r : ℝ} (F : StableFamily g r) :
    ConjClasses (MappingClassGroup g) := ConjClasses.mk F.monodromy

/-- Smoothing exponent at a node. -/
def StableFamily.exponent {g : ℕ} {r : ℝ} (F : StableFamily g r) (i : F.nodes) : ℕ :=
  (F.nodeChart i).exponent