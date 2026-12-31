-- def_teich_complex: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold MatrixGroups
open UpperHalfPlane MulAction TauCeti.SurfaceGroup

abbrev TeichmullerComplexModel (g : ℕ) := EuclideanSpace ℂ (Fin (3 * g - 3))

/-- The reference topological surface, with its marking from the reference Fuchsian group. -/
abbrev TeichmullerReferenceSurface (g : ℕ) (hg : 2 ≤ g) :=
  MulAction.orbitRel.Quotient (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) ℍ

/-- The universal covering projection of the reference surface. -/
def teichmullerReferenceProj (g : ℕ) (hg : 2 ≤ g) (z : ℍ) :
    TeichmullerReferenceSurface g hg :=
  Quotient.mk (MulAction.orbitRel (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) ℍ) z

/-- A conformal atlas on the reference surface represents the given marked Fuchsian
surface when a lift realizing the marking identifies its conformal uniformization. -/
def IsTeichmullerUniformization {g : ℕ} (hg : 2 ≤ g)
    (S : WeilPetersson.MarkedClosedSurface g)
    (X : PaperLib.Complex.TeichmullerSpace (TeichmullerReferenceSurface g hg)) : Prop :=
  ∃ c : PaperLib.Complex.ComplexSurfaceAtlas (TeichmullerReferenceSurface g hg),
    Quotient.mk (PaperLib.Complex.teichmullerSetoid _) c = X ∧
    ∃ f : ℍ ≃ₜ ℍ, WeilPetersson.IsOrientationPreservingHomeomorph f ∧
      (∀ (γ : TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) (z : ℍ),
        f ((γ : PSL(2, ℝ)) • z) =
          (S.marking (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv hg γ) : PSL(2, ℝ)) • f z) ∧
      letI := c.toChartedSpace
      MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
        (fun z : ℍ => teichmullerReferenceProj g hg (f.symm z))

/-- Complex conjugation transfers the real Möbius action to the lower half-plane.
The extension off that open half-plane is immaterial for its derivative there. -/
noncomputable def teichmullerBersLowerAction (γ : PSL(2, ℝ)) (w : ℂ) : ℂ :=
  if hw : 0 < (star w : ℂ).im then star (↑(γ • (⟨star w, hw⟩ : ℍ)) : ℂ) else 0

/-- Positively marked Riemann surfaces, represented by conformal atlases on the reference
surface modulo biholomorphism isotopic to the identity. -/
def TeichmullerMarkedRiemannSpace (g : ℕ) (hg : 2 ≤ g) : Type :=
  {X : PaperLib.Complex.TeichmullerSpace (TeichmullerReferenceSurface g hg) //
    ∃ S : WeilPetersson.MarkedClosedSurface g, IsTeichmullerUniformization hg S X}

/-- The conjugate of the base surface uses the lower half-plane. -/
def teichmullerBersLower : Set ℂ := {z | z.im < 0}

/-- A coefficient on the lower half-plane (extended by zero) of a holomorphic quadratic
 differential on the conjugate of the base surface. -/
def IsTeichmullerBersDifferential {g : ℕ} (S : WeilPetersson.MarkedClosedSurface g)
    (q : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ q teichmullerBersLower ∧
  (∀ z ∉ teichmullerBersLower, q z = 0) ∧
  ∀ (γ : S.group) (z : ℂ), z ∈ teichmullerBersLower →
    let m := teichmullerBersLowerAction (γ : PSL(2, ℝ))
    q (m z) * deriv m z ^ 2 = q z

/-- The Bers Schwarzian of a simultaneous uniformization with the base kept conformal
on the lower half-plane. The two conformal parametrizations intertwine the markings
with the same Möbius transformations. -/
def IsTeichmullerBersSchwarzian {g : ℕ} (S T : WeilPetersson.MarkedClosedSurface g)
    (q : ℂ → ℂ) : Prop :=
  ∃ f : ℂ ≃ₜ ℂ, ∃ h : ℂ → ℂ,
    Complex.IsQuasiconformalHomeomorph f ∧ DifferentiableOn ℂ f teichmullerBersLower ∧
    DifferentiableOn ℂ h {z | 0 < z.im} ∧ Set.InjOn h {z | 0 < z.im} ∧
    h '' {z | 0 < z.im} = f '' {z | 0 < z.im} ∧
    (∀ a : Orientable g 0, ∃ A : SL(2, ℂ),
      let denom := fun w : ℂ => A.val 1 0 * w + A.val 1 1
      let mob := fun w : ℂ => (A.val 0 0 * w + A.val 0 1) / denom w
      (∀ z : ℍ, denom (f (star (↑z : ℂ))) ≠ 0 ∧
        f (star (↑((S.marking a : PSL(2, ℝ)) • z) : ℂ)) = mob (f (star (↑z : ℂ)))) ∧
      (∀ z : ℍ, denom (h (↑z : ℂ)) ≠ 0 ∧
        h (↑((T.marking a : PSL(2, ℝ)) • z) : ℂ) = mob (h (↑z : ℂ)))) ∧
    ∀ z ∈ teichmullerBersLower, q z = PaperLib.Complex.schwarzian f z

/-- Standard complex structure, with the atlas specified by transport of Bers coordinates. -/
structure TeichmullerComplexStructure (g : ℕ) (hg : 2 ≤ g) where
  markedTopology : TopologicalSpace (TeichmullerMarkedRiemannSpace g hg)
  uniformization : @Homeomorph (WeilPetersson.TeichmullerSpace g)
    (TeichmullerMarkedRiemannSpace g hg) inferInstance markedTopology
  uniformization_spec : ∀ S,
    IsTeichmullerUniformization hg S (uniformization (WeilPetersson.mkTeichmuller S)).val
  bersChart : letI := markedTopology
    TeichmullerMarkedRiemannSpace g hg → OpenPartialHomeomorph
      (TeichmullerMarkedRiemannSpace g hg) (TeichmullerComplexModel g)
  bersChart_source : ∀ X, (bersChart X).source = Set.univ
  bersChart_spec : ∀ X, ∃ S : WeilPetersson.MarkedClosedSurface g,
    IsTeichmullerUniformization hg S X.val ∧
    ∃ L : LinearMap (RingHom.id ℂ) (TeichmullerComplexModel g) (ℂ → ℂ),
      Function.Injective L ∧ Set.range L = {q | IsTeichmullerBersDifferential S q} ∧
      ∀ Y (T : WeilPetersson.MarkedClosedSurface g), IsTeichmullerUniformization hg T Y.val →
        IsTeichmullerBersSchwarzian S T (L (bersChart X Y))
  chartedSpace : ChartedSpace (TeichmullerComplexModel g) (WeilPetersson.TeichmullerSpace g)
  transportedAtlas : chartedSpace.atlas =
    Set.range (fun X => uniformization.toOpenPartialHomeomorph.trans (bersChart X))
  isManifold : @IsManifold ℂ _ _ _ _ _ _ (modelWithCornersSelf ℂ (TeichmullerComplexModel g))
    ⊤ (WeilPetersson.TeichmullerSpace g) _ chartedSpace

/-- The standard Bers–Ahlfors complex structure on the existing Fricke topology. -/
noncomputable def teichmullerComplexStructure (g : ℕ) (hg : 2 ≤ g) :
    TeichmullerComplexStructure g hg := sorry

/-- Install this charted space locally when working on Teichmüller space. -/
@[instance_reducible] noncomputable def teichmullerChartedSpace (g : ℕ) (hg : 2 ≤ g) :
    ChartedSpace (TeichmullerComplexModel g) (WeilPetersson.TeichmullerSpace g) :=
  (teichmullerComplexStructure g hg).chartedSpace

/-- The holomorphic transition property for the standard atlas. -/
theorem teichmullerIsManifold (g : ℕ) (hg : 2 ≤ g) :
    @IsManifold ℂ _ _ _ _ _ _ (modelWithCornersSelf ℂ (TeichmullerComplexModel g))
      ⊤ (WeilPetersson.TeichmullerSpace g) _ (teichmullerChartedSpace g hg) :=
  (teichmullerComplexStructure g hg).isManifold