-- fact_curve_normalization: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_curve_normalization_49e9b8e4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff

/-- The normalization in the function field (the stalk at the generic point). -/
noncomputable abbrev projectiveCurveNormalizationMap (X : Scheme.{0}) [IsIntegral X] :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

/-- The canonical normalization of a projective complex curve is a regular curve
(`Scheme.IsCurveOver.isRegular_normalization` and `Scheme.IsCurveOver.isCurveOver_normalization`),
with a finite birational map to the original curve and smooth projective source.
The smoothness assertion is over the perfect base field `ℂ`. -/
theorem projective_curve_normalization (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [X.IsCurveOver ℂ]
    (hX : IsProjective (X ↘ Spec (.of ℂ))) :
    let f := X.fromSpecStalk (genericPoint X)
    let ν := projectiveCurveNormalizationMap X
    letI : f.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ (X ↘ Spec (.of ℂ))⟩
    IsRegular f.normalization ∧ f.normalization.IsCurveOver ℂ ∧
      IsFinite ν ∧ IsModification ν ∧
      Smooth (f.normalization ↘ Spec (.of ℂ)) ∧
      IsProjective (f.normalization ↘ Spec (.of ℂ)) := by sorry

/-- The analytification of the normalized projective curve is a compact Riemann surface.
The analytic-space isomorphism identifies both the point space and the holomorphic sheaf. -/
theorem projective_curve_normalization_riemann_surface (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [X.IsCurveOver ℂ]
    (hX : IsProjective (X ↘ Spec (.of ℂ))) :
    let f := X.fromSpecStalk (genericPoint X)
    letI : f.normalization.Over (Spec (.of ℂ)) :=
      ⟨projectiveCurveNormalizationMap X ≫ (X ↘ Spec (.of ℂ))⟩
    ∃ (_ : LocallyOfFiniteType (f.normalization ↘ Spec (.of ℂ)))
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace ℂ M)
      (_ : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ M),
      CompactSpace M ∧ T2Space M ∧ ConnectedSpace M ∧
      Nonempty (ComplexAnalyticSpace.ofManifold ℂ M ≅
        PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.analytifyScheme f.normalization) := by sorry

/-- On integral curves, a proper birational morphism is a modification. If both
curves are smooth, the morphism is an isomorphism. The curves need not be proper over ℂ. -/
theorem isIso_of_proper_birational_smooth_curves {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    [Smooth (X ↘ Spec (.of ℂ))] [Smooth (Y ↘ Spec (.of ℂ))]
    (hX : topologicalKrullDim (X : Type) = 1) (hY : topologicalKrullDim (Y : Type) = 1)
    (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] [IsModification f] : IsIso f := by sorry

/-- The open ball representing a disk germ in a complex coordinate. -/
noncomputable abbrev curveGermDisk (r : ℝ) : Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

noncomputable abbrev curveGermDiskSpace (r : ℝ) : ComplexAnalyticSpace :=
  ComplexAnalyticSpace.ofManifold ℂ (curveGermDisk r)

noncomputable abbrev curveGermDiskCenter {r : ℝ} (hr : 0 < r) : curveGermDiskSpace r :=
  ⟨0, Metric.mem_ball_self hr⟩

/-- Pullback on the local ℂ-algebras of an analytic-space morphism. -/
noncomputable def curveGermStalkPullback {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) (x : X) :
    letI : Algebra ℂ (Y.presheaf.stalk (f.toLRSHom.base x)) :=
      (Y.stalkComplexHom (f.toLRSHom.base x)).hom.toAlgebra
    letI : Algebra ℂ (X.presheaf.stalk x) := (X.stalkComplexHom x).hom.toAlgebra
    AlgHom ℂ (Y.presheaf.stalk (f.toLRSHom.base x)) (X.presheaf.stalk x) := by
  letI : Algebra ℂ (Y.presheaf.stalk (f.toLRSHom.base x)) :=
    (Y.stalkComplexHom (f.toLRSHom.base x)).hom.toAlgebra
  letI : Algebra ℂ (X.presheaf.stalk x) := (X.stalkComplexHom x).hom.toAlgebra
  exact { (f.toLRSHom.stalkMap x).hom with
    commutes' := fun c => congrArg (fun g : CommRingCat.of ℂ ⟶ X.presheaf.stalk x => g c)
      (ComplexAnalyticSpace.stalkComplexHom_naturality f x) }

/-- The normalization identifies the local ring of the branch with a subalgebra of
its normalized stalk. The codimension is taken over ℂ, not as a quotient ring. -/
def CurveGermHasFiniteNormalizationQuotient {X Y : ComplexAnalyticSpace}
    (f : X ⟶ Y) (x : X) : Prop :=
  letI : Algebra ℂ (X.presheaf.stalk x) := (X.stalkComplexHom x).hom.toAlgebra
  letI : Algebra ℂ (Y.presheaf.stalk (f.toLRSHom.base x)) :=
    (Y.stalkComplexHom (f.toLRSHom.base x)).hom.toAlgebra
  let φ := curveGermStalkPullback f x
  Function.Injective φ ∧ FiniteDimensional ℂ ((X.presheaf.stalk x) ⧸ φ.range.toSubmodule)

/-- Local representatives of the image of the disk map germ and its normalization.
The branch is a closed analytic subspace of an open neighborhood, with integral local
ring at its center and an isomorphism with the punctured normalization disk off the center.
The disk coordinate there is `τ`, so the normalized stalk represents `ℂ{τ}`.
After further shrinking the source, its image still agrees with the branch near `a(0)`;
no equality with the germ of the whole disk image is required. For manifold targets,
`ComplexAnalyticSpace.ofManifoldHomEquiv` converts `MDifferentiable` maps into these
morphisms. The Hausdorff hypothesis is the usual convention for complex analytic spaces. -/
theorem holomorphic_disk_image_normalization {X : ComplexAnalyticSpace} [T2Space X]
    (a : curveGermDiskSpace 1 ⟶ X)
    (ha : ¬ ∃ x : X, ∀ z : curveGermDiskSpace 1, a.toLRSHom.base z = x) :
    let D := curveGermDiskSpace 1
    let o := curveGermDiskCenter (by norm_num : (0 : ℝ) < 1)
    ∃ (U : Opens X.carrier) (B : ComplexAnalyticSpace) (i : B ⟶ X.restrictOpen U)
      (b : B) (W : Opens D.carrier) (ho : o ∈ W) (s : ℝ) (hs : 0 < s)
      (ν : curveGermDiskSpace s ⟶ B) (lift : D.restrictOpen W ⟶ curveGermDiskSpace s),
      Topology.IsClosedEmbedding i.toLRSHom.base ∧
      (∀ y : B, Function.Surjective (i.toLRSHom.stalkMap y).hom) ∧
      IsDomain (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) = 1 ∧
      ν.toLRSHom.base (curveGermDiskCenter hs) = b ∧
      lift.toLRSHom.base ⟨o, ho⟩ = curveGermDiskCenter hs ∧
      (i ≫ X.ofRestrictOpen U).toLRSHom.base b = a.toLRSHom.base o ∧
      D.ofRestrictOpen W ≫ a = lift ≫ ν ≫ i ≫ X.ofRestrictOpen U ∧
      IsProperMap ν.toLRSHom.base ∧ Function.Bijective ν.toLRSHom.base ∧
      CurveGermHasFiniteNormalizationQuotient ν (curveGermDiskCenter hs) ∧
      (∀ (V : Opens D.carrier), o ∈ V → ∃ N : Opens X.carrier,
        a.toLRSHom.base o ∈ N ∧
        (a.toLRSHom.base '' ((V : Set D) ∩ (W : Set D))) ∩ (N : Set X) =
          Set.range (i ≫ X.ofRestrictOpen U).toLRSHom.base ∩ (N : Set X)) ∧
      ∃ (P : Opens (curveGermDiskSpace s).carrier) (Q : Opens B.carrier)
        (e : (curveGermDiskSpace s).restrictOpen P ≅ B.restrictOpen Q),
        (P : Set (curveGermDiskSpace s)) = {curveGermDiskCenter hs}ᶜ ∧
        (Q : Set B) = {b}ᶜ ∧
        e.hom ≫ B.ofRestrictOpen Q = (curveGermDiskSpace s).ofRestrictOpen P ≫ ν := by sorry