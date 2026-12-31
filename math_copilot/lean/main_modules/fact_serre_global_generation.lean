-- fact_serre_global_generation: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_serre_global_generation_40efaaee) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open PaperLib.AlgebraicGeometry (projectiveSpacePolyBasicOpen)
open IsLocalRing (CotangentSpace ResidueField maximalIdeal toCotangentSpace)
open TauCeti (dehomogenize)
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

instance ClosedSubvariety.locallyOfFiniteType_overComplex {V : Scheme.{0}}
    [V.Over (Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    [QuasiCompact (V ↘ Spec (.of ℂ))] (A : ClosedSubvariety V) :
    LocallyOfFiniteType (A.Z ↘ Spec (.of ℂ)) := by
  rw [← comp_over A.ι (Spec (.of ℂ))]
  infer_instance

instance ClosedSubvariety.quasiCompact_overComplex {V : Scheme.{0}}
    [V.Over (Spec (.of ℂ))] [LocallyOfFiniteType (V ↘ Spec (.of ℂ))]
    [QuasiCompact (V ↘ Spec (.of ℂ))] (A : ClosedSubvariety V) :
    QuasiCompact (A.Z ↘ Spec (.of ℂ)) := by
  rw [← comp_over A.ι (Spec (.of ℂ))]
  infer_instance

/-- The degree-`d` homogeneous forms whose projective vanishing loci contain the image
of `D` in projective space. -/
def hypersurfacePolynomialsThrough {N : ℕ} (X : ClosedSubvariety (projectiveSpace ℂ N))
    (D : ClosedSubvariety X.Z) (d : ℕ) : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
  {p | p.IsHomogeneous d ∧ ∀ y : D.Z.Analytification ℂ,
    X.ι (D.ι y.toScheme) ∉ projectiveSpacePolyBasicOpen ℂ N p}

/-- For a homogeneous polynomial `p` of degree `d`, this is the germ of the
restriction of `p / Zᵢ^d` to `X` at `x`. -/
noncomputable def projectiveChartPolynomialGerm {N : ℕ}
    (X : ClosedSubvariety (projectiveSpace ℂ N)) (x : X.Z)
    (i : Fin (N + 1)) (hx : X.ι x ∈ projectiveSpaceBasicOpen ℂ N i)
    (p : MvPolynomial (Fin (N + 1)) ℂ) : X.Z.presheaf.stalk x :=
  X.ι.stalkMap x ((projectiveSpace ℂ N).presheaf.germ
    (projectiveSpaceBasicOpen ℂ N i) (X.ι x) hx
    ((projectiveSpaceChartCommRingIso ℂ N i).hom (dehomogenize i p)))

/-- The common zero locus in `X(ℂ)` of the degree-`d` hypersurfaces containing `D`. -/
def hypersurfaceBaseLocus {N : ℕ} (X : ClosedSubvariety (projectiveSpace ℂ N))
    (D : ClosedSubvariety X.Z) (d : ℕ) : Set (X.Z.Analytification ℂ) :=
  {x | ∀ p ∈ hypersurfacePolynomialsThrough X D d,
    X.ι x.toScheme ∉ projectiveSpacePolyBasicOpen ℂ N p}

/-- The span of the differentials, computed as classes of the dehomogenized germs in
`𝔪 / 𝔪²`. The scalar field at a complex point is canonically `ℂ`. -/
noncomputable def hypersurfaceDifferentialSpan {N : ℕ}
    (X : ClosedSubvariety (projectiveSpace ℂ N)) (D : ClosedSubvariety X.Z)
    (d : ℕ) (y : D.Z.Analytification ℂ) (i : Fin (N + 1))
    (hy : X.ι (D.ι y.toScheme) ∈ projectiveSpaceBasicOpen ℂ N i) :
    Submodule (ResidueField (X.Z.presheaf.stalk (D.ι y.toScheme)))
      (CotangentSpace (X.Z.presheaf.stalk (D.ι y.toScheme))) :=
  Submodule.span _ (toCotangentSpace _ ''
    {g : maximalIdeal (X.Z.presheaf.stalk (D.ι y.toScheme)) |
      ∃ p ∈ hypersurfacePolynomialsThrough X D d,
        (g : X.Z.presheaf.stalk (D.ι y.toScheme)) =
          projectiveChartPolynomialGerm X (D.ι y.toScheme) i hy p})

/-- Serre's asymptotic global generation, in the form
`InvertibleSheaf.IsAmple.exists_forall_ge_isGloballyGeneratedOn_tensor_npow`,
applied to the ideal of `D` in projective space and the hyperplane bundle:
in all sufficiently large degrees the base locus is `D`, and the differentials
span the annihilator of `TₓD` in `Tₓ*X` on every standard chart at each smooth
point of `X` lying on `D`. The annihilator is the kernel of the map on cotangent
spaces induced by the closed immersion. -/
theorem serre_hypersurface_generation {N : ℕ}
    (X : ClosedSubvariety (projectiveSpace ℂ N)) (D : ClosedSubvariety X.Z) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      hypersurfaceBaseLocus X D d = D.complexPoints ∧
      ∀ (y : D.Z.Analytification ℂ),
        D.ι y.toScheme ∈ (X.Z ↘ Spec (.of ℂ)).smoothLocus →
        ∀ (i : Fin (N + 1))
          (hy : X.ι (D.ι y.toScheme) ∈ projectiveSpaceBasicOpen ℂ N i),
          ∀ l : CotangentSpace (X.Z.presheaf.stalk (D.ι y.toScheme)),
            l ∈ hypersurfaceDifferentialSpan X D d y i hy ↔
              CotangentSpace.map (D.ι.stalkMap y.toScheme).hom l = 0 := by
  sorry