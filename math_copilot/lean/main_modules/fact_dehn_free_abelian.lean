-- fact_dehn_free_abelian: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_dehn_free_abelian_a0e43dfb) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

noncomputable def dehnMultitwist {g r : ℕ} (c : Fin r → Curve g)
    (m : Fin r → ℤ) : MappingClassGroup g :=
  (List.finRange r).foldr (fun i p => dehnTwist (c i) ^ (m i) * p) 1

theorem dehnTwist_commute_of_disjoint {g : ℕ} {c d : Curve g}
    (h : c.disjoint d) : Commute (dehnTwist c) (dehnTwist d) := by sorry

theorem dehnMultitwist_zero {g r : ℕ} (c : Fin r → Curve g) :
    dehnMultitwist c 0 = 1 := by sorry

theorem dehnMultitwist_add {g r : ℕ} (c : Fin r → Curve g)
    (hc : Pairwise fun i j => (c i).disjoint (c j)) (m n : Fin r → ℤ) :
    dehnMultitwist c (m + n) = dehnMultitwist c m * dehnMultitwist c n := by sorry

noncomputable def dehnMultitwistHom {g r : ℕ} (c : Fin r → Curve g)
    (hc : Pairwise fun i j => (c i).disjoint (c j)) :
    Multiplicative (Fin r → ℤ) →* MappingClassGroup g where
  toFun m := dehnMultitwist c m.toAdd
  map_one' := dehnMultitwist_zero c
  map_mul' m n := dehnMultitwist_add c hc m.toAdd n.toAdd

theorem dehnMultitwistHom_injective {g r : ℕ} (c : Fin r → Curve g)
    (hc : Pairwise fun i j => (c i).disjoint (c j)) :
    Function.Injective (dehnMultitwistHom c hc) := by sorry