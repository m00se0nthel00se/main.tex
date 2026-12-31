import Mathlib
set_option autoImplicit false

namespace McInterface
/-- The stub the interface twin is "proved" by. It is never permitted: anything resting on it
fails the axiom gate. -/
axiom stub.{u} {α : Sort u} : α
/-- `theorem_as_axiom name sig`: a theorem proved upstream, as an axiom of exactly its
statement. Lean elaborates `sig` as it would for `theorem name sig` — section variables,
`include`d hypotheses and instance binders included — then declares `name` as an axiom of that
type. Cite it like the theorem. -/
syntax (name := theoremAsAxiom) "theorem_as_axiom " declId declSig : command

open Lean Elab Command in
@[command_elab theoremAsAxiom] def elabTheoremAsAxiom : CommandElab := fun stx => do
  let id := stx[1]
  let sig := stx[2]
  let n := id[0].getId
  let rooted := n.getRoot == `_root_
  let bare := if rooted then n.replacePrefix `_root_ .anonymous else n
  let ns ← getCurrNamespace
  let full := if rooted then bare else ns ++ bare
  -- the twin is the declaration's own declId with the name swapped: universe binders stay
  let twin : TSyntax `Lean.Parser.Command.declId := ⟨id.setArg 0 (mkIdent (n ++ `mcInterface))⟩
  elabCommand (← `(theorem $twin:declId $(⟨sig⟩):declSig := McInterface.stub))
  let info ← getConstInfo (full ++ `mcInterface)
  liftCoreM <| addDecl (.axiomDecl { name := full, levelParams := info.levelParams,
                                     type := info.type, isUnsafe := false })

/-- `instance_as_axiom name sig`: an instance nobody has built yet, as an axiom of exactly its
type, registered as an instance. Lean elaborates `sig` as it would for `instance name sig` —
a stub-bodied definition twin in the same scope — then declares `name` as an axiom of that
type. A `scoped`/`local` kind and a `(priority := …)` are the instance's own. -/
syntax (name := instanceAsAxiom)
  "instance_as_axiom " Lean.Parser.Term.attrKind (Lean.Parser.Command.namedPrio)? declId declSig : command

open Lean Elab Command in
@[command_elab instanceAsAxiom] def elabInstanceAsAxiom : CommandElab := fun stx => do
  let kind ← liftMacroM <| toAttributeKind stx[1]
  let prio ← liftMacroM <| expandOptNamedPrio stx[2]
  let id := stx[3]
  let sig := stx[4]
  let n := id[0].getId
  let rooted := n.getRoot == `_root_
  let bare := if rooted then n.replacePrefix `_root_ .anonymous else n
  let ns ← getCurrNamespace
  let full := if rooted then bare else ns ++ bare
  let twin : TSyntax `Lean.Parser.Command.declId := ⟨id.setArg 0 (mkIdent (n ++ `mcInterface))⟩
  -- an instance is a definition to Lean's variable inclusion: the twin is one, with the
  -- instance's binders and type (a `def` takes an optional type where `instance` requires it)
  let optSig : TSyntax `Lean.Parser.Command.optDeclSig :=
    ⟨mkNode `Lean.Parser.Command.optDeclSig #[sig[0], mkNullNode #[sig[1]]]⟩
  elabCommand (← `(noncomputable def $twin:declId $optSig:optDeclSig := McInterface.stub))
  let info ← getConstInfo (full ++ `mcInterface)
  liftCoreM <| addDecl (.axiomDecl { name := full, levelParams := info.levelParams,
                                     type := info.type, isUnsafe := false })
  liftTermElabM <| Lean.Meta.addInstance full kind prio

/-- `def_as_axiom name sig`: a definition nobody has given a value yet, as an axiom of exactly
its type. Lean elaborates `sig` as it would for `def name sig` — a stub-bodied definition twin
in the same scope — then declares `name` as an axiom of that type. -/
syntax (name := defAsAxiom) "def_as_axiom " declId declSig : command

open Lean Elab Command in
@[command_elab defAsAxiom] def elabDefAsAxiom : CommandElab := fun stx => do
  let id := stx[1]
  let sig := stx[2]
  let n := id[0].getId
  let rooted := n.getRoot == `_root_
  let bare := if rooted then n.replacePrefix `_root_ .anonymous else n
  let ns ← getCurrNamespace
  let full := if rooted then bare else ns ++ bare
  let twin : TSyntax `Lean.Parser.Command.declId := ⟨id.setArg 0 (mkIdent (n ++ `mcInterface))⟩
  let optSig : TSyntax `Lean.Parser.Command.optDeclSig :=
    ⟨mkNode `Lean.Parser.Command.optDeclSig #[sig[0], mkNullNode #[sig[1]]]⟩
  elabCommand (← `(noncomputable def $twin:declId $optSig:optDeclSig := McInterface.stub))
  let info ← getConstInfo (full ++ `mcInterface)
  liftCoreM <| addDecl (.axiomDecl { name := full, levelParams := info.levelParams,
                                     type := info.type, isUnsafe := false })
end McInterface

