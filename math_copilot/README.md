# MathCopilot
This folder is written by the MathCopilot server on each run; manual edits here are
overwritten. Files:

- `report.pdf` — the formalization report: the status of every statement, each background
  assumption beside an independent plain-language reading of its Lean, and the caveats.
  The same report, with the latest status and buttons to answer its questions, is on
  your MathCopilot dashboard.
- `autoformalization_status.tex` — feeds the status markers next to your `\autolabel`
  marks in the compiled paper. Read automatically by `mathcopilot.sty`; not for humans.
- `lean/<doc>_blueprint.lean` — the formalized blueprint of your paper: every statement
  as a Lean declaration, assumed background stated as `axiom`, and every remaining
  `sorry` an open proof obligation.
- `lean/<doc>_solved.lean` — the blueprint with the proofs found so far filled in, joined
  into one file for reading. What the server verified is the collection of per-node Lean
  modules, which one root file imports:
- `lean/<doc>_modules/` — the source of each node's module as Lean compiled it,
  `index.json` (which file is which node and module) and `manifest.json` (the Lean,
  Mathlib and library pins, and the hash of the compiled modules' archive, which you can
  download from the project's report page on your MathCopilot dashboard).
- `lean/lakefile.toml` + `lean/lean-toolchain` + `lean/lake-manifest.json` — the Lean
  project files, pinned to the exact commits of the project's libraries (Tau Ceti, CSLib, PaperLib) and the Mathlib they use, so you can
  check everything yourself: install elan
  (https://leanprover-community.github.io/get_started.html), then

      cd math_copilot/lean
      lake exe cache get
      lake build

`<doc>` is the .tex file each blueprint came from; a project with one paper has one of
each, and a single `report.pdf`.

## Libraries

This project uses Tau Ceti, CSLib, PaperLib beside Mathlib. `lake build` fetches them at the commits in `lean_env.json`, and building them runs their code on your machine. `lean/<doc>_solve_report.json` is the solve report, including which library declarations the checked proofs used (an unavailable query says so; it does not mean none were used).
