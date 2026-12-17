# MathCopilot
This folder is written by the MathCopilot server on each run; manual edits here are
overwritten. Files:

- `report.tex` — the formalization report: the status of every statement, each background
  assumption beside an independent plain-language reading of its Lean, and the risk
  report. Compiles standalone: `lualatex report.tex` (xelatex also works). It is
  typeset here before you receive it; in the rare case that it will not compile, the
  same report is written as `report.md` instead.
- `autoformalization_status.tex` — feeds the status markers next to your `\autolabel`
  marks in the compiled paper. Read automatically by `mathcopilot.sty`; not for humans.
- `lean/<doc>_blueprint.lean` — the formalized blueprint of your paper: every statement
  as a Lean declaration, assumed background stated as `axiom`, and every remaining
  `sorry` an open proof obligation.
- `lean/<doc>_solved.lean` — the blueprint with the proofs found so far filled in.
- `lean/lakefile.toml` + `lean/lean-toolchain` + `lean/lake-manifest.json` — the Lean
  project files, pinned to the exact commits of the project's libraries (Tau Ceti, CSLib, PaperLib) and the Mathlib they use, so you can
  check everything yourself: install elan
  (https://leanprover-community.github.io/get_started.html), then

      cd math_copilot/lean
      lake exe cache get
      lake build

`<doc>` is the .tex file each blueprint came from; a project with one paper has one of
each, and a single `report.tex`.

## Libraries

This project uses Tau Ceti, CSLib, PaperLib beside Mathlib. `lake build` fetches them at the commits in `lean_env.json`, and building them runs their code on your machine. `lean/<doc>_solve_report.json` is the solve report, including which library declarations the checked proofs used (an unavailable query says so; it does not mean none were used).

## Draft in progress

The blueprint of `main` is still being drafted: some statements are not final yet, and the file may not build. No proofs are published until the draft is complete; the report says which statements are still in progress.
