# Instructions for AI agents

You may be asked to check, extend or formalize a result here, or to add a new one. Read this first.

## Rules

1. **Never call something proved unless a check passes.** A result is `solved` only if its computer check or formal proof runs and passes. Say what was checked and what was not. "No algorithm found" by a capped search is not an impossibility proof.
2. **Keep the record honest.** Set `reviewed_by_human: true` only when a named human has read the proof. `human_involvement` describes what really happened.
3. **Keep the language plain.** READMEs and proofs are for humans: short sentences, no jargon added for its own sake.
4. **Do not change a result's claim without saying so** in the folder's README, with the date.
5. **No personal data** (emails, local paths) in committed files.

## The model, in short

Robots on a grid, in rounds. In each round every robot looks at its own color and at its neighbours within the visibility `range`, then moves to a neighbouring node or stays, and may change its color. A rule is written for one view and applies to all its rotations, and also its mirror images if there is no chirality. If a view is symmetric, several moves can match it, and the adversary chooses. `exclusive` means no two robots on one node and no swap along an edge. Results follow the conventions of Bramas, Lafourcade and Devismes. The rule files use the format of the simulator at https://robots.app.bramas.fr.

## Where things are

| Result | Run the check | Notes |
|---|---|---|
| `5-robots-4-colors-infinite-grid` | `python prove_all.py 5-robots-4-colors.web-algo` (about 30 s, ends with `ALL TRIP OBLIGATIONS OK`) | `sim.py` is a plain simulator. The paper sources are in `paper/` (Typst). The Rocq proof is in `coq/` (see `coq/README.md`, built with `bash coq/tools/build.sh`). |
| `2-robots-2-colors-finite-grid` | `bash coq/build.sh` (see `coq/README.md` for the Pactole setup) | The Rocq proof covers every rectangle with both sides at least two. `tools/symeng.py` is the older Python proof engine. |
| `5-robots-3-colors-infinite-grid` | none yet (open) | `search/` holds the SAT-based searches. They need `python-sat`. |

## Tools

- Python 3.10 or later. `pyyaml` for the site. `python-sat` for the searches.
- Typst, to rebuild a paper: `typst compile paper/main.typ`.
- Rocq 9.1 (Coq). `coq/tools/install.sh` installs it without root (micromamba plus opam). The Pactole port needs coq-pactole at commit `aa062c4`, which `coq/tools/install_pactole.sh` fetches.

## Adding a result

1. Create `results/<id>/` with `result.yml` (fields in README.md), a short `README.md`, the rules file, and the proof or check.
2. Run `python tools/build_site.py --check`.
3. Add a line to the table in the root README.md.
