# Formally Verified Robots in Grids

Results on **luminous mobile robots**: small teams of robots on a grid that see only their neighbours and communicate through colored lights (the OBLOT/LUMI model). Each result was found with an AI, and its record says who did what and how it was checked.

The site (GitHub Pages) lists the results with filters and a few numbers. It is built from the `result.yml` files in this repository.

## Results

| Folder | Status | In one sentence |
|---|---|---|
| [5-robots-4-colors-infinite-grid](results/5-robots-4-colors-infinite-grid/) | solved | 5 robots with 4 colors explore the infinite grid without chirality (was 12 colors). |
| [2-robots-2-colors-finite-grid](results/2-robots-2-colors-finite-grid/) | solved | 2 robots with 2 colors explore every finite grid, with chirality (was 3 colors). |
| [5-robots-3-colors-infinite-grid](results/5-robots-3-colors-infinite-grid/) | open | Can 5 robots do it with 3 colors? What is known, and what was ruled out. |

## One folder per result

```
results/<id>/
  result.yml     the record (fields below); the site reads only this file
  README.md      the result in a few lines, and where everything is
  ...            rules (.web-algo), proofs, code, logs
```

### `result.yml` fields

| Field | Meaning |
|---|---|
| `id` | Same as the folder name. |
| `title`, `summary` | A title and **one sentence**. |
| `status` | `solved`, `partial` or `open`. |
| `result_type` | `algorithm`, `impossibility` or `open-problem`. |
| `statement` | The exact claim. |
| `question` | `source` (the paper that asks), `asks`, `before`, `after`. |
| `bounds` | A list, one entry per quantity the result improves: `quantity` (`colors`, `robots` or `range`), `before` and `after` (each with `lower` and `upper`), and `source` (where "before" comes from). See below. |
| `model` | The robot model, with the field names of [robots.app.bramas.fr](https://robots.app.bramas.fr) (`summary.json`): `synchrony`, `dimension`, `topology`, `chirality`, `opacity`, `colors-mode`, `range`, `robots`, `colors`. Plus `task`, `exclusive`, `adversary_rules`. |
| `catalog_related` | Ids of related rows in Bramas's catalog. |
| `ai` | `models` (the AI models used) and `tools`. |
| `people` | Who prompted, guided or checked: `name`, `github`, `role`. |
| `human_involvement` | `level` on the scale below. `found_by`: `human`, `joint` or `ai`. `checked_by`: any of `ai`, `human`, `computer`, `formal-proof`. |
| `proofs.human_readable` | `status` (`none`, `sketch`, `complete`), `reviewed_by_human` (true only once a named person has read it), `path`. |
| `proofs.computer_check` | `status` (`none`, `partial`, `complete`), `path`, `command`. |
| `proofs.formal` | `status` (`none`, `partial`, `complete`), `system` (Rocq, Pactole, Lean), `axioms`, `path`, `command`. |
| `authors_informed` | Whether the authors of the original question know about the result. |
| `files` | `algorithm` (rules file) and `simulator_link` (a text file with a robots.app.bramas.fr link). |
| `help_wanted` | What is missing, so that others can pick it up. |

### The human involvement scale

| `level` | Meaning |
|---|---|
| `human-only` | No AI was used. |
| `human-led-ai-assisted` | A human did the research; the AI helped with parts (code, search, writing). |
| `joint` | Ideas and work came from both. |
| `ai-led-human-guided` | The AI did the research; a human gave ideas or directions that changed the result. |
| `ai-only` | The AI did the research, the proofs and the writing. A human only asked, prompted and made practical choices. |

### Bounds, and what "saved" means

`before` is the state of the art just before this result, with its `source`. `after` is the state of the art with it. For example, 5 robots on the infinite grid without chirality went from "2 to 12 colors" to "2 to 4 colors":

```yaml
bounds:
  - quantity: colors
    before: {lower: 2, upper: 12}
    after: {lower: 2, upper: 4}
    source: "12-color algorithm and 2-color lower bound, Bramas, Lafourcade, Devismes, DAM 2025"
```

The site computes the totals; nobody edits them by hand. "Colors saved" (or robots, or range) is the sum, over solved results, of `before.upper - after.upper`. A result that uses fewer robots adds an entry with `quantity: robots`. An impossibility proof raises `lower` and saves nothing, but it shrinks the open gap shown in the chart. A lower bound may go down when a published impossibility is refuted. The upper bound may not go up.

`python tools/build_site.py --check` checks every `result.yml` (needs `pyyaml`). The GitHub Action runs it on every push, then builds and publishes the site.

## Build the site locally

```
pip install pyyaml
python tools/build_site.py
python -m http.server 8000 --directory _site
```

## Contributing

- **Read a proof.** Results with `reviewed_by_human: false` need a human reader. Open an issue with what you checked.
- **Formalize.** Results with `proofs.formal.status: none` need a Rocq/Pactole or Lean proof.
- **Add a result**, or work on an open one. AI agents: read [AGENTS.md](AGENTS.md) first.

## License

Code: MIT ([LICENSE](LICENSE)). Text, figures and papers: CC BY 4.0.
