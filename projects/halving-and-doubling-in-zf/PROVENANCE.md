# Provenance

The problem was posed by jiahui in [MathOverflow question 516973](https://mathoverflow.net/q/516973).
A human researcher selected the problem, provided the research protocol,
steered the investigation and requested simplification and formalization.
OpenAI Codex and delegated AI agents developed, challenged and revised
the mathematical argument and prepared the manuscript. Internal reviews
by AI agents are distinct from external mathematical peer review.

The paper adapts methods from OpenAI's [*The Partition Principle does not
imply Choice*](https://github.com/openai/math/tree/main/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026).
The [source notes](research/source_access_ledger.md)
describe the checks of the cited literature. The claims specific to
this manuscript are the responsibility of this project.

## What was retained

- The two opening messages selected by the researcher. Their wording,
  including the change to the initial reading restriction, is retained
  with redactions described in the [prompt file](research/PROMPTS.md).
- The working protocol and role descriptions, edited to remove personal
  details, local machine settings and references to omitted projects.
  The generic tooling guidance describes how to adapt the workflow.
- The [shared workflow](../../workflow/) separates the reusable instructions
  from the [project records](research/). The opening prompts retain the
  original file references.
- A revised account of the first problem and selected source checks.
  These reflect the outcome of the investigation. The prompts originally
  referred to an earlier state of the research.

This is a curated record. It omits other prompts, private conversations,
internal deliberations, histories of other projects, local PDF collections
and the original checkout history. Public author names, citations and
the public MathOverflow identifiers are retained for attribution.

## Lean sources

The [Lean guide](lean/README.md) maps the formal development to the paper
and identifies its remaining hypotheses. The third-party [OpenAI source
extract](lean/OAI/README.md) carries the upstream Apache-2.0 license.
It is pinned to an upstream revision and includes one combined, trimmed
file of general lemmas. The other project modules develop this paper's
arguments. The Lean checks run locally with Lean and Mathlib 4.36.0.
