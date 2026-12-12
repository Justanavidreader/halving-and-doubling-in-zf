# Mathematics with Codex

This repository collects mathematical research projects carried out with
OpenAI Codex. Each project includes the mathematical work and a record of
how it was developed. The [research workflow](workflow/) is shared across
projects.

## Projects

### [Halving and doubling infinite cardinals in ZF](projects/halving-and-doubling-in-zf/)

If every infinite set can be split into two equally large parts, must
each infinite set split into two copies of itself?

**No.** Assuming ZF is consistent, the two principles can be separated
even when the continuum hypothesis holds. The paper constructs a
symmetric model, and the Lean development proves that the implication
is not derivable in ZF.

[Paper (PDF)](projects/halving-and-doubling-in-zf/paper/Halving-and-doubling.pdf) · [Lean proof](projects/halving-and-doubling-in-zf/lean/) · [Research notes and prompts](projects/halving-and-doubling-in-zf/research/) · [MathOverflow question](https://mathoverflow.net/q/516973)

## Research workflow

The [standing protocol](workflow/research_handover/instruments/general_standing_protocol.md)
describes how to develop competing approaches, check primary sources,
challenge an argument and decide when to change direction. The
[workflow guide](workflow/) explains how the research roles fit together
and how to adapt the instructions to a new problem.

For a worked example, start with the [two opening prompts](projects/halving-and-doubling-in-zf/research/PROMPTS.md).
The [provenance notes](projects/halving-and-doubling-in-zf/PROVENANCE.md)
describe the human and AI contributions and what was retained.
