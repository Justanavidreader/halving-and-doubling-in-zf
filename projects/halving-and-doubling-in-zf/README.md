# Halving and doubling infinite cardinals in ZF

[Read the paper (PDF)](paper/Halving-and-doubling.pdf) · [LaTeX source](paper/Halving-and-doubling.latex) · [Lean proof](lean/) · [Original question](https://mathoverflow.net/q/516973)

Suppose every infinite set splits into two equinumerous parts. Must each
infinite set split into two copies of itself?

**No.** Write $P$ for universal halving and $Q$ for universal doubling.
The paper proves the following relative consistency result.

$$
\mathrm{Con}(\mathrm{ZF}) \Longrightarrow \mathrm{Con}(\mathrm{ZF}+\mathrm{CH}+P+\neg Q).
$$

The [Lean formalization](lean/README.md) gives both a
[nonprovability theorem and a countable model](lean/Halving/Answer.lean).
The [full consistency theorem](lean/Halving/CH.lean) has no additional
hypotheses in Lean. The [guide](lean/README.md#guide-to-the-paper-and-the-code)
maps the paper to the code and explains differences between the proofs.

The witness is a union of finite cycles of unbounded power-of-two
lengths. The main challenge is to split **every** infinite set in the
symmetric model. Sections 5–7 explain how the construction does this
while preserving enough rotations to prevent doubling the witness.

The manuscript has not undergone external peer review. The Lean check
concerns the formal statements in the linked files. The paper explains
the separate metamathematical passage from the consistency of ZF.

## Research notes and workflow

The [two opening prompts](research/PROMPTS.md) illustrate how a research
assignment was framed and how much freedom the team was given.
The [standing protocol](../../workflow/research_handover/instruments/general_standing_protocol.md)
explains when to continue a line of attack, seek a challenge, change the
question or stop investing in a method. The [handover](../../workflow/research_handover/00_START_HERE.md)
describes the research roles. The [mathematical excerpt](research/RESEARCH.md)
contains the solution and is best read last if you want to try the problem.

See the [project notes](research/) for the source checks. The
[provenance notes](PROVENANCE.md) describe which records are included,
how AI was used and how the argument relates to earlier work.

## Building the paper

Run `tectonic paper/Halving-and-doubling.latex` from this directory,
or run pdfLaTeX twice on the source. All references are included in
the source file.

[All projects](../../README.md#projects) · [Shared workflow](../../workflow/)
