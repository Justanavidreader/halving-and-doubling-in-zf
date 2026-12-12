# Halving and doubling infinite cardinals in ZF

[Read the paper (PDF)](paper/Halving-and-doubling.pdf) · [LaTeX source](paper/Halving-and-doubling.latex) · [Original question](https://mathoverflow.net/q/516973)

Suppose every infinite set splits into two equinumerous parts. Must each
infinite set split into two copies of itself?

The manuscript proposes a **negative answer**. Write $P$ for the first
statement and $Q$ for the second. The proposed result is

$$
\operatorname{Con}(\mathsf{ZF}) \Longrightarrow
\operatorname{Con}(\mathsf{ZF}+\mathsf{CH}+P+\neg Q).
$$

The witness is a union of finite cycles of unbounded power-of-two
lengths. The main challenge is to split **every** infinite set in the
symmetric model. Sections 5–7 explain how the construction does this
while preserving enough rotations to prevent doubling the witness.

The paper is a research manuscript. It has not undergone external peer
review. The [Lean proof of the separation](lean/Halving/Separation.lean)
checks syntactic consistency of ZF with universal halving and failure
of universal doubling. Its final declaration assumes neither CH nor
the existence of matching tables. The paper's additional conclusion
about CH inside the model is separate. See the [paper-to-Lean guide](lean/README.md)
for the exact statements, their interpretation and build instructions.

## Reading the research workflow

The [two opening prompts](workflow/PROMPTS.md) illustrate how a research
assignment was framed and how much freedom the team was given.
The [standing protocol](workflow/research_handover/instruments/general_standing_protocol.md)
explains when to continue a line of attack, seek a challenge, change the
question or stop investing in a method. The [handover](workflow/research_handover/00_START_HERE.md)
describes the research roles. The [mathematical excerpt](workflow/RESEARCH.md)
contains the solution and is best read last if you want to try the problem.

See [provenance](PROVENANCE.md) for the scope of the record, the use of
AI and the relationship to earlier work.

## Building the paper

Run `tectonic paper/Halving-and-doubling.latex` from this directory,
or run pdfLaTeX twice on the source. All references are included in
the source file.
