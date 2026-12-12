# Local tools and source access

## Choosing mathematical tools

Choose computational tools according to the mathematical objects, questions
and guarantees involved. A system's native representations, established
algorithms or specialist packages may simplify an investigation, expose
structure, or suggest an approach that is less apparent in a
general-purpose implementation.

Consider these possibilities as the work develops, especially when entering
an unfamiliar area, encountering a computational bottleneck, or moving from
numerical exploration to an exact or certified claim. Existing code, ease of
experimentation, performance, interoperability and the clarity of the
resulting argument all matter. A short Python calculation, a specialist
algebra system, and a small transparent certificate checker can each be
appropriate in different contexts.

The examples below are starting points. Broaden or combine them wherever
the mathematics suggests something useful, and reassess the choice when
the question changes.

| Mathematical purpose | Tools worth considering |
|---|---|
| Exact arithmetic, algebraic numbers, polynomial rings, polyhedra, combinatorics, interval or ball arithmetic | **SageMath**, including its integrated mathematical backends. [Sage tour](https://www.sagemath.org/tour.html) |
| Number fields, arithmetic, elliptic curves, modular forms and L-functions | **PARI/GP**, directly or through an interface. [PARI documentation](https://pari.math.u-bordeaux.fr/doc.html) |
| Polynomial ideals, elimination, Gröbner bases, singularities, modules and algebraic geometry | **Singular** and **Macaulay2**, with Macaulay2 particularly useful for resolutions and homological constructions. [Singular manual](https://www.singular.uni-kl.de/index.php/singular.pdf), [Macaulay2](https://macaulay2.com/index.html) |
| Symbolic algebra and real polynomial conditions with quantifiers | **REDUCE**, particularly **Redlog** for applicable real-algebraic decision and quantifier-elimination problems. [REDUCE](https://reduce-algebra.sourceforge.io/), [Redlog](https://www.redlog.eu/documentation/service.php?key=rlqe) |
| Differential equations, numerical continuation, bifurcation and substantial numerical experiments | **Julia** and relevant packages such as SciML/BifurcationKit, or **Octave** for matrix-oriented numerical work and existing MATLAB-compatible methods. [SciML](https://docs.sciml.ai/Overview/stable/), [BifurcationKit](https://bifurcationkit.github.io/), [Octave](https://octave.org/) |
| Quick symbolic checks, numerical exploration, plotting, data handling and connecting systems | **Python with SymPy, NumPy, SciPy and other appropriate libraries**, alongside specialist systems as useful. |

A Python-looking script may already use Sage or another specialist engine.
For example, Python code can use Sage's exact polyhedra and interval
arithmetic. Choose the mathematical objects and algorithms with attention
to their conventions, applicability and actual guarantees. Check which
engine the script invokes.

## Checking the local environment

Substitute authorized local paths for the placeholders below. Before a
run, check the required executable, backend, package environment and any
licence limits. Distinguish finding an executable, launching it, testing a
small calculation and validating the particular computation a claim needs.

| Local setting | What to verify |
|---|---|
| `<tool-path>` | Check the version and run a small exact example, such as a factorization or Gröbner basis. |
| `<environment>` | Check the runtime and package imports in the environment that will execute the calculation. |
| `<tool-path>` in a second runtime | Confirm any path translation and command aliases. Multiple installations may have different versions. |
| `<scratch-directory>` | Store temporary downloads, OCR output and rendered pages separately from durable research evidence. |

A version check alone leaves the mathematical functionality unverified.
Check conventions, available precision and the guarantees of the
algorithm. Keep numerical evidence distinct from proof. Research can
continue independently while a numerical experiment is being prepared.

## Source collections

Where supplied, use `<primary-pdf-library>` and `<additional-pdf-library>`
for original papers. They may be outside the checkout. Access to literature
remains subject to the agreement on research inputs.

Search authorized collections for original literature relevant to the
current question. Their contents need not be exhaustive or ranked.
Fetch primary sources elsewhere when needed and record access and the
passages actually read. Use `pdftotext` first when suitable. Inspect
rendered pages or use OCR when extraction loses formulas or structure.
Check load-bearing formulas against the original page.

The project's [source-access ledger](../README.md#project-files) records wanted
sources, access limitations and their resolution across the orchestrator,
root and subagents. Keep mathematical conclusions in the research account
and let the question guide further reading. See the
[standing protocol](instruments/general_standing_protocol.md#active-literature-work).
