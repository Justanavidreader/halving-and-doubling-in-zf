# Lean development

**The formal proof covers ZF + CH + universal halving + failure of universal
doubling.** The entry point is [Answer.lean](Halving/Answer.lean).
Read these declarations in the order most relevant to the question.

| Theorem | Result |
| --- | --- |
| [`Halving.Model.not_provable`](Halving/Answer.lean) | No derivation in ZF of the implication from P to Q, allowing any number of free variables in a derivation |
| [`Halving.Model.exists_countable_model`](Halving/Answer.lean) | A countable nonempty structure in the language of membership satisfying the full theory |
| [`Halving.Model.full_consistency`](Halving/CH.lean) | Syntactic consistency of the full theory, including CH |
| [`Halving.Model.separation`](Halving/Separation.lean) | The separation without the extra CH conclusion |

None of these declarations assumes the continuum hypothesis, a model
of ZF, or a supply of matchings. The short last step is worth checking
together with the [halving and doubling formulas](Halving/Language.lean),
[infinitude](Halving/InfinityBasic.lean), [CH](Halving/CHLanguage.lean),
[ZF axiom schemes](OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean)
and [proof calculus](OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean).

The metatheory is Lean with its usual axioms. The consistency assertion
excludes a finite derivation of contradiction in the specified first-order
calculus. The countable structure comes from the formalized completeness
theorem and carries no claim of external well-foundedness. The paper
separately explains the relative consistency argument from the consistency
of ZF. This distinction matters when comparing consistency strengths.

## Build and check

Use Lean 4.36.0 with the version of Mathlib pinned in the manifest. With
Elan and Git installed, run the following commands here.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The first command downloads Mathlib's compiled cache. The checked-in
[OpenAI extract](OAI/README.md) supplies set-theoretic syntax, derivations,
forcing relations on names, the symmetric extension theorem and the
soundness argument. The [audit](Check.lean) inspects transitive axiom
dependencies and prints the key theorem signatures. Hypotheses in a
theorem signature matter even when the axiom check passes.

### Replaying the main results

To check the exported proof terms in a fresh kernel, use the following
commands in a shell with byte-preserving redirection. The export is about
106 MiB. The last command uses a separate kernel implementation.

```sh
lake env leanexport Halving.Answer -- Halving.Model.not_provable Halving.Model.full_consistency Halving.Model.exists_countable_model > halving.ndjson
lake env leanchecker --from-export halving.ndjson
lake env lean4lean --import halving.ndjson
```

Both replay checks accepted the export with Lean 4.36.0. They check the
proofs and the declarations they use. To check that the formal sentences
express the intended question, read the definitions linked above.

## Guide to the paper and the code

Use this table alongside the [PDF](../paper/Halving-and-doubling.pdf)
or the [LaTeX source](../paper/Halving-and-doubling.latex). The module
comments point back to the manuscript. Each row identifies the part
of the argument to check and the main inputs it uses.

| Paper | Lean entry points | What to verify |
| --- | --- | --- |
| §1, Theorem 1 | [Language](Halving/Language.lean), [InfinityBasic](Halving/InfinityBasic.lean), [Infinity](Halving/Infinity.lean) | The quantifiers range over internal sets. Infinitude uses closure under adjoining points and does not presume a countably infinite subset. |
| §2, Lemma 2 and Appendix A | [DiagramsCountable](Halving/DiagramsCountable.lean), [DiagramsExistence](Halving/DiagramsExistence.lean) | `diagram_lemma_countable_stages` supplies the category and stages under CH. `diagram_geometry` gives the ambient combinatorial version at continuum size without CH. |
| Appendix A.1–A.3 | [Merger](Halving/DiagramsMerger.lean), [insertion](Halving/DiagramsInsertion.lean), [limits](Halving/DiagramsLimit.lean), [iteration](Halving/DiagramsSteps.lean) | The arrow equations, prefix preservation and exact intersections enter the construction here. The continuum-size variant proves countability at limits by induction on the drop in level. |
| §3.1 and Appendix B | [Support](Halving/Support.lean), [action](Halving/SupportAction.lean), [symmetric ZF](OAI/SetTheory/PartitionConsistency/Forcing/SymmetricChoice.lean) | The actual group, normal filter, and the proof that the interpretation forces every ZF axiom and schema instance. |
| §3.2, Lemmas 3–4 | [Decision](Halving/LocalityDecision.lean), [intersection](Halving/LocalityIntersection.lean), [specialization](Halving/LocalityConcrete.lean) | The product proof uses forced equality on names. The rank estimate is essential to the local quotients. |
| §4 | [CyclesNames](Halving/CyclesNames.lean), [marker](Halving/CyclesMarker.lean), [motion](Halving/MotionTest.lean), [witness](Halving/Witness.lean) | Move unused markers at the same time as the input rotation. Only finitely many images need to be decided to contradict injectivity. |
| §5, (1)–(4) | [Density](Halving/DiagramsDensity.lean), [ideals](Halving/Ideals.lean), [stability](Halving/AssemblyStability.lean), [representatives](Halving/AssemblyRepresentatives.lean) | The support is chosen below a variable condition. Local representations agree under inclusion. One stronger first condition can fix an individual ideal. |
| §6.1, Lemma 5 | [Copying](Halving/Copying.lean), [profiles](Halving/CopyingProfiles.lean), [local tests](Halving/LocalityStage.lean) | Compare the two placements and the unchanged coordinate. The pointwise copying theorem needs the indicated tests and hits. |
| §6.2–6.3, Lemma 6 | [Group calculation](Halving/OrbitsGroup.lean), [parity](Halving/ConditionParity.lean), [enlargement](Halving/AssemblyEnlarge.lean) | The index counts the smaller orbits. For the direct forcing argument check the hypotheses on copies and the larger action on old representatives. |
| §7, Lemma 7, (6)–(7) | [Pair codes](Halving/CodesPairs.lean), [individual certificates](Halving/CodesSeal.lean), [fixed ideal](Halving/CodesRow.lean) | The same rotation must act on both names. A condition can certify the countably many readings used for a particular pair. |
| §7.1 | [Pointwise selection](Halving/OrbitsEdge.lean), [pairing under forcing](Halving/BooleanPairing.lean), [lifting to names](Halving/ConditionEdges.lean) | The second version uses a well-ordered greedy matching and inserts a remaining point into a countable sequence of edges. It avoids choosing an entire enumeration in advance. |
| §7.2, (8) | [Collecting edges](Halving/Graph.lean), [condition tests](Halving/ConditionAssembly.lean) | Verify that coverage, uniqueness and covariance of local edges suffice for an actual hereditarily symmetric graph. |
| §8 | [Model](Halving/Model.lean), [consistency](Halving/Consistency.lean), [separation](Halving/Separation.lean) | The two assertions concern the same system. The final theorem supplies the local coverage input. |
| §8, CH | [No new reals](Halving/CHReals.lean), [ordinals](Halving/CHOrdinals.lean), [blocks](Halving/CHBlocks.lean), [enumeration](Halving/CHEnumeration.lean), [CH](Halving/CH.lean) | One marker encodes a list of all reals indexed by an ordinal whose proper initial segments are countable. |

## Following the main proof

Start at the end in [Separation](Halving/Separation.lean).
It applies the symmetric-model soundness theorem to a single product
which forces all the ZF axioms and both additional sentences. The
[model](Halving/Model.lean) uses the continuum-sized diagram construction.
There is no need to assume CH in Lean. The positions have levels starting
at zero, so the construction permits extra singleton cycles there.
The obstruction works on arbitrarily high positive levels.

For universal halving, [Universal](Halving/Universal.lean) calls
[the actual copy construction](Halving/CopyLayoutPrepared.lean)
and [transport between arbitrary chosen positions](Halving/ConditionAssemblyPrepared.lean).
[Prepared](Halving/Prepared.lean) implements the selection of the two
successive supports in (1). [ConditionEnlarge](Halving/ConditionEnlarge.lean)
and [ConditionRich](Halving/ConditionRich.lean) use arbitrarily large finite
packets instead of selecting a single infinite list at the root.
[ConditionAssemblyCharts](Halving/ConditionAssemblyCharts.lean)
converts individual edge decisions into a coherent rule over all ideals.

The graph tests in §7.2 are expressed directly at forcing conditions.
[ConditionCodes](Halving/ConditionCodes.lean) chooses a least possible
code by strengthening. [ConditionEdges](Halving/ConditionEdges.lean)
requires even finite multiplicity only on the cone being used.
[ConditionParityStep](Halving/ConditionParityStep.lean) proves this
for proper ideals from [the two copy tests](Halving/CopyCert.lean)
and the action on old-marker names. [ConditionEdgesTransport](Halving/ConditionEdgesTransport.lean)
makes the choice commute with relabellings.

## Why the formal version gets CH

The paper starts in a choice ground satisfying CH. The formal construction
uses diagrams of size at most the ambient continuum and larger label
pools, keeping the bit positions indexed by the first uncountable ordinal.
The set of reals is unchanged in the symmetric interpretation. At a single
fixed label, split the bit positions into disjoint countable blocks. Every
condition leaves a fresh block for any specified ground real. This yields
a name for one relation whose sections exhaust the reals.

The first-order CH sentence uses a least inductive set N and an ordinal A
with every member injectable into N. For each subset of N there is a
section of the relation indexed by some member of A giving that subset.
In ZF, Cantor's theorem rules out countable A. The bound on its proper
initial segments then makes A the first uncountable ordinal. Choosing
least indices and using Cantor–Bernstein gives the usual CH formulation.

## Two useful comparisons

[CyclesExample](Halving/CyclesExample.lean) gives a shorter development
for a single matched set without two disjoint self-embeddings. It uses a
simpler diagram order. The universal theorem uses the full product.

[Reduction](Halving/Reduction.lean) retains a discarded approach for
comparison. Its `HasOrbitFamilies` premise is **false for the intended
product**, as proved in [SupportObstruction](Halving/SupportObstruction.lean).
That premise would require actual first-stage filters in the ambient
universe that give persistent answers for all names. One could then
construct a name depending on the chosen filter and defeat its decisions.
In the paper the names are already in the ground before the generic is
introduced. In the direct Lean approach the tests are indexed by forcing
conditions.

Classical choice is used in the ambient mathematics. It does not occur
among the internal axioms of the first-order theory.
