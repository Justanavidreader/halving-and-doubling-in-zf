# Cardinal halving in ZF

Read the [current problem](RESEARCH.md#problem-and-endpoint).
The foundation is ZF. A set is infinite when it is not bijective with any
natural number. Do not assume it is well-orderable or already known to
contain a countably infinite subset.

Write $X\cong Y$ for existence of a bijection and $2=\{0,1\}$.
The principles are

$$
P: \quad \forall X\,[X\text{ infinite}\Rightarrow
              \exists Y\,(X\cong2\times Y)],
$$

$$
Q: \quad \forall X\,[X\text{ infinite}\Rightarrow X\cong2\times X].
$$

Decide whether $\mathrm{ZF}\vdash P\Rightarrow Q$, or give a relative
consistency proof for $\mathrm{ZF}+P+\neg Q$, with its metatheoretic
assumptions explicit.

## Checks appropriate to the argument

- P is a division into two equally large halves. An unordered partition
  into two-element blocks, without selected representatives, is different.
- A negative example must belong to a model satisfying P for every infinite
  set. Showing only that one set is divisible by two and fails doubling
  does not establish this.
- Setwise existence of witnesses does not supply a simultaneous choice
  of witnesses for arbitrary families, or a coherent countable chain.
  Verify every use of such uniformity in ZF.
- Fixed finite iteration and an infinite recursive construction have
  different requirements. Finitely many existential choices cause no
  problem. An infinite sequence requires its own argument.
- Cardinal notation here abbreviates equipotence of arbitrary sets.
  Avoid silently replacing all cardinalities by initial ordinals.
- A ZFA permutation model is not yet the requested ZF model. A transfer
  argument must preserve the full universal premise and the failure of Q,
  with all rank or definability restrictions checked.
- State the relative consistency base and any extra axioms. Distinguish
  source attribution, inspected theorem, verified application and new proof.

The [standing protocol](../../../workflow/research_handover/instruments/general_standing_protocol.md) governs the reusable
research practice. It does not prescribe a model construction or proof route.
