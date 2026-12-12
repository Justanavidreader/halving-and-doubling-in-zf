# Cardinal halving and doubling in ZF

## Problem and endpoint

Work in pure ZF. Write $mX=m\times X$. Universal **labelled halving** $P=P_2$ says that every infinite $Y$ admits a bijection $Y\cong2B$ for some $B$, equivalently a pairing with a designated end in every pair. $\mathsf H(S)$ requires a separate such witness for each infinite subset of $S$. In $\mathsf H(\mathcal P(X))$ the members of a tested family may overlap. **Doubling** $Q(X)$ means an unrestricted bijection $X\cong2X$. Write $Q$ for doubling of every infinite set. [MathOverflow 516973](https://mathoverflow.net/questions/516973/if-every-infinite-cardinal-is-divisible-by-2-must-every-infinite-cardinal-k)

**Answer.** The implication fails relative to the consistency of ZF. The [symmetric model below](#a-symmetric-model-for-labelled-halving) gives

$$
\mathrm{Con}(\mathrm{ZF}) \Longrightarrow \mathrm{Con}(\mathrm{ZF}+\mathrm{CH}+P+\neg Q).
$$

In this model every infinite set has a labelled matching. On [one union of finite cyclic torsors](#the-set-that-cannot-double), even two disjoint self-embeddings are impossible. The model is built directly in pure set theory. The proof adapts the diagram method of [the Partition Principle preprint][PP26]. Its main additional steps are the [rotation stabilizer calculation](#rotation-actions-and-multiplicities) and the [simultaneous choice of equivariant matches](#assembling-a-supported-matching).

A **tower** $T(X)$ supplies $B_0=X,B_1,\ldots$ and one sequence of actual bijections $B_n\cong2B_{n+1}$. The $2^n$ points sharing $x$'s $B_n$-coordinate form $K_n(x)$. The row $\bigcup_nK_n(x)$ is identified by its address bits with one eventual-equality ($E_0$) class in $2^\omega$. Rows may repeat a class. Numbered finite flips act regularly on each row. $Q(X)$ supplies a constant tower.

## A symmetric model for labelled halving

**Theorem.** If ZF is consistent, so is pure ZF with $\mathrm{CH}+P+\neg Q$. The witness $X_*$ has no tower and is not divisible by three. The [standalone LaTeX paper](../paper/Halving-and-doubling.latex) gives the full proof, including the combinatorics of diagrams in Appendix A and the symmetric extension argument in Appendix B. Here is the construction and the argument for arbitrary ranks.

At an index of level $h$ put a cycle of order $2^h$. A marker of level $n$ specifies an origin modulo $2^{\min(h,n)}$ at every index simultaneously. Each support has bounded levels. A sufficiently high cycle can therefore still be rotated, which obstructs doubling. Increasing the marker level by one allows us to pair isomorphic orbits in any given set. The two difficulties are elements needing additional markers and the compatibility of choices on overlapping supports.

### Diagrams with levels

Work in a ground model $V$ of ZFC with CH. The construction adapts [*The Partition Principle does not imply Choice*, §§2–6][PP26]. We use two independent diagrams with a table relating them. Strict decreases of level in the defining relations and a recursion of length $\omega_1$ allow a short proof of the countability property needed for both representation and symmetry.

In a small category on the positive integers let $T_h$ consist of all arrows from $h$, with target at most $h$. Write $ab$ in traversal order, $a\preceq b$ for $ax=b$, and $\downarrow b$ for the prefixes of $b$. An ideal is a nonempty downward closed, upward directed set. The diagram lemma in the paper gives the following properties.

1. Left cancellation holds and no product of nonidentity arrows is an identity. Cones of extensions from the same source are disjoint or meet in the cone of a join. There are $\aleph_1$ arrows altogether, including $\aleph_1$ from $H$ to $h$ for any $H>h$.
2. Put finitely many copies of $T_{h_i}$ inside $T_H$ by left multiplication, for $H>\max_i h_i$. Between any pair prescribe either disjointness or identification of two cones with equal continuation, starting at arrows of the same target. If these prescriptions with equality already form an equivalence relation injective on each copy, there is such a placement with exactly those overlaps.
3. Fix $e_n:n+1\to n$. For $a:H\to n+1$, $b=ae_n$, and an ideal $U\subseteq\downarrow a$ of loops at $H$, there are $\aleph_1$ loops $v$ satisfying $vb=b$ and $\downarrow v\cap\downarrow a=U$. Whenever $z\preceq a$ and $z\notin U$, their join satisfies $z\vee v=b$. The cones of the loops meet pairwise exactly in the cone of $b$.
4. Every such ideal of loops is countable, even in an $\omega_1$-preserving forcing extension.

**Construction.** Start with the free category on the $e_n$. At countable stages repeat all requests for the second property and for insertion along a nondecreasing sequence of loop prefixes $1_H=n_0\preceq n_1\preceq\cdots\preceq a$. CH permits unboundedly many repetitions of every countable list of codes in $\omega_1$ stages. The steps preserve old comparisons, right factors, joins and disjointness. For amalgamations adjoin arrows from $H$ to the lower levels of the copies subject to their specified identifications. Each new word uses only one new arrow. It has an old prefix ending at $H$ followed by a position in the prescribed quotient of copies. Intersect cones in that quotient by first intersecting with the required overlap in each copy and then joining inside it.

For insertion write $n_i d_i=n_{i+1}$, $n_i c_i=a$. Add loops $p_i$ with $p_i=d_i p_{i+1}$, $p_i b=c_i e_n$ and take $v=p_0$. Modulo the first relations $xp_i$ is a letter $s=[x,i]$ in the direct limit under right multiplication by $d_i$. Write $k_s=xc_i$. The second relation reduces $s(bu)$ to $k_se_nu$. Since $b$ ends below $H$, no new letter can follow it. Only the last letter against the terminal old arrow can reduce, so reduced forms are unique. Old multipliers cancel by passing to a common stage. Prepending a letter either retains it or gives an old result by the displayed rule, with cancellation in both disjoint cases.

All words beginning with $s$ have the same old divisors, bounded by $k_s$. An extension that loses the first letter is old. If such an extension exists there is a least old extension $g(sY)$ strictly above $k_s$. Intersect the cone of the suffix $Y$ with that of $b$, first replacing a new suffix by its least old extension. If the intersection starts at $bu$, then $g(sY)=k_se_nu$. This computes joins for different first letters through their least old extensions. Equal first letters cancel. The old divisors of $v$ are exactly the prefixes of the $n_i$ and $g(v)=b$. Any later new divisor of $a$ compares with $v$ through its least old extension, preserving the prescribed intersections. See Appendix A for the normal form and join checks.

For countability let $U$ be a loop ideal below $a$. Close a countable stage $M$ containing $a$ under witnesses to failure of an arrow to bound $U$, by countably many enlargements. Every $M$-bound of $U\cap M$ thus bounds $U$. If $x\in U\setminus M$, then $x$ bounds $U\cap M$. Indeed at the insertion introducing $x$, its join with any member of $U\cap M$ is a loop and must retain the first letter. Iterate least old extensions to get the least $M$-extension $w$ of $x$, decreasing the stage of first appearance each time. Among $y\prec w$ bounding $U\cap M$ choose one appearing earliest, possible via $x$. It cannot be in $M$, by minimality of $w$. But at its insertion its first letter $s$ gives an earlier bound $k_s\prec g(y)\preceq w$, a contradiction. Thus $U\subseteq M$. Enumerating $U$ in the ground and taking successive joins now gives the sequence required for insertion.

### Forcing, supports and local names

Use disjoint sets $I_h,S_h$ of indices and markers, each of size $\aleph_2$ at every $h\ge1$, with unions $I,S$. Write $h(u)$ for the level of a label and $C_h=\mathbb Z/2^h\mathbb Z$. A diagram of level $H$ injects $T_H$ into the labels on its side respecting target levels. It extends its subdiagrams $r_z(x)=r(zx)$. The forcing $\mathbb D$ consists of pairs $r=(r_I,r_S)$ of ground diagrams with stronger conditions smaller. Write $I(r),S(r)$ for their ranges and $D_r$ for the union. Diagrams meeting pairwise in common subdiagrams or disjointly amalgamate, by property 2. One can include any ground set of at most $\aleph_1$ labels of bounded levels by amalgamating with an additional disjoint diagram filled with the missing labels. Placements of this size extend to permutations within levels and sides. One can also place any level $n$ diagram at $e_n$ by filling the remaining positions.

The independent countably closed forcing $R$ specifies countably many individual bits of Cohen subsets $a_u\subseteq\omega_1$ for $u\in I\sqcup S$ and entries $f(i,s)\in C_{\min(h(i),h(s))}$. The labels are distinct and every value at a given index and marker level occurs by density. Write $F,G$ for the generics of $R,\mathbb D$ respectively. Data on $r$ consist of label bits on $D_r$ and entries on $I(r)\times S(r)$.

Permutations within the individual pools act on both factors. Finite rotations in $A=\bigoplus_{i\in I} C_{h(i)}$ translate the entries at each index by the reduction of that coordinate, fixing diagrams and label bits. For their semidirect product a basic support requires pointwise fixation of a bounded-level label set of size at most $\aleph_1$, and zero rotation on a countable subset of its indices. These subgroups generate a normal filter. Evaluate hereditarily symmetric (HS) names for this system. An HS name is local at $r$ if literally fixed by permutations fixing $D_r$ pointwise. Its rotation exceptions lie within $I(r)$ since any exception outside can be moved off the original exceptional set by such a permutation. Every HS name becomes local on covering a support.

**Decision.** In $V[F]$, $r$ decides any ordinary $\mathbb D$-forcing assertion on names local at $r$ after evaluating the first factor. For contrary decisions, move one extension and its Cohen witness away from the other off $D_r$. The diagrams amalgamate and the witnesses are compatible, since entries with even one endpoint outside $D_r$ move away. Any witness for the decision restricts to $r$ by the same permutation argument.

**Intersection.** If $s,t\le r$ meet exactly at $r$ and local names $\sigma,\tau$ there agree at a common extension $v$, there is a representative local at $r$ of rank at most that of $\sigma$. Take $d\in F$ on $v$ witnessing equality. Mix translates of $\sigma$ under permutations fixing $D_r$ and rotations zero on $I(r)$, using the corresponding translates of $(d|s,s)$ as conditions for inclusion. This name is HS since on $I(r)$ only the exceptions of $\sigma$ and the indices in $d$ need be excepted. For two active copies disjoint off $r$, contradict an inequality witness by placing one fresh copy of $t$ and completing both placements to copies of $v$. The rotations can both be zero on the common $t$ copy, so the translated $\tau$ names coincide. The diagrams amalgamate and the Cohen conditions agree on their overlaps. For arbitrary overlap compare to a third independent copy. Thus the mixture agrees with $\sigma$ at $s$ and with $\tau$ at $t$ by decision.

### The set that cannot double

Put

$$
 Y_{i,k}=\{a_s:s\in S_h,\ f(i,s)=k\},\qquad
 X_*=\{(a_i,Y_{i,k}):i\in I_h,\ k\in C_h,\ h\ge1\}.
$$

Rotations send point names to those indexed by $k+g_i$. The whole set and the cycle successor have invariant names. A fixed $s\in S_1$ gives a halving by matching points with $k\bmod2=f(i,s)$ to their successors.

For an injection $2X_{\ast}\to X_{\ast}$ choose $q$ covering a support, let $n$ be the level of $q_S$ and choose $i$ above both levels of $q$. If an input at $i$ hits $j\ne i$, take a product condition $(d,r)$ forcing injectivity and this edge with $r\le q$. Rotate by $2^n$ at $i$, fixing the markers in $q_S$ and moving every other marker used by $d,r$ to a fresh place. The function and output names are fixed, and the input moves. The index diagrams coincide and the marker diagrams amalgamate over $q_S$. The rotation reduces to zero on every common entry. Thus compatible conditions force conflicting edges. Both copies of a nonempty finite cycle would have to inject into it.

For a single sequence of injective self-maps this holds on every sufficiently high cycle with one common bound. The bit flips from a tower have infinitely many distinct images of each point, so no tower exists. A trisection would give a permutation in cycles of length three, impossible on a cycle of size $2^h$.

### Ideals of conditions

Fix an arbitrary HS name $\tau$ with value $X$. Choose $p$ covering its support with both levels $n$, rotation exceptions $L\subseteq I(p)$, and $q$ with $p_c=(q_c)_{e_n}$ on both sides $c=I,S$. Such pairs occur densely with $p$ free to vary. In $V[F]$ let $X(r)$ for $r\le p$ consist of local HS names of name rank at most that of $\tau$ forced by $r$ to be members of $\tau[F]$ after first-factor evaluation, modulo equality forced there. This uses a ground set of candidates. Decision gives injective inclusions under strengthening, and evaluation in $G$ exhausts the actual members by covering the supports of active member names. For subdiagrams $s,t$ of a common $r$ extending $p$, intersection gives

$$
 X(s)\cap X(t)=X(s\cap t)\qquad\text{inside }X(r).
$$

The tables of membership and equality on $r$ and its subdiagrams extending $p$ are defined by the ground forcing relation from $F|r$ by decision. Bounded tests on these tables and ground lists are therefore witnessed by one condition in $F$ on $r$, even when they exclude all representatives on a given list.

For $r\le q$, $x\in X(r)$, let

$$
 \mathcal I(x,r)=\{t\le q:\exists s\ (r\le s\le q,\ t\le s,\ x\in X(s))\}.
$$

Intersection makes this an ideal and shows it is unchanged under strengthening, by intersecting any new representation with $r$. For $r\le t$ in an ideal $\mathcal I$, inclusion identifies the entire fibres of elements with that ideal, since each such element at $r$ already belongs to $X(t)$. Directedness makes all identifications canonical. Denote the resulting set by $X_{\mathcal I}$. For the largest ideal it is $X(q)$.

Minimize the sum of the two levels $h,m$ of $r\in\mathcal I$. Write $q_I=(r_I)_a$, $q_S=(r_S)_b$. The positions of the subdiagrams in $\mathcal I$ form a rectangle $U\times W\subseteq\downarrow a\times\downarrow b$ by intersection. Both factors are ideals of loops since neither level can decrease. Property 4 makes them countable. Thus there are only countably many conditions in $\mathcal I$ above $r$, cofinal by directedness. Take a cofinal sequence $r=r_0\le r_1\le\cdots$ of these. The sequence and hence the ideal are ground objects by countable closure of $R$.

### Rotation actions and multiplicities

Write $A_E$ for the direct sum on $E\subseteq I$ and $J=\bigcap_j I(r_j)$. At $r=r_j$ the rotations $K(r)=2^m A_{I(r)\setminus L}$ fix $\tau$ and all local data, hence act on $X(r)$ at the same $F$ by rotating representatives. Representation at each subdiagram is preserved by restricting the rotation. On $X_{\mathcal I}$ the action factors through $K=2^m A_{J\setminus L}$ since the finitely many coordinates outside $J$ disappear at a later term. A stabilizer in $K(r)$ is determined by its intersection with the countable subgroup on the representative's exceptional indices. This makes it a ground set, so its specification is a single bounded test.

**Copying lemma.** If $x\in X_{\mathcal I}$ cannot be represented after replacing one coordinate $r_c$ by $p_c$, then there are infinitely many distinct $K$-orbits in the same fibre. They can be taken with the same stabilizer as $x$ if $c=S$ or $x$ is $K$-fixed.

Indeed write $q_c=(r_c)_t$ and use property 3 for $t,e_n$ and the corresponding factor of $U\times W$. The loops $v$ give copies $(r_c)_v$ fixing $p_c$, pairwise meeting there. Keep the other side unchanged and realize the placements by permutations $\pi_v$ fixing $\tau$. The copies need only extend $p$. Take one condition $d\in F$ on $r$ witnessing membership, nonrepresentation after the replacement, the exact ideal of positions on the **unchanged** side and the stabilizer in $K(r)$. For infinitely many $v$ we have $\pi_v d\in F$ since for each finite $k$ the conditions extending $k$ copies with distinct indices are dense below their common restriction. The domains off that restriction are disjoint, so at each step only countably many copies can conflict with the current condition.

Include the translated representatives in $X(r)$. On the unchanged side their exact ideal follows by intersecting any representation with the copy and applying the test in $d$. On the copied side each allowed position contains the copy, and each forbidden one meets it only at $p_c$. Thus the ideal is unchanged. Equality between two copies even after rotation would give representation on the forbidden intersection. Marker permutations commute with $K(r)$, preserving the stabilizer. For a fixed point copied on the index side, test fixedness under all of $K(r)$, valid by restriction to $J$. It transports to the copy since the permutation fixes $L$, and rotations off the copy fix its name.

**Finite multiplicities.** In every proper ideal, at least one replacement fails for each element, since both together would give a representation at $p$ and hence $q$. If a stabilizer occurs on finitely many but at least one orbit, none of its points is fixed and every one is representable with marker diagram $p_S$, by the copying lemma. Thus $(r_I,q_S)\in\mathcal I$ and $m=n+1$. On the part representable with $p_S$ there is a larger action $H=2^n A_{J\setminus L}$, since these rotations preserve the data there and intersection tests the index ideal there. It extends the $K=2H$ action and preserves the given stabilizer. Each contributing $H$-orbit $H/D$ is nonsingleton and splits into $[H:D+2H]$ isomorphic $K$-orbits. This index is even since it is finite and $H/(D+2H)$ is a nonzero binary vector space. Indeed $H/D=2(H/D)$ would imply $H/D=2^h(H/D)=0$.

If $X$ is infinite, take $p,q\in G$ with $X(q)$ infinite. If initially $X(q)$ is finite, represent an outside element at $r\in G$ below $q$. A sufficiently late term of the sequence for its proper ideal is weaker than $r$, hence in $G$, and represents infinitely many elements by copying. Choose a new pair in $G$ below that term by density. At the largest ideal both levels are $n+1$, so $K$ is trivial and the multiplicity is infinite.

### Assembling a supported matching

The subgroup fixing $D_q$ with rotations zero on $L$ transports local classes from $F$ to $\gamma F$ by $`[\sigma]_r\mapsto[\gamma\sigma]_{\gamma r}`$. We need well-orders of the diagonal $K$-orbits of **pairs** in $X_{\mathcal I}$ preserved by transport. These also order the orbits of points via $(x,x)$.

Choose a ground representative ideal and cofinal sequence $(r_j)$ of minimum levels for each orbit of ideals under permutations fixing $D_q$. At a target ideal consider all transported sequences $(\pi r_j)$ from this representative. For each placement choose any $\alpha<\omega_1$ such that the pairs of generic root labels, truncated to $\alpha$, distinguish all conditions of the ideal above $\pi r_0$. These are countably many, with roots determining each subdiagram there. Record $\alpha$ and, for the two labels $u_j,v_j$ at the identities of $r_j$,

$$
 (a_{\pi u_j}|_\alpha,a_{\pi v_j}|_\alpha)_{j<\omega}.
$$

Two placements giving the same record agree eventually, since both sequences are eventually above the first term of the first one. Suitability of the cutoff is preserved by transport.

For a pair of points choose representatives at every $\pi r_j$ and pull the two names back by $\pi^{-1}$ to a tuple $\sigma_j$. Let $E_j\subseteq I(r_j)\setminus L$ be the countable set where an individual rotation changes a name literally. Read $z_j=(f(\pi i,\pi v_j):i\in E_j)$. The code consists of $\alpha$, the displayed sequence and the sequence of orbits

$$
 \{(g\sigma_j,z_j+\bar g):g\in A_{E_j}\},
$$

using coordinatewise reduction and the same rotation on both names. These are ground codes by countable closure. A common code forces agreement of placements on all labels of a late diagram and hence on its local names. Rotation preserves the exceptional set, so the actual vectors there agree. The rotation relating the tuples thus reduces to zero, giving a common $2^m$ rotation, which acts by restriction to $J$. Hence a code specifies at most one diagonal orbit in the fibre. Relabelling changes the placement, leaving the pulled-back names and readings unchanged. Rotations change both exactly as in the displayed orbit. Thus least codes in a fixed ground well-order give the required orders.

Pair the orbits with each given stabilizer by their order, using a fixed pairing of every infinite or even ordinal. For two paired orbits take the first diagonal orbit in their ordered product. This is the graph of an equivariant bijection since stabilizers agree. The result respects inclusions by the ideal identifications. At generics with $X(q)$ finite define the rule to give no edges. For each $r\le q$ put the canonical name of an ordered pair of representatives into the graph under $(d,r)$ whenever $d$ forces the edge test in $R$. Transport gives exactly the same test on the moved ground codes under $\gamma d$, so this graph name is literally invariant under the proposed subgroup and is HS. The truth lemma and decision on common strengthenings give the matching on all actual elements. The rank bound depended only on the input name, with no joint choice of matchings required.

**Consistency.** A supported name for a countable sequence of ordinals is decided term by term by its supporting diagram in $G$, so the sequence is in $V[F]$ and hence in $V$. Thus CH is preserved. Countable choice fails for the sequence $(\{a_s:s\in S_h\})_{h\ge1}$ by moving the chosen marker above a proposed support to a fresh label, moving all other off-support labels of the deciding condition to fresh ones as well. The resulting conditions amalgamate. This explains why [Holo's positive argument](https://mathoverflow.net/a/518059) does not apply. The ordinary internal-name interpretation of symmetric forcing applies over any countable model of ZFC with CH, including externally ill-founded ones. Use the constructible universe to obtain the stated consistency base.

### Lean verification of the separation

[The two main corollaries](../lean/Halving/Answer.lean) are nonderivability of $P\Rightarrow Q$ from ZF and existence of a countable membership structure satisfying the full theory. The [consistency theorem](../lean/Halving/CH.lean) uses the first-order membership calculus in the [OpenAI extract](../lean/OAI/README.md). The checked declarations have no extra hypotheses in Lean. The countable model comes from completeness and is not asserted externally well-founded. The [guide](../lean/README.md) maps the paper to the proof modules.

The formal construction uses a diagram category of size the continuum, with label pools of its successor size, and no ambient CH. It checks countability at limit stages using the finite drop in levels. Countable closure and locality decide an entire representation ideal by strengthening the first condition. Indeed any strictly growing sequence of ideals along a descending chain of length $\omega_1$ would have a union ideal whose countable cofinal sequence already occurs by a bounded stage. The matching on codes can be selected directly at conditions by a well-ordered greedy pairing and insertion of any remaining point into a countable sequence of reserved pairs. A uniform rule on all names evaluated against a family of actual filters in the ground would demand too much. A mixed name depending on one of those filters can alternate between the two ends of a chosen edge below every condition in the filter. The [formal obstruction](../lean/Halving/SupportObstruction.lean) rules out that auxiliary requirement. Decisions on individual names suffice.

The formal CH argument reads the bits of one label in disjoint countable blocks indexed by the ground $\omega_1$. Every ground real can be written into a fresh block, and every name for a real is densely equal to a checked ground real. Thus these blocks enumerate the reals. Each earlier ordinal still injects into $\omega$, and Cantor's theorem rules out countability of the indexing ordinal.

[PP26]: https://raw.githubusercontent.com/openai/math/main/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026/partition-principle-without-choice.pdf
