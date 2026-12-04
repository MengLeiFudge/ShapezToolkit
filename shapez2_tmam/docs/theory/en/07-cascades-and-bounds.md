# TMAM Theory VII: Extremal Mechanisms and Operation Lower Bounds

**Abstract.** This paper studies consecutive settlement passes, shortest tail operations, and spatial lower bounds. A staircase crystal-frame family with $n=4k+6$ and $H=6k-1$ forces arbitrarily many settlements. At $k=3$ the `18q17l` cascade loses crystals in batches $18 \to 12 \to 6 \to 0$. Eight quadrants suffice at arbitrary depth, and the minimum even width is six. Count pin pushes $P$ and single-layer stacks $S$ after the last swap. The four-quadrant twelve-layer target $T_2$ has the unique shortest word $PSP$. The words $PS^k$, $PS^kP$, $PS^kPP$, $PPP$, $PS^aPS^b$, and those of the four-window family are likewise unique over all legal starts, cuts, and feeds. At four quadrants, a unique shortest word starting with $P$ and having a stack between consecutive pins uses at most **$8$** pins. If $m$ columns record distinct top-contact rounds through a lowest surviving crystal at layer $p+2$ above $r$ pins and one ordinary cell, at least $4m$ quadrants are required. Per-layer independent sets and cross-layer cut sets refine this bound.

**Keywords:** domino cascade; `18q17l` instance; forced operation words; rearrangement across $\mathrm{L}$; alternating eight-pin bound; landing records; $4m$ width lower bound

## Descent Cascades of Arbitrary Round Counts

Let $c(X)$ be the crystal count of state $X$, let $F$ be the single-settlement operator of Theory I, and let $d(S)$ be the least nonnegative integer $r$ with $F^{r+1}(S)=F^r(S)$, that is, how many rounds of descent that genuinely change cell positions remain from $S$. In the game one application of $F$ can be triggered by "stacking one pure crystal layer": every crystal of a single-layer feed shatters on its first descent and adds no ordinary cell or pin ([`Rules.stack`](../../../synthesis/physics.py#L171-L175)). This section turns that count into a family that grows without bound.

**Theorem 1.1 (Attainable bound for cascades of arbitrary rounds).** For every integer $k \ge 1$, when $n=4k+6$ and $H=6k-1$ there is a manufacturable start $S$ whose preparation and cascade share the same $n$ and $H$, and

$$c(F^t(S)) = 6(k-t), \quad 0 \le t \le k, \qquad F^{k+1}(S) = F^k(S).$$

$k=3$ is the three-round cascade at eighteen quadrants and seventeen layers ([Volume 05 Section 1](../../proofs/05-cascades.md#s05-01)).

### Staircase Crystal Frames and Staggered Interlocking

Number the levels $j$ from $1$ to $k$ top to bottom. Level $j$ has base layer $h_j=2+6(k-j)$, right crystal pillar column $r_j=2j+2$, inner ordinary block column $b_j=2j$, and the left crystal pillar fixed at $q_0$. Each level occupies three layers: layer $h_j+2$ holds crystals at $q_0$ and $q(r_j)$ plus ordinary cells at $q(b_j)$ and $q(b_j+1)$, layer $h_j+1$ holds crystals at $q_0$ and $q(r_j)$ plus an ordinary cell at $q(b_j)$, and layer $h_j$ holds crystals at $q_0$ and $q(r_j)$ plus the base strip from $q_1$ to $q(r_j-1)$. The base strip and the caps connect the two three-crystal pillars into the frame $G_j$, and the single ordinary cell at $q(b_j)$ on the middle layer is the independent group $B_j$; the caps of $G_j$ are blocked by $B_j$, and $B_j$ is blocked in turn by the base strip of $G_j$, so every level is a non-grounded interlocking ring. One empty row separates consecutive levels, and each non-top level adds two ordinary cells at $q_0$ on layers $h_j+3$ and $h_j+4$: they stand on the top crystal of their own frame, one empty layer away from the frame above, and the ground takes only the two cells at $q_0$ and $q(2k+2)$. All frames block each other and the whole shape $D$ is stationary: $F(D)=D$.

The figure below shows the bottom two levels of $D$ at $k=3$ ($j=3$ on `z2` to `z4`, $j=2$ on `z8` to `z10`; $j=1$ sits on `z14` to `z16` with the same shape, two columns narrower on each side). The $18$ crystals split into three groups of six.

```shapegrid
width: 330pt
meta: n = 18 (q0–q8 shown only), H = 17 (z0–z12 shown only)
caption: The stable preparation shape D at eighteen quadrants and seventeen layers (bottom two levels shown): each level forms a frame out of the three-crystal pillars of both walls, the base strip, and the caps, the single middle ordinary cell is an independent group, and the two hold each other suspended; the top filler cells rejoin the frame above only along q0
title: Levels j=3 and j=2 of the stable preparation shape D
wrap: off
cols: q0 q1 q2 q3 q4 q5 q6 q7 q8
z12: N  .  .  .  .  .  .  .  .
z11: N  .  .  .  .  .  .  .  .
z10: C  .  .  .  N  N  C  .  .
z9: C  .  .  .  N  .  C  .  .
z8: C  N  N  N  N  N  C  .  .
z7: .  .  .  .  .  .  .  .  .
z6: N  .  .  .  .  .  .  .  .
z5: N  .  .  .  .  .  .  .  .
z4: C  .  .  .  .  .  N  N  C
z3: C  .  .  .  .  .  N  .  C
z2: C  N  N  N  N  N  N  N  C
z1: .  .  .  .  .  .  .  .  .
z0: N  .  .  .  .  .  .  .  N
note: z5, z6 and z11, z12 of q0 are filler cells standing on their own frame, one empty layer away from the frame above
```

Stacking one single-cell ordinary feed onto $q_1$ gives $S$: it lands on the base strip of level $1$ and is simultaneously adjacent to the middle crystal of $q_0$ and to $B_1$ of $q_2$. That stack still settles under the old grouping, so no crystal moves. Only the next $F$ judges the merged group to have no support below outside the group and shatters the six crystals of level $1$ as one batch. The old base strip $I_j=q_1$ to $q(2j+1)$ falls toward the next level, stops on $h_{j+1}+1$, touches the middle crystal of $q_0$ on the next level at its left end and $B_{j+1}$ at its right end, and thereby establishes the same connection for the next round. All remaining fragments are held above by the base strip or the caps of the next level, and the filler cells of $q_0$ descend only within their own column. Induction over the rounds gives the counts of Theorem 1.1.

| Stage | Crystals left | Result of this round |
|---|---:|---|
| $S$ | 18 | top level already connected, not yet regrouped |
| $F(S)$ | 12 | top level shatters, the $q_1$–$q_3$ strip lands on layer 9 |
| $F^2(S)$ | 6 | middle level shatters, the strip lands on layer 3 |
| $F^3(S)$ | 0 | bottom level shatters, all ordinary cells settle |
| $F^4(S)$ | 0 | identical to $F^3(S)$ |

### Manufacturing Certificate and the Three-Round Representative

$D$ occupies only $q_0$ to $q_8$, inside the standard half-plane of $18/2=9$ columns. After checking the column conditions item by item, peel from the left with the recursive outer scaffold: deleting the rightmost column adds a full-height ordinary pillar on the left, every retained left crystal pillar and base strip attaches to it, the single middle ordinary cell is carried by the base strip, and once the right pillar is gone the residual cap has already moved out together with $q(b_j)$. Every intermediate half-shape is therefore stationary, and reversing the recovery gives a manufacturing tree within the same $n$ and $H$ without an auxiliary tower taller than $H$ in the preparation ([18q17l representative](../../../examples/18q17l-cascade/README.md)). The code below is the actual generator of the whole waterfall in the repository ([`cascade_example`](../../../synthesis/cascade_example.py#L19-L53)).

```python
# File: shapez2_tmam/synthesis/cascade_example.py :: cascade_example (L19–L53)
def cascade_example() -> Example:
    rules = Rules(18, 17)
    constructor = Constructor(rules)
    builder = constructor.builder
    cells = {(0, 0): "Su", (0, 8): "Su"}          # the two ground bases
    for j in range(1, 4):                          # three frames, top to bottom
        bottom, right, inner = 20 - 6 * j, 2 * j + 2, 2 * j
        for z in range(bottom, bottom + 3):
            cells[z, 0] = cells[z, right] = "cr"   # three crystals per wall
        for q in range(1, right):
            cells[bottom, q] = "Su"                # base strip holds both walls
        cells[bottom + 1, inner] = "Su"
        cells[bottom + 2, inner] = cells[bottom + 2, inner + 1] = "Su"
        if j > 1:                                  # filler to the level above
            cells[bottom + 3, 0] = cells[bottom + 4, 0] = "Su"
    prepared = constructor.half(rules.fold(cells))  # half-shape certificate (D)
    trigger = builder.base(tuple("Su" if q == 1 else EMPTY for q in range(18)))
    result = builder.apply("stack", prepared, trigger)
    pure_crystal = builder.apply(
        "crystal", builder.base((PIN,) * 18), parameter="r")
    for _, remaining in ((1, 12), (2, 6), (3, 0)):
        result = builder.apply("stack", result, pure_crystal)
        count = sum(cell[0] == "c" for row in result.result.layers
                    for cell in row)
        assert count == remaining, "crystal count disagrees with the proof"
```

The code checks the total crystal count at every step and aborts the export if it deviates from $18 \to 12 \to 6 \to 0$. The preparation first comes from `Constructor.half`, which gives a real half-shape recipe ([`construct.py` L31–L51](../../../synthesis/construct.py#L31-L51)), and then receives the trigger feed; each of the three pure crystal feeds triggers one $F$, and every intermediate product is written to disk.

### Space Compression and the Six-Quadrant Width Lower Bound

The same phenomenon tolerates a narrower disc in exchange for a taller preparation. The table summarizes the parameters of the families and their $k=3$ representatives, with the initial crystal count obtained from each family's counting formula.

| Construction | Quadrants $n$ | Height $H$ | $k=3$ | Initial crystals |
|---|---:|---:|---:|---:|
| Frame widened per level | $4k+6$ | $6k-1$ | 18q17l | 18 |
| Two halves swapped with a mutually blocking top ring | $4k+8$ | $5k+6$ | 20q21l | 40 |
| Staggered single chain | $2k+6$ | $5k+1$ | 12q16l | 18 |
| Same-column reuse | 8 | $6k-1$ | 8q17l | $7k-1$ |
| Six-quadrant three-column half-shape | 6 | $8k$ | 6q24l | $10k-1$ |

The two-half family keeps four crystals at the top, so its crystal count converges as $40 \to 28 \to 16 \to 4$; the same-column reuse family buries one crystal in the base strip of every higher level, the base strip breaks into three pieces when that crystal shatters, and the single-cell piece passes exactly through the gap in the cap of the next level, so all levels share one descent channel, the width drops to a constant eight, and the price is one extra layer per level ([Volume 05 Sections 3 and 4](../../proofs/05-cascades.md#s05-03)). The six-quadrant family uses ten crystals per level and nine in the lowest level, giving the counts $9,0$, $19,9,0$, and $29,19,9,0$ for $k=1,2,3$.

The width direction admits a strict even lower bound. All manufacturable outputs at two and four quadrants belong to the support closure class $\mathcal{K}$ and are stable after one settlement (four quadrants in Theory I, Theorem 5.1; two quadrants in the [Volume 03 two-quadrant criterion](../../proofs/03-general-construction.md#s03-05)), so $d(S)\ge1$ forces $n \ge 6$; the six-quadrant construction attains this bound, hence

$$n_{\min}(k)=6, \qquad 3 \le H_{\min}(k) \le \min(6k-1,\,5k+1).$$

The only height lower bound independent of $k$ is $H \ge 3$, and the minimum common height together with the joint width-height optimum remain open ([Volume 05 Section 5](../../proofs/05-cascades.md#s05-05)). The strength of these statements also deserves care: the families above prove the number of settling rounds of a given start, not that the final shape needs at least $k$ descents along every manufacturing route.

## Globally Forced Operation Words: Constraints That Hold Across Starts

Call the processing spine after the last swap the tail; manufacturing of both halves, the cut direction, and all feeds count as preparation and cost no steps, and rotations are absorbed into the start and the feed orientations. The tail contains only two kinds of operations: $P$ for one pin push and $S$ for one single-layer stack. Crystals that the target must keep until the end state are surviving crystals, crystals prepared for a top-contact round are auxiliary crystals, and their fusion component is an auxiliary component. If all shortest tails of a target share one $P/S$ string, that string is the unique shortest word; proving only that "no route avoids some stage" is stage necessity, weaker than a unique shortest word, and the two kinds of conclusion are not interchangeable.

### The PSP of the Twelve-Layer Target T₂

**Theorem 2.1 (Unique shortest word for the four-quadrant $T_2$).** Every legal tail of the twelve-layer target $T_2$ contains at least two pin pushes, and a tail with exactly two of them carries at least one single-layer stack between them; an explicit route attains the lower bound, so the shortest word is uniquely $PSP$ ([Volume 06 Section 1](../../proofs/06-forced-words.md#s06-01), [one-pin exclusion](../../proofs/06-forced-words.md#s06-02), [consecutive-two-pin exclusion](../../proofs/06-forced-words.md#s06-03)).

The next three figures show, at $H=12$, the three operations that lead from source $D_1$ to $T_2$. The first pin push deletes the auxiliary tower of $q_0$ on `z7` to `z11` by top contact; `z1` to `z4` of $q_1$ and `z4` to `z10` of $q_2$ are the auxiliary components deleted by the second pin push; and the ordinary cell on top of the pin chain of $q_3$ is an old roof that must already be in place.

```shapegrid
width: 260pt
meta: H = 12
caption: the first pin push deletes the auxiliary tower of q0 and leaves room for the mid-section feed
cols: q0 q1 q2 q3
z11: C . . .
z10: C . C .
z9: C . C .
z8: C . C N
z7: C N C P
z6: N . C P
z5: C P C P
z4: N C C P
z3: N C . C
z2: . C N C
z1: N C N .
z0: . N N N
VVV Pin + F
cols: q0 q1 q2 q3
z11: . . C .
z10: . . C .
z9: . . C N
z8: . N C P
z7: N . C P
z6: C P C P
z5: N C C P
z4: N C . C
z3: . C N C
z2: N C N .
z1: . N N N
z0: . P@new P@new P@new
```

```shapegrid
width: 260pt
meta: H = 12
caption: a single-layer pair of ordinary cells lands on q0 and q1, presetting the target top strip for the final pin push
cols: q0 q1 q2 q3
z11: . . C .
z10: . . C .
z9: . . C N
z8: . N C P
z7: N . C P
z6: C P C P
z5: N C C P
z4: N C . C
z3: . C N C
z2: N C N .
z1: . N N N
z0: . P P P
---
cols: q0 q1 q2 q3
z11: . . . .
z10: . . . .
z9: . . . .
z8: . . . .
z7: . . . .
z6: . . . .
z5: . . . .
z4: . . . .
z3: . . . .
z2: . . . .
z1: . . . .
z0: N@2 N@2 . .
MERGE Stack + F
cols: q0 q1 q2 q3
z11: . . C .
z10: . . C .
z9: N@2 N@2 C N
z8: . N C P
z7: N . C P
z6: C P C P
z5: N C C P
z4: N C . C
z3: . C N C
z2: N C N .
z1: . N N N
z0: . P P P
```

```shapegrid
width: 260pt
meta: H = 12
caption: the second pin push deletes the remaining auxiliary component and yields the target
cols: q0 q1 q2 q3
z11: . . C .
z10: . . C .
z9: N N C N
z8: . N C P
z7: N . C P
z6: C P C P
z5: N C C P
z4: N C . C
z3: . C N C
z2: N C N .
z1: . N N N
z0: . P P P
VVV Pin + F
cols: q0 q1 q2 q3
z10: N N . N
z9: . . . P
z8: N . . P
z7: C . . P
z6: N . . P
z5: N . . C
z4: . N N C
z3: . P N .
z2: . N N N
z1: . P P P
z0: N P@new P@new P@new
```

Why can the middle stack not be dropped? The top strip and the old roof must already be in place before the final pin push, and they block every channel for later downward feed. Target ordinary cells of the upper part, if they come from before the first pin push, are blocked wholesale by the auxiliary tower of $q_0$; if they are added after both pin pushes, the feed block carrying $q_3$ is pushed to a higher layer by the old roof, feed occupying only $q_0$ and $q_1$ lands one layer lower, and feed carrying $q_2$ leaves an extra cell in a row where the target is empty. Preloading a spacer and deleting it later does not help either, since the spacer stays in a target position forever. The opposite direction is locked the same way: the auxiliary component that holds the low suspended ordinary cell touches ground, stacking can neither bring in nor delete a surviving crystal, and only the top-contact fusion of a pin push removes it as a whole; that component must also stay below the top layer in the start, so the first pin push is necessarily a deep top-contact deletion.

### Parameter Families with an Internal Window and a Final Lift

Lengthening the internal window of $T_2$ gives the four-quadrant target family $W_k$ at common height $H=k+11$: every legal tail uses at least two pin pushes and $k$ single-layer stacks, and with exactly two pin pushes all $k$ stacks must fall between them, the route $PS^kP$ attains the lower bound, and the unique shortest word is therefore $PS^kP$; $k=1$ returns $T_2$ ([Volume 06 Section 8](../../proofs/06-forced-words.md#s06-08)). The same mechanism gives three variants:

- The single-segment family takes even $n \ge 4$ and $H=k+3$, locks the auxiliary tower in $q_m$, and lets all $k$ ordinary cells of target column $q_m$ come only from layer-by-layer feed after the pin push, so the unique shortest word is $PS^k$ and no earlier stack cancels those $k$ steps;
- Appending to $W_k$ one more pin push that only lifts and does not delete downward gives $Z_k$ ($H=k+11$) with unique shortest word $PS^kPP$; $k=1$ is the word $PSPP$ of the four-quadrant twelve-layer target $T_3$;
- The four-quadrant eleven-layer target $E$ needs at least three pin pushes and an explicit route uses only $PPP$, so the unique shortest word is exactly $PPP$: the first deletes the low auxiliary tower, the second truncates only a temporary pin, and the third deletes the high auxiliary tower together with the temporary ordinary cell.

The two-window family separates the internal and final segment lengths explicitly: for $a \ge 1$, $b \ge 0$, and $H=a+b+10$, the target $V(a,b)$ has unique shortest word $PS^aPS^b$, and $b=0$ also lowers the common manufacturing height of $W_a$ to the minimum the target requires ([Volume 06 Section 16](../../proofs/06-forced-words.md#s06-16)). Four internal windows push the same idea to its limit: for even $n=2k \ge 90$ and $H \ge \max(17,\,a_1+10,\,a_2+8,\,a_3+6,\,a_4+4)$ the unique shortest word is $PS^{a_1}PS^{a_2}PS^{a_3}PS^{a_4}P$; with $n=90$, $H=17$, and each segment taken once this gives the nine-step word $PSPSPSPSP$, and a window of length zero degenerates to two consecutive pin pushes ([Volume 06 Section 83](../../proofs/06-forced-words.md#s06-83)).

| Target family | Parameters | Unique shortest word | Reference |
|---|---|---|---|
| $T_2$ | four quadrants, $H=12$ | $PSP$ | [06-01](../../proofs/06-forced-words.md#s06-01) |
| Single-segment family | even $n \ge 4$, $H=k+3$ | $PS^k$ | [06-07](../../proofs/06-forced-words.md#s06-07) |
| $W_k$ | four quadrants, $H=k+11$ | $PS^kP$ | [06-08](../../proofs/06-forced-words.md#s06-08) |
| $T_3$ | four quadrants, $H=12$ | $PSPP$ | [06-05](../../proofs/06-forced-words.md#s06-05) |
| $Z_k$ | four quadrants, $H=k+11$ | $PS^kPP$ | [06-15](../../proofs/06-forced-words.md#s06-15) |
| $E$ | four quadrants, $H \ge 11$ | $PPP$ | [06-09](../../proofs/06-forced-words.md#s06-09) |
| $V(a,b)$ | four quadrants, $H=a+b+10$ | $PS^aPS^b$ | [06-16](../../proofs/06-forced-words.md#s06-16) |
| Four-window family | even $n \ge 90$ | $PS^{a_1}PS^{a_2}PS^{a_3}PS^{a_4}P$ | [06-83](../../proofs/06-forced-words.md#s06-83) |

### Boundaries: Unique Shortest Words and Stage Order

Whether every finite sequence of positive integers $(a_1,b_1,a_2,b_2,\dots)$ is forced by some target remains open: the widest family in the table locks four internal windows, chaining arbitrarily many windows still lacks a repeatable operation constraint, and one must also prove that the spliced construction neither supplies extra support to itself nor creates alternative starts. The strong stage-order version at four quadrants is already refuted: any route $P S^b P S^c P$ saves one pin push or eliminates one stacking gap at the cost of at most one extra single-layer stack, so no four-quadrant target must keep the stage order $PSPSP$. This refutation concerns stage order only and does not imply that the word can never be the unique shortest word.

Fixing the actual pin count makes the window spectrum exactly computable. For a four-record finished shape the set of feasible counts is $\{1,\dots,r\}\setminus\{\ell_0,\ell_1,\ell_2,\ell_3\}$; renaming the actual pin count $s$, when $s \ge e+2$ the $m-e$ target ordinary cells of some high-roof module must be newly fed after pin push $s-e-1$ and before pin push $s-e$, which costs at least $m-e$ single-layer stacks, while for $s \le e+1$ the whole window moves into preparation and zero stacks suffice ([Volume 06 Section 84](../../proofs/06-forced-words.md#s06-84)). The shortest word of the same finished shape is therefore set by $\min$ of the feasible counts, and the step formula grows by at least one for every further pin push.

## The Eight-Pin Upper Bound for Alternating Pin Pushes at Four Quadrants

This section treats four quadrants only. Every pin input falls into one of two event types. If some column is crystal on both layers $H-2$ and $H-1$, fusion deletion propagates below the top layer, a type $\mathrm{D}$ event; without such a same-column crystal pair the pin push only truncates the highest-layer isolated non-pin groups and pins, then lifts the lower part by one layer and refills pins according to the original ground occupancy, a type $\mathrm{L}$ event. The two event types are independent of the stable prepared shapes $D$, $D_k$ of Chapters 1 and 2. Write $G(X)$ for the set of nonempty ground columns of state $X$: stacking does not delete old ground cells, and a pin push refills pins according to the ground occupancy before deletion, so a new pin survives even when the original ground crystal is deleted afterwards; hence $G$ only grows along the tail, and every column contributes at most one "empty to nonempty" transition.

### The Exact Cost of Rearrangement Across L

All four-quadrant manufacturable outputs belong to $\mathcal{K}$, and stacking only keeps old cells and appends at the column top, so when a light pin push appears the preceding stacking run can be moved behind it at very small cost.

**Lemma 3.1 (Rearrangement across $\mathrm{L}$).** Let $X_0 \to S_1 \to X_1 \to \dots \to S_m \to X_m \to \mathrm{L}(X_m)$ be a legal four-quadrant route with one layer per feed, and let $G=G(X_m)\setminus G(X_0)$. Then a rewrite with the same start and the same end exists:

$$S^m \mathrm{L} \;\Rightarrow\; \mathrm{L}\, S^r, \qquad r \le m+\delta, \qquad \delta=\begin{cases} 0, & G=\varnothing, \\ 1, & G \ne \varnothing. \end{cases}$$

**Proof.** All $X_i$ belong to $\mathcal{K}$, and stacking preserves old cells and crystal positions; $X_m$ satisfies the $\mathrm{L}$ condition, so $X_0$ does too. $\mathrm{L}$ removes only the highest-layer isolated non-pin groups and pins and never makes the lower part fall. Every column of $G$ is entirely empty in $X_0$, since otherwise new feed could not pass the old column top and reach the ground. First apply one single-layer feed of pure pins that also fills the ground pins of $G$ (omit this step when $G$ is empty); then process every feed in its original order: drop the crystals that cannot survive, omit whole blocks whose original landing was on layer $H-1$ or higher, and raise every old blocker of a retained block by one layer, which raises all landings by one layer. The end is exactly $\mathrm{L}(X_m)$, using at most $m$ filtered feeds plus one pin layer. Q.E.D.

The extra feed cannot be omitted uniformly: for every $m \ge 1$ there is a fixed legal start whose rewrite of $S^m\mathrm{L}$ into $\mathrm{L}S^*$ needs exactly $m+1$ single-layer stacks ([Volume 06 Section 12](../../proofs/06-forced-words.md#s06-12)). This is also where the later count gets the fact that a light pin push occupies at most one new ground column.

### Counting Ground Occupancy

**Theorem 3.1 (Pin bound for a unique fully alternating shortest word at four quadrants).** Suppose all shortest tails of a target $T$ share the word

$$P S^{b_1} P S^{b_2} \cdots P S^{b_p}, \qquad b_1,\dots,b_{p-1} \ge 1,\quad b_p \ge 0,$$

that is, it starts with $P$ and carries a stack between every pair of adjacent pin pushes. Then

$$p \le 3e+2 \le 8,$$

where $e$ is the number of empty ground columns at the input of the first pin push, and $e \le 2$.

**Proof.** If the first pin push were type $\mathrm{L}$, it would delete only highest-layer single-layer crystal components; tracing back along the history, those components occupy only one layer in the start as well, so they can be replaced by ordinary cells inside the legal half-shapes, the two halves can be pin-pushed separately and swapped, and the result is a route to the same target with one pin push less and no more stacks, contradicting minimality. Hence the first pin push must be type $\mathrm{D}$. If only one half of the start is nonempty, a pin push of the whole shape equals a pin push of that half, the four-quadrant result stays in $\mathcal{K}$ and is stable, and moving it into preparation removes the first tail pin push; when both halves are empty the first pin push is the identity. Both halves are therefore nonempty and each occupies at least one ground column, leaving $e \le 2$ empty columns.

Let the route contain $\ell$ type $\mathrm{L}$ events. The stacking run before every $\mathrm{L}$ is nonempty; if some run adds no ground occupancy, Lemma 3.1 gives a rewrite that is not longer: a strictly shorter run contradicts minimality, and an equally long run leaves $\mathrm{L}$ adjacent to the preceding pin push, putting $PP$ into the word and contradicting uniqueness of the fully alternating word. Each such run therefore occupies one new ground column, all of them distinct, so $\ell \le e$. The four-quadrant top-contact word contains no three consecutive $\mathrm{D}$ ([Volume 07 Section 1](../../proofs/07-reductions.md#s07-01)), so the $\ell$ copies of $\mathrm{L}$ split the $\mathrm{D}$ events into at most $\ell+1$ runs with at most two each:

$$p-\ell \le 2(\ell+1) \quad\Longrightarrow\quad p \le 3\ell+2 \le 3e+2 \le 8.$$

Q.E.D.

| Occupied ground columns at the first pin input | Remaining empty columns $e$ | Pin bound $3e+2$ for the unique shortest word |
|---:|---:|---:|
| 2 | 2 | **8** |
| 3 | 1 | **5** |
| 4 | 0 | **2** |

**Corollary 3.2.** At four quadrants and any height no target has $(PS)^9$ as its unique shortest word: no word that starts with $P$, has at least nine pin pushes, and carries a stack in every pin interval can be forced on all shortest routes, even though the start, the cut direction, the feeds, and $H$ are free to choose.

This bound is independent of height and does not prove that $8$ is attainable; it does not exclude a designated word tied for shortest with a non-alternating word. If a shortest word may carry an extra stack before its first pin push, only nonemptiness of the start survives, giving at least one occupied ground column and the same count $p \le 11$. The eight-pin bound rests on two four-quadrant properties: all intermediate outputs stay in $\mathcal{K}$, and the top-contact word contains no $\mathrm{DDD}$. Six quadrants already admit legal $\mathrm{DDD}$ and arbitrarily long finite $\mathrm{D}/\mathrm{L}$ clocks, so $n$ cannot be substituted into the ground-column count directly.

## Landing Records and the 4m Width Lower Bound

Fix the total number of pin pushes $p \ge 1$ of one actual route without presupposing that it is already the global minimum for its target. Crystals of the target that survive to the end state were called surviving crystals in Chapter 2. If the lowest surviving crystal of some column sits on layer $c=p+2$ above exactly $r$ consecutive pins and one ordinary cell ($r<p$), that column writes "which pin round brought it down" into the finished shape.

### How a Shallowest Source Records Its Top-Contact Round

**Theorem 4.1 (Landing record of a shallowest source).** Suppose an actual route has $p$ pin pushes and some target column has its lowest surviving crystal on layer $c=p+2$ above $r$ consecutive pins and one ordinary cell, with $0 \le r<p$. Then

1. layers $0$, $1$, $2$ of that column in the last swap start are a vacancy, an ordinary cell, and the surviving crystal, in that order;
2. the first descent of this ordinary cell is its landing, it happens in the gravity phase of pin push $j=p-r$, and neither preceding nor internal stacks can replace that release;
3. that pin push is type $\mathrm{D}$, and one auxiliary component it deletes has highest layer exactly $H-j$ in the start.

**Proof.** The column criterion of Theory II forbids a non-grounded pin below an empty ground cell and forbids a vacancy on layer $1$, while a crystal on layer $1$ would fuse with the surviving crystal on layer $2$; layers $0$, $1$, $2$ of the source are therefore a vacancy, an ordinary cell, and the surviving crystal, and the surviving crystal has source height $2$.

Suppose $t$ pin pushes have been performed and this ordinary cell has not yet made its first descent, so it now lies on layer $t+1$. If the maximal non-pin group containing it holds no crystal, it is just a horizontal ordinary block; a pure ordinary block of a true output must have a blocker directly below, and if that blocker is an ordinary cell or a pin it belongs to the old lower prefix of layers $0$ to $t$ that is only lifted by pin pushes and never disappears, while if it is a crystal it comes from source layer $0$ and still has ground support, so in both cases the block can never land as a whole. Hence before every first descent its state connects through a same-layer ordinary path to a source layer-$1$ crystal; these crystals touch ground or stand on pins and cannot shatter before a fusion deletion, and stacking neither deletes crystals nor adds surviving crystals, so the first descent can only be triggered by some pin push deleting these crystals. If the block stopped at a positive height after that deletion, only the permanent lower prefix would remain in layers $0$ to $j-1$ directly below, which still cannot land, so it lands directly, and the ground-pin count fixes the round as $j=p-r$.

Take one source layer-$1$ auxiliary component deleted by that pin push: it rose to layer $H-1$ under the preceding $j-1$ pin pushes, so its source top layer is $H-j$; the target gives $H \ge p+3$ and $j \le p$, hence $H-j \ge 3$, a path from source layer $1$ to layer $3$ or above must pass through layer $2$, and entering the top layer necessarily uses a same-column crystal pair on the two highest layers, so that pin push is type $\mathrm{D}$. Q.E.D.

**Theorem 4.2 ($m$ distinct rounds require $4m$ quadrants).** Suppose the target of one route with $p$ pin pushes has $m$ columns satisfying Theorem 4.1 whose $r$ values are pairwise distinct. Then the route contains at least $m$ distinct type $\mathrm{D}$ pin pushes, the source contains at least $m$ distinct auxiliary components, and

$$n \ge 4m.$$

**Proof.** Distinct $r$ give distinct $j=p-r$ and hence distinct release rounds, and different rounds must delete different source fusion components, since the tail cannot add crystals, surviving crystals are only lifted uniformly, and an original fusion component never splits into two pieces deleted at different times.

Mark the surviving crystals of these $m$ columns on layer $2$ of the start. They are pairwise non-adjacent: two neighboring columns would otherwise have their ordinary cells bonded horizontally throughout the tail and could never become two lowest ordinary cells of different heights. Then choose one source layer-$2$ crystal from each of the $m$ auxiliary components given by Theorem 4.1: no two are adjacent, since they would belong to the same fusion component, nor do they neighbor any marked surviving crystal, since that surviving crystal would be deleted together with them. The chosen $2m$ sites therefore form an independent set on the ring of $n$ columns, and every chosen site needs at least one unchosen site after it along the ring, so $n \ge 4m$. Q.E.D.

The bound applies only to the record form "lowest surviving crystal on layer $p+2$ with pins and one ordinary cell at the column bottom"; raising the source or switching to another operation witness lies outside it. Three columns with distinct rounds need at least $12$ quadrants and two columns at least $8$. Attainability in the reverse direction comes from four-column modules: take $p \ge m$, $H \ge p+3$, and pairwise distinct $j_0,\dots,j_{m-1}$, group the $n=4m$ columns in fours, and in module $i$ put "ordinary cell on layer $1$, surviving crystal on layer $2$" in the first column, an auxiliary crystal on layer $1$ in the second column, an auxiliary tower from layer $1$ to layer $H-j_i$ in the third column, and pins on layers $0$, $1$ with an ordinary cell on layer $2$ in the fourth column. Every module has a support path to ground, the two halves can be manufactured with the recursive scaffold separately, and the $p$ pin pushes delete the auxiliary towers of the modules one by one ([Volume 06 Section 18](../../proofs/06-forced-words.md#s06-18)).

The figure below is the twelve-quadrant six-layer instance with $m=p=3$, $H=6$, $j_0=1$, $j_1=2$, $j_2=3$: the three auxiliary towers are $5$, $4$, and $3$ layers tall, the three pin pushes delete them in that order, and the lowest ordinary cell of each record column lands in turn.

```shapegrid
width: 360pt
meta: H = 6
caption: the first pin push of the twelve-quadrant six-layer instance: the tallest auxiliary tower is deleted first and the ordinary cell of the first record column lands
title: Source B (three auxiliary towers of distinct heights)
cols: q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
z5: .  .  C  .  .  .  .  .  .  .  .  .
z4: .  .  C  .  .  .  C  .  .  .  .  .
z3: .  .  C  .  .  .  C  .  .  .  C  .
z2: C  .  C  N  C  .  C  N  C  .  C  N
z1: N  C  C  P  N  C  C  P  N  C  C  P
z0: .  N  N  P  .  N  N  P  .  N  N  P
VVV Pin + F
cols: q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
z5: . . . . . . C . . . . .
z4: . . . . . . C . . . C .
z3: C . . N C . C N C . C N
z2: . . . P N C C P N C C P
z1: . N N P . N N P . N N P
z0: N P@new P@new P@new . P@new P@new P@new . P@new P@new P@new
```

```shapegrid
width: 360pt
meta: H = 6
caption: the second and third pin pushes delete the two remaining auxiliary towers in height order, and n=12=4m attains the width lower bound
cols: q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
z5: . . . . . . C . . . . .
z4: . . . . . . C . . . C .
z3: C . . N C . C N C . C N
z2: . . . P N C C P N C C P
z1: . N N P . N N P . N N P
z0: N P P P . P P P . P P P
VVV Pin + F
cols: q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
z5: . . . . . . . . . . C .
z4: C . . N C . . N C . C N
z3: . . . P . . . P N C C P
z2: . N N P . N N P . N N P
z1: N P P P . P P P . P P P
z0: P@new P@new P@new P@new N P@new P@new P@new . P@new P@new P@new
VVV Pin + F
cols: q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
z5: C  .  .  N  C  .  .  N  C  .  .  N
z4: .  .  .  P  .  .  .  P  .  .  .  P
z3: .  N  N  P  .  N  N  P  .  N  N  P
z2: N  P  P  P  .  P  P  P  .  P  P  P
z1: P  P  P  P  N  P  P  P  .  P  P  P
z0: P@new P@new P@new P@new P@new P@new P@new P@new N P@new P@new P@new
note: the lowest ordinary cell of module i lands after pin push i, and the remaining columns only receive ground pins
```

This module family also exposes the boundary of record-type lower bounds: the target itself has a source with zero tail pin pushes, a cut direction starting at column $1$ of the modules swaps out the same finished shape directly, and every surviving crystal is an isolated cell, so no crystal pair is truncated. Theorem 4.2 can therefore screen candidate pin counts and candidate cut directions, but it cannot give a global pin lower bound on its own.

### Per-Layer Capacity and Cross-Layer Cut Sets

The $4m$ bound looks only at the record columns of layer $2$, and replacing the auxiliary components a layer can hold with a per-layer count is stronger. Fix one route and a layer index $h$ first, and write

$$R_h=\{q:\ T \text{ at } (q,h+p) \text{ has a surviving crystal}\},$$

$$A_h=\{q:\ q \notin R_{h-1}\cup R_h\cup R_{h+1},\ q-1 \notin R_h,\ q+1 \notin R_h\},$$

so $A_h$ excludes sites that overlap the surviving crystals of this layer, that are horizontally adjacent to them in the same layer, or that are vertically adjacent to them in the same column, with column indices taken modulo $n$. Sites outside $R_h$ may also be squeezed out by other material.

**Theorem 4.3 (Per-layer capacity of auxiliary components).** If one route needs $d_h$ distinct auxiliary components that pass through layer $h$ and are all deleted in the tail, then

$$d_h \le \alpha(A_h),$$

where $\alpha(A_h)$ is the maximum independent-set size on the $n$-column ring when sites may only be chosen from $A_h$.

**Proof.** The source sites of surviving crystals are exactly $R_h$, the tail adds no crystals, and a source fusion component never shifts into another column before deletion. An auxiliary component deleted in the tail that fell into $R_h$ on layer $h$, touched $R_h$ in the same layer, or met $R_{h-1}$ or $R_{h+1}$ in the same column would fuse with some surviving crystal, and deleting it would necessarily delete that crystal as well, contradicting the end state. Each component can therefore occupy only $A_h$ on that layer. Choose one layer-$h$ crystal from each component: crystals of different components can neither coincide nor be adjacent, since they would belong to one component, and the chosen sites form an independent set in $A_h$. Q.E.D.

If $A_h$ is not the full ring, split it into maximal cyclic runs of lengths $\ell_1,\dots,\ell_s$; then

$$\alpha(A_h)=\sum_i \left\lceil \frac{\ell_i}{2} \right\rceil,$$

its value is zero when $A_h$ is empty and $\lfloor n/2 \rfloor$ when the set is exactly the full ring. The formula only scans the surviving-crystal masks of the layer and its two neighbors; it enumerates no source and runs no gravity. It is merely necessary: fitting independent sites does not mean they can be assembled into manufacturable towers, nor that the towers can be deleted at the designated times.

Combining it with Theorem 4.2, for any candidate $p$ collect the columns whose lowest surviving crystal sits on layer $p+2$ above $r$ pins and one ordinary cell with $r<p$, and let $m_p$ count distinct $r$ values; then

$$m_p > \min\!\left(\left\lfloor \frac{n}{4} \right\rfloor,\ \alpha(A_2)\right) \quad\Longrightarrow\quad \text{no legal tail has exactly } p \text{ pin pushes}.$$

The eight-quadrant improvement is immediate: take candidate $p=3$, and let all crystals of the target lie on layer $5$ in $q_3$ to $q_7$, so $R_2$ is those five columns, $A_2$ reduces to $q_1$, and $\alpha(A_2)=1$; if the lowest crystals of $q_3$ and $q_7$ are both on that layer with column bottoms "pin, ordinary cell" and "one ordinary cell", the two columns demand release by pin pushes $2$ and $3$ respectively, giving $m_3=2$. The pure width bound gives only $8 \ge 8$ and cannot exclude the case, while the positional capacity gives $2>1$ and rules out every three-pin route at once, no matter how the other columns are preplaced or fed.

Per-layer capacity still inspects each layer separately, and even when every layer passes, several must-delete components may all be stuck on the same side of a high wall and share one exit. Join the sites of $A_h$ into a graph $G$ by same-layer ring adjacency and same-column vertical adjacency, take for each round $j$ already fixed by the target the subgraph $G_j$ keeping only layers $0$ to $H-j$, let $S_j$ be the candidate set of low contact sites for that round and $D_j$ be layer $H-j$. That round then needs a path from $S_j$ to $D_j$ in $G_j$, and the paths of different rounds can be chosen simultaneously without overlapping or touching; if some set $X$ is a cut set meeting every $S_j \to D_j$ path, then for any subset $J$ of rounds

$$|J| \le \alpha_G(X),$$

and after splitting every site into an in-point and an out-point of capacity $1$, giving every round an entry of capacity $1$, and taking the candidate top-contact layer sites as a common exit, the maximum flow of that network is at least the number $d$ of rounds that must reach the top. Its proof uses only two facts, that must-delete components are independent in the start and that they rise as a whole under pin pushes before deletion, so any cut set can be substituted ([Volume 06 Section 38](../../proofs/06-forced-words.md#s06-38)). The sixteen-quadrant eight-layer instance with candidate $p=2$ is excluded exactly this way: the low contact sites of both rounds can only fall in $q_1$ to $q_7$, yet the first arrival on layer $4$ must pass the single exit $(q_4,4)$, and the single-point cut set gives $2 \le 1$; per-layer capacity passes every layer, and only the cross-layer cut set reveals the conflict.

The more general joint filter handles the candidate low contact sites of every round together. Let $d$ rounds be fixed, let round $i$ carry index $g_i$ with source top layer $t_i=H-g_i$, and let $B_i$ be the candidate low contact set of the components to be deleted in that round. Choosing for each round any vertex set $X_i$ separating $B_i$ from layer $t_i$ (endpoints may join the set), every subset $I$ of rounds satisfies $|I| \le \alpha(G[\bigcup_{i\in I} X_i])$, and the maximum flow of the same split network is at least $d$ ([Volume 06 Section 89](../../proofs/06-forced-words.md#s06-89)). All of these criteria only exclude candidates: proving that some pin count is attainable still requires two real half-shapes with the same cut direction and a check of every round's landing site.

The seven papers now cover the complete chain from the single-settlement base to the global limits: Theory I gives the grid, $F$, and the $\mathcal{K}$ closure; Theories II to IV close the four main specifications `4q4l`, `4q5l`, `6q4l`, `6q5l`; Theory V gives the $(n,H)$ phase map and the general framework; Theory VI extends to the four-, five-, and six-layer deep zones at arbitrary width; and this paper gives cascades of arbitrary rounds, forced operation words, and the three capacity-type bounds of $8$ pins, $4m$, and $\alpha$. Every argument traces back to a reference proof volume.

## References and Proof Volume Index

| Module and Symbol | Corresponding Content in This Paper | GitHub Source Location |
|---|---|---|
| `cascade_example` | Stable `18q17l` preparation, trigger feed, and three-round crystal counts | [`cascade_example.py` L19–L53](../../../synthesis/cascade_example.py#L19-L53) |
| `Rules.groups` | Crystal fusion components and the adhesive group partition | [`physics.py` L78–L103](../../../synthesis/physics.py#L78-L103) |
| `Rules.collapse` | Column-top scan of the single settlement $F$ | [`physics.py` L133–L154](../../../synthesis/physics.py#L133-L154) |
| `Rules.stack` | Single-layer feed lift and settlement, without pre-deleting feed crystals | [`physics.py` L171–L175](../../../synthesis/physics.py#L171-L175) |
| `Rules.pin` | Top truncation of fusion groups, whole-shape lift, and pin refill by the original ground occupancy | [`physics.py` L177–L185](../../../synthesis/physics.py#L177-L185) |
| `Constructor.half` | Recursive scaffold certificate for a stable half-shape | [`construct.py` L31–L51](../../../synthesis/construct.py#L31-L51) |
| `column_pin_prefix_limit` | Bottom-pin prefix bound, that is, the column capacity of a landing record | [`column_scan.py` L82–L97](../../../synthesis/column_scan.py#L82-L97) |

| Scope in This Paper | Subject Content | Full Reference Proof Volume Location |
|---|---|---|
| Chapter 1 | Cascades of arbitrary rounds, the `18q17l` three-round representative, space compression, and the six-quadrant width lower bound | [05-01](../../proofs/05-cascades.md#s05-01), [05-02](../../proofs/05-cascades.md#s05-02), [05-03](../../proofs/05-cascades.md#s05-03), [05-04](../../proofs/05-cascades.md#s05-04), [05-05](../../proofs/05-cascades.md#s05-05) |
| Chapter 2 | $PSP$, $PS^k$, $PS^kP$, $PS^kPP$, $PPP$, the two-window family, and the four-window family | [06-01](../../proofs/06-forced-words.md#s06-01), [06-02](../../proofs/06-forced-words.md#s06-02), [06-03](../../proofs/06-forced-words.md#s06-03), [06-05](../../proofs/06-forced-words.md#s06-05), [06-07](../../proofs/06-forced-words.md#s06-07), [06-08](../../proofs/06-forced-words.md#s06-08), [06-09](../../proofs/06-forced-words.md#s06-09), [06-15](../../proofs/06-forced-words.md#s06-15), [06-16](../../proofs/06-forced-words.md#s06-16), [06-83](../../proofs/06-forced-words.md#s06-83), [06-84](../../proofs/06-forced-words.md#s06-84) |
| Chapter 3 | Four-quadrant $\mathrm{DDD}$ exclusion, rearrangement across $\mathrm{L}$, and the alternating eight-pin bound | [07-01](../../proofs/07-reductions.md#s07-01), [06-12](../../proofs/06-forced-words.md#s06-12) |
| Chapter 4 | Landing records, the $4m$ width bound, per-layer $\alpha$ capacity, and cross-layer cut-set filtering | [06-18](../../proofs/06-forced-words.md#s06-18), [06-20](../../proofs/06-forced-words.md#s06-20), [06-21](../../proofs/06-forced-words.md#s06-21), [06-22](../../proofs/06-forced-words.md#s06-22), [06-38](../../proofs/06-forced-words.md#s06-38), [06-89](../../proofs/06-forced-words.md#s06-89) |
