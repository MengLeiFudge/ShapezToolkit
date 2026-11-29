# TMAM Theory III: Complete Catalog-Free Six-Quadrant Four-Layer Synthesis

**Abstract.** Three-column release with helpers gives a necessary and sufficient column condition. Column-by-column scaffolding peeling transfers support through ordinary cells. At six quadrants and four layers, three constructions and two forbidden patterns exhaust the halves that fail in both peeling directions. Reverse search over the cut orientations decides full shapes, with a worst-case minimum of exactly one tail pin. From width four onward, separate checks on three-column windows no longer decide half shapes.

**Keywords:** six quadrants and four layers, three-column release, bidirectional peeling, forbidden patterns, tail pins

## 1. Columns with an Auxiliary Pillar

Let $n=2k\ge6$ and use the shared height cap $H\ge2$ throughout manufacturing. This section constructs the main column together with an adjacent helper pillar of ordinary cells and pins. Ordinary cells, pins, and crystals are denoted by $N,P,C$. The ground layer is $0$.

**Definition 1.1 (Column condition $A$).** Every non-ground pin has an occupied cell immediately beneath it. All pins below the highest crystal lie in the grounded pin prefix. If the cell directly below a crystal is empty, the nearest occupied cell below exists and is ordinary. If two consecutive crystals in a column have a gap between them, the cell directly above the lower crystal is occupied and at least two ordinary cells lie between the crystals.

**Theorem 1.2 (Three-column release).** A nonempty main column is manufacturable with some helper pillar of the indicated kind if and only if the main column satisfies $A$. All intermediate shapes use the same height cap.

**Proof.** Necessity follows from the invariants on pin support, pin prefixes below crystals, support beneath gaps below crystals, and gaps between crystals. For sufficiency, let $M$ be the main column, $F$ the permanent helper, $B$ the temporary blocking pillar, and $E$ the trigger column. Place them at $q_0,q_1,q_{n-1},q_{n-2}$, respectively. The first cut retains $B,M,F$ and discards $E$, which uses $k\ge3$.

For each original crystal segment with an empty cell directly below it, let $r$ be its base and $d$ the target layer of the nearest ordinary cell below. Raise that ordinary cell to $s=r-1$, fill the remaining gaps with temporary crystals, and set aside the suffix above the highest crystal. Condition $A$ ensures ordinary separators between each temporary segment and the original crystals above and below it. Fill $F$ with ordinary cells except for a pin at each source layer $s$. For temporary crystal segments capped by the source ordinary cell, place crystals in $B$ from $d$ through $s-1$. For any other temporary segment, place a crystal only at its top. The rest of $B$ is ordinary, and $E$ copies $B$ layer by layer.

All three auxiliary pillars are continuous to ground. In the main column, first make the compact ordinary-and-crystal core, add bottom pins, and reattach the suffix using $F$. Cutting away $E$ deletes every temporary segment connected to the cut through the crystals of $B$. The source-layer ordinary cell in $M$ forms a pair with the same-layer ordinary cell in $B$. The corresponding cell in $F$ is a pin. The pair falls until blocked at layer $d-1$ of $B$, or by ground when $d=0$. This support rests on a fixed main-column cell below the temporary interval or on a continuous grounded helper pillar. Induct over intervals from bottom to top: no pair changes the subsequent landings. The second cut removes the now crystal-free $B$. The settled ordinary cells join $F$ on regrouping, and the main column retains the target positions. Q.E.D.

**Example 1.3 (Two independent landings).** For the nine-layer main column `-N-CN-N-C`, the two restorations are $2\to1$ and $7\to6$. The construction column is `CCNCNCCNC`, the permanent pillar is `NNPNNNNPN`, and both the temporary blocking pillar and trigger column are `NCNNNNCNN`. The first cut opens both channels, leaving blockers at layers 0 and 5 to stop the two ordinary pairs.

## 2. Two-Column Pin Cycles and Support Transfer Between Halves

**Proposition 2.1 (A pin cycle in two columns).** If a continuous chain of $t$ pins forms a suspended support cycle between two columns, the other column contains at least $t+2$ consecutive crystals spanning the chain and its two endpoints.

**Proof.** Same-layer adjacent non-pin cells belong to the same group, so distinct non-pin groups in two columns have disjoint height intervals. A chain that reaches a lower group cannot close a cycle. The chain must link the upper and lower endpoints of one non-pin group. That group crosses every layer of the chain in the other column. Vertical adhesion requires adjacent crystals, so the crystals must be continuous across the chain and both endpoints. Q.E.D.

**Theorem 2.2 (Column-by-column support transfer).** Suppose a stable half satisfies column condition $A$ in every column. If repeatedly removing the edge column at one end and filling in a full-height ordinary pillar at the other end produces stable intermediate halves, the original half is manufacturable.

**Proof.** Each round removes one original column. After at most $k$ rounds the stable half is crystal-free and can be manufactured layer by layer. In reverse, use Theorem 1.2 to manufacture the edge column just removed with an outward helper, and swap it together with the half already built recursively in the next round. Both outer pillars contain only ordinary cells and pins, so their removal triggers no fusion deletion of retained crystals. The retained half is precisely the stable state checked in the forward peeling and remains in place. Induct in reverse to obtain a manufacturing tree for the original half. Q.E.D.

**Proposition 2.3 (Local three-column peeling criterion at six quadrants).** For a stable target with every column satisfying $A$, left peeling succeeds if and only if, after deleting the left column, each non-pin group contained in the middle column touches ground or has a blocker directly beneath its lowest cell. Right peeling is symmetric.

**Proof.** After the first left peel, every non-pin group that occupies the right column touches the full-height ordinary helper. Following the lowest contact with the helper leads to the ground or a group with a lower contact. The remaining middle-column groups rely on the ground or direct support, and following support in the middle column strictly decreases height. The next peel leaves only the original right column and two helpers, so all non-pin groups contact the helpers. Q.E.D.

Both directions can fail at once. For example, use `N C N` in the left column, five bottom pins followed by `C N` in the right column, and ordinary cells only at layers 2 and 6 in the middle. Make two compact pillars, `N C` and five bottom pins followed by `C`. Stack ordinary pairs separately over the left and middle, then the middle and right. They land at layers 2 and 6, respectively. The resulting shape can be cut out unchanged.

## 3. Necessary and Sufficient Criterion for True Three-Column Halves

### 3.1 Three Constructions for Bidirectional Peeling Failure

**Theorem 3.1 (Three-column half criterion).** At six quadrants and four layers, a true post-cut half is stable and satisfies column condition $A$. For a three-column target passing both checks, success in either peeling direction supplies a manufacturing certificate. If both directions fail, the middle column can only be `· N · Y`, with its two cells supported by the low side $L$ and the high side $R$, respectively. The half is manufacturable exactly when at least one of the following holds.

1. Both $Y$ and $R_3$ are ordinary. Stack the top pair last.
2. $Y$ is ordinary and either $L_2$ is ordinary or $L_1$ is ordinary and $L_2$ contains no crystal. Support $Y$ temporarily with a top crystal and delete it with the final cut along the outer edge.
3. $Y$ is a crystal, $L_1$ is ordinary, $L_2$ contains no crystal, and $R_2$ is a pin. Raise the low ordinary pair by one layer, support it with an outer pillar, and remove the pillar with the final cut to drop the pair into place.

**Shape of bidirectional failure.** For each failed direction there is a non-pin group confined to the middle column with empty space below. If it were the same group for both directions, it would lack both lateral adhesion and support in the full half, a contradiction. The two distinct groups each have an empty cell immediately below their base, so at four layers they can only start at layers 1 and 3 and are single cells. The layer-1 cell has no ground cell below, so $\mathcal{J}$ makes it ordinary. The two cells adhere to distinct outer columns, layer 1 to $L$ and layer 3 to $R$, since otherwise one peeling direction would pass. Thus $L_3$ and $R_1$ are each empty or a pin. The layer-3 middle-right group requires $R_2$ to be occupied. If $R_2$ is not joined vertically to layer 3, it requires direct support itself. If they are joined, the only possible support for the middle-right group is again at $R_1$. Hence $R_1$ is a pin and $R_0$ is occupied. This also shows why both directions cannot fail within three layers.

**Adding an ordinary pair.** In branch 1, start from the prefix with the layer-3 middle-right pair removed. The middle layer-1 ordinary cell remains supported by $L$ and the prefix can be peeled from the $R$ side. Stack the top pair onto $R_2$.

**Cutting away a top crystal.** In branch 2, place a temporary auxiliary crystal at $L_3$. Keep an ordinary cell at $L_2$, if present, and fill an empty position or a pin position there with the same auxiliary crystal tower. In the latter case $L_1$ is ordinary and separates any retained ground crystal. Put a compact `N N N C` pillar outside $L$. It supports $L_3$ and both middle-column ordinary cells are supported by $L$. These three columns can be made by peeling from the middle-column side. Swap in the independent compact pillar $R$ from the complementary half and cut away the outer pillar along the target edge. Since $M_2$ is empty and $Y$ is ordinary, fusion across the cut propagates down $L$ and deletes only the auxiliary crystals. The top middle cell remains attached to $R_3$. Add back any omitted pins.

**Raising an ordinary pair.** In branch 3, put a full-height ordinary pillar outside $L$ and preset only the ground cell of $L$. Lift the layer-1 left-middle pair to layer 2. The middle crystal at layer 3 rests on the pair, and the pair is supported by the outer pillar. Peel the three columns from the middle side to construct them. Swap in the continuous compact pillar $R$ and cut away the outer pillar. The pair does not adhere to the pin $R_2$ and comes to rest on $L_0$. The middle crystal remains supported through $R_3$ and $R_2$. Add back the non-crystal suffix of the left column.

### 3.2 Two Forbidden Patterns and Their Exclusion by Manufacturing Trees

Define the following three-column constraints, which can occur in four-layer full shapes of arbitrary width. The middle column is `· N · Y`. The cell $L_0$ is occupied, $L_1$ is non-pin, and $L_3$ is empty or a pin. Column $R$ fills all four layers, $R_1$ is a pin, and $R_3$ is non-pin. One of the following two cases also holds.

- $Y$ is crystal, and either at least one of $L_1,L_2$ is crystal or $R_2$ is non-pin.
- $Y$ is ordinary, $R_3$ is crystal, at least one of $L_1,L_2$ is crystal, and $L_2$ is not ordinary.

A stable half that fails all three constructive branches has these constraints. Occupancy of $L_0$ follows from support below the crystal or ground support for the left-middle ordinary block. Trace the manufacturing tree to rule out both cases.

**Low middle cell.** If either of $L_1,L_2$ is crystal, no mobile ordinary cell can land at $M_1$. The cell below is empty and the right neighbor is a pin. If the left neighbor is ordinary, the retained crystal $L_2$ above that neighbor prevents descent through it to layer 1. In the remaining case $Y$ is a retained crystal, so $M_1$ could only fall from layer 2. Column $R$ is full, so Cut leaves all four cells unmoved. In Pin at most three old cells survive the lift, and a new ground pin is required. The other three stay at layers 1 through 3 after lifting. In either case the stationary non-pin cell at $R_2$ stops descent of the source cell in $M$ attached to it at the same layer. Thus Cut cannot move $M_1$. For Pin, emptiness at $M_0$ implies an empty old ground, and $M_1$ could only arise by descent, which has been excluded.

**Pre-cut input.** Since $M_1$ stays in place, $M_0$ is empty when settling begins, or the ground cell would survive. Because $R_1$ is a pin, $M_1$ is already attached to $L_1$ and fixed with it. The cell $L_0$ below it is also stationary. If $M_0$ is a crystal before the cut, it touches only the fixed cells $L_0,R_0$ and an ordinary cell above, so fusion deletion cannot remove it. A non-crystal $M_2$ is not cut away. A crystal there is supported by fixed $M_1$ and either adjoins crystal $Y$ or is in the second case, with fusion edges only to required retained crystals. In that case a pre-cut crystal at $L_2$ is the specified retained crystal or adjoins the retained $L_1$. Therefore both middle gaps already occur before the cut.

An ordinary pre-cut cell at $L_3$ would adhere to the retained middle-right top group and remain fixed. With crystals at both that site and $Y$, both survive or both disappear. In the remaining case $Y$ is ordinary. If $L_3$ could contain a removable crystal, $L_2$ could not be a retained crystal. Then $L_1$ is crystal and $\mathcal{Q}$ and $\mathcal{J}$ require $L_2$ to be ordinary. The ordinary cell cannot pass through $L_1$ or be cut away, so it remains at $L_2$, violating the constraints. Thus the same three-column constraints hold in the pre-cut input.

**Other manufacturing steps.** A Swap that cuts inside these three columns leaves the true post-cut half containing the middle column without support on one side. Without $L$, $M_1$ is unsupported, and without $R$, $M_3$ is unsupported. The four-layer support closure excludes both possibilities. If all three columns lie in one outlet, trace back to its pre-cut input. In Stack, old cells stay fixed and additions consist only of $N/P$. A crystal at $R_3$ is already in the lower input, and an ordinary cell there is needed to support the old crystal $Y$. Thus the whole column $R$ is old. If $Y$ is crystal, $M_1$ is below it and already in the lower input. The old $M_1$ must be attached to $L_1$, so $L_1,L_0$ are old cells as well. If $Y$ is ordinary, the low crystal in $L$ and its lower prefix are in the lower input. Neither of $M_1,M_3$ has a same-batch ordinary neighbor or support in its own column, so both are old cells. The constraints are therefore inherited from the lower input. Crystallization would fill the gap at $M_0$ and a basic feed layer is too short. Rotation and coloring change only positions or labels. Tracing the manufacturing tree backward always leads to a smaller subtree, giving the contradiction. Q.E.D.

## 4. Full-Shape Reverse Search and the Tight One-Tail-Pin Bound

**Theorem 4.1 (Full-shape reverse search).** At six quadrants and four layers, reverse search decides manufacturability and returns a manufacturing tree. The [tight tail-pin bound](../../proofs/07-reductions.md#s07-14-four) permits at most one reverse pin step, with three-column halves manufactured on demand.

For any legal lower input, $\mathcal K$ reduces Stack to layer-by-layer basic feed. Enumerate combinations of column prefixes containing all crystals. Every added ordinary block or pin needs direct support. When a candidate added block lacks support, extending the prefix can only remove some of its cells, and the remaining part still lacks support. Move the entire block into the prefix, repeat to closure, and then enumerate the other prefixes. Each run has at most $(H+1)^6$ candidates. For pins use [columnwise inverse images preserving order](../../proofs/02-four-quadrants.md#s02-16) and check candidate source positions and exact physical output. Bound depth by the lowest and highest crystals and the [counts below crystals](../../proofs/06-forced-words.md#s06-22-h2). If all retained crystals originally touched ground, use the [zero-tail-pin rewrite](../../proofs/01-foundations.md#s01-08). On reaching a starting state with the chosen pin count, check two true post-cut halves in each of three orientations. An empty side needs no item. Each successful structural equality can be executed. Tracing back to the last cut, swap, crystallization, or basic feed in a manufacturing tree covers all legal routes. Construct crystal-free targets directly by layers.

Minimal manufacturable prefixes for one fixed orientation need not be unique. Take a left half with three columns `N C N`, `N · N`, and `N N N`, read from top to bottom, and an empty other half. Either compact ordinary pillar can support the middle crystal. From either starting state the other pillar can be added layer by layer. Keeping only their common middle column leaves the crystal unsupported. Closing the forced prefix and then enumerating optional supports covers both origins in the same orientation.

**Tail-pin reduction.** If all retained crystals came from the ground, Paper I, Theorem 5.10 eliminates all tail pins. In a two-tail-pin route, retained crystals originate only at layers 0 and 1. If low deletion takes place in at most one round, move a lift into the starting state. If there are two rounds, let $q_0$ contain the retained crystal, with $q_2$ deleted first and $q_4$ later. After the first pin in the standard form, layers 0 and 1 have within-column support. Layer 2 has only the two crystal anchors and their same-layer ordinary neighbors. Splitting along $(q_5,q_0,q_1)/(q_2,q_3,q_4)$ leaves each support in its own half. Manufacture both new swap halves by one-sided peeling and replay the remainder. Python replayed 697 recipes in this branch.

Some four-layer targets require a tail pin. Prepare a short `N C` pillar at $q_0$ and a full-height crystal pillar at $q_3$. Add layer-1 ordinary cells to $q_1,q_2$ and $q_4,q_5$, respectively, to form two stable halves. Swap and then pin, deleting the tower at $q_3$. Target layer 2 forms the five-column span `N N C N N` around $q_0$, and layer 1 contains only the ordinary cell at $(1,q_0)$. All four high ordinary cells lack direct support and must occur with the crystal in a zero-pin starting state. Every orientation leaves part of the span in a half without the crystal or another support. Zero tail pins therefore fail.

In Python, 834 of the 1,680 oriented structures that fail both peeling directions have cell-by-cell certificates. The manufacturing-tree argument excludes the rest. Full-shape reverse search accepted 377 forward-reachable examples and the target requiring a tail pin above. Position enumeration uses four material classes, while recipe code also preserves the individual labels.

## 5. The Obstruction at Width Four

The three-column forbidden patterns still give necessary exclusions in wider four-layer items. Applying each pattern to individual windows, together with column condition $A$ and stability, does not decide every four-layer half. The narrowest new counterexample occupies four columns and can be a candidate half at eight quadrants.

```text
z     L  M1 M2 R
3     .  C  C  C
2     .  .  .  P
1     C  N  N  P
0     N  .  .  P
```

The left crystal and ground ordinary cell support the low ordinary pair. The right pin pillar supports the top crystals. All columns satisfy $A$. No consecutive three-column window contains either pattern of Section 3.2. The left window lacks the right pin pillar and the right window lacks the low crystal on the left.

Trace manufacturing backward to show impossibility. The interior layer-1 ordinary cells are either an unsupported same-layer pair or separate unsupported cells. Thus they must be stationary in Cut. Pin cannot produce them while leaving the interior ground empty. Any auxiliary ground crystals before Cut are enclosed by the end retained cells and interior layer-1 ordinary cells, so they cannot reach a seam. Auxiliary layer-2 crystals would fuse with retained top crystals. Ordinary cells and pins cannot be cut away. The retained prefixes of the end pillars are stationary. Any extra layer-2 cell at the left either fuses with the layer-1 crystal or is held above it, and an extra layer-3 cell would attach to the stationary top crystal group and could not disappear. The left layer-2 destination is empty, so an extra left pin cannot have had the needed source support. The same four columns therefore occur before Cut. A Swap cut between the two ends leaves at least one post-cut half with low ordinary cells missing the left end, or top crystals missing the right pin pillar. If the full span lies in one outlet, retrace its cut. Stack preserves the crystals and the prefixes below them. Both low ordinary cells lack supports and cannot be added with crystal, so they are already in the lower input. Finally neither basic feed nor crystallization produces these cells and ground gaps. Q.E.D.

## References and Proof Volume Index

| Scope in this paper | Full proofs |
|---|---|
| Three-column release and recursive assembly | [03-03 Three-column release](../../proofs/03-general-construction.md#s03-03), [03-04 Outer scaffolding](../../proofs/03-general-construction.md#s03-04), [03-11 Peeling criterion](../../proofs/03-general-construction.md#s03-11) |
| Necessary and sufficient half criterion and width boundary | [03-12 Three-column criterion and four-column obstruction](../../proofs/03-general-construction.md#s03-12) |
| Full-shape reverse search and tail pins | [02-16 Inverse images and prefixes](../../proofs/02-four-quadrants.md#s02-16), [07-14 Tight four-layer tail-pin bound](../../proofs/07-reductions.md#s07-14-four) |
