# TMAM Theory II: Four Quadrants at Four Layers, Five Layers, and Arbitrary Height

**Abstract.** Paper I compressed the manufacturable set at four quadrants into the outer bound $\mathcal{R}(4,H) \subseteq \mathcal{K} \cap \mathcal{A}$: every four-quadrant shape that can be manufactured contains no suspended pin-free cycle, and every column obeys rule A. This paper supplies the constructive set $\mathcal{C}(4,H)$ from the other end and closes both directions into a decidable equivalence. Three questions land in order: whether the manufacturability of a two-column half shape can be decided only by "each column satisfies column condition A and the two columns are stable as a whole"; how many pin pushes the tail of a full shape really needs; and how, at an arbitrary shared height, to reverse every recipe step from the target cells alone without building a half-shape catalog. The conclusions follow in order: at four layers the two-column criterion degenerates into a per-column check plus one in-corner top break, and at five layers the same landing parameters cover it uniformly; the worst-case tail push count is exactly one at four layers and exactly two at five layers, and both tiers exhibit explicit witnesses attaining the bound; at arbitrary height a complete reverse derivation exists with depth bound $b(T)$, and a manufacturable target within five layers moreover has a manufacturing tree of at most 616 nodes. The full-shape criterion is strictly stronger than $\mathcal{K} \cap \mathcal{A}$, witnessed by a five-layer forbidden pattern that occupies three layers.

**Keywords:** two-column half criterion; column condition A; tail pin pushes; tight bounds; forced prefix closure; catalog-free reverse derivation

## From the outer bound to the constructive set

### The outer bound already established

Write $H$ for the shared manufacturing cap and $\mathcal{R}(4,H)$ for the set of four-quadrant shapes already obtained by legal machine sequences. Paper I gives two necessary conditions: at any height a manufacturable four-quadrant shape belongs to the stable controllable class $\mathcal{K}$ (grounded, or supported through pin pushes), and every column satisfies rules A1–A4 (write $\mathcal{A}$ for the whole set). Together they give

$$\mathcal{R}(4,H) \subseteq \mathcal{K} \cap \mathcal{A} \qquad (H \ge 2).$$

This inclusion only excludes shapes that cannot be manufactured; it says nothing about whether a shape falling inside it can be manufactured. What this paper supplies is precisely the reverse direction: real manufacturing steps, tightening the constructive capability to the same set as $\mathcal{R}(4,H)$.

The natural question is whether column conditions together with whole-shape stability suffice to guarantee manufacturability. At four and five layers the two-column half shapes satisfy this necessary-and-sufficient criterion; for a full shape one must additionally check two true sources and the tail operations. Chapter 3 gives a five-layer forbidden pattern that satisfies both the column conditions and the stability constraint.

### Three tiers of questions and their routes

The difficulty of the four-quadrant question is decided only by the shared height cap $H$. The analysis splits into three tiers, each removing one independent obstacle:

```flow
caption: Three difficulty tiers, their obstacles, and the corresponding positive constructions
start: R(4,H) is known to lie inside the intersection of K and A, so the reverse direction needs real recipes
down: Four layers: a half occupies only 2 x 4 cells
check: Do per-column compliance and whole-shape stability suffice?
ok: Yes, but a corner containing a crystal column still needs one top break | the criterion degenerates, the construction does not
down: Five layers: more suspended landing forms appear
check: Can a stable two-column half shape be built layer by layer?
ok: Yes, the landing parameters (r, m) unify every hard form | the tail separately needs one or two pin pushes
down: Arbitrary height: starts and inverse images grow with the layer count
check: Does two-column stability still equal manufacturability?
fail: No longer equivalent, requires columns with ordinary pillars or one pair reverse lift
ok: The forced prefix closure gives the unique minimal start | crystal positions of the target bound the push count
```

The criteria, pin-push bounds, and main construction mechanisms of the three tiers are summarized below:

| Specification | Two-column half criterion | Worst-case tail pin pushes | Main construction mechanism |
|---|---|---|---|
| 4 quadrants, 4 layers | Per-column condition A plus two-column stability | Exactly $1$ | Direct release; the unique suspended landing uses one in-corner top break |
| 4 quadrants, 5 layers | Same as above; suspended landings go to the landing parameters | Exactly $2$; at most $1$ when layer 4 holds no retained crystal | The landing parameters $(r, m)$ unify the top break |
| 4 quadrants, arbitrary layers | Column-with-pillar criterion, or one descent after a pair reverse lift | Computed from the target crystal positions | Forced prefix closure plus bounded pin inverse images |

### Four terms

The objects used repeatedly below come from a single source: the local structure obtained by splitting the target into columns, and what remains after peeling off the last manufacturing segment.

**Definition 1.1 (Standard half shape and two-column stability).** A nonempty shape occupying only columns $q_0, q_1$ and leaving the other columns empty is called a **standard half shape**. If a half shape $T$ is unmoved by one settlement ($F(T) = T$), it is called **two-column stable**.

**Definition 1.2 (Columnwise prefix).** Let $D$ and $T$ be two shapes at the same shared height. If for every column $q$, listing the nonempty cells of that column from bottom to top, the sequence of $D$ equals a prefix of the sequence of $T$ (same layer, same material, same label), then $D$ is a **columnwise prefix** of $T$.

**Definition 1.3 (Starting family, standard tail form, and tail push count).** Let $\mathcal{B}$ (the **starting family**) be the set of the following shapes: a single layer of basic feed; a compact shape (filled completely by `N` and `C` within the current height); a single manufacturable standard half shape; and a four-column shape formed by swapping two complementary manufacturable standard half shapes. Call

$$A \to S \to (\Pi \to S)^{k}$$

the **standard tail form**, where $A \in \mathcal{B}$, $S$ is a stacking segment that appends only `N` and `P`, and $\Pi$ is one pin push; net rotation is absorbed into the orientations of the start and the feed. The integer $k$ is the **tail push count** and counts only the pin pushes after the start; the corner construction inside the start carries its own top break and does not count toward $k$.

**Proposition 1.1 (Depth bound on tail pin pushes).** Let the four-quadrant manufacturable target $T$ contain a crystal, with its highest crystal on layer $h$ (zero-based). Then $T$ has a standard tail form with

$$k \le \max(0, h - 1) \le H - 2 .$$

The earlier coarse bound placing $k$ at $h$ loses one layer.

**Proof.** A crystal that survives to the finished shape never moves downward during settlement; only a pin push raises its whole column by one layer (Property 4 of Volume I). A crystal therefore needs at most $h$ pin pushes to rise from its generation position to layer $h$, and the ordinary cells and pins above layer $h$ can be appended layer by layer in the tail without spending pin pushes, so $k \le h$.

The way to gain one layer is to use the two things a pin push has to do anyway. Suppose some tail route uses $h$ pin pushes (that is, $h = k$): every retained crystal starts from the ground and rises one layer per push, the last pin push raises the whole lower part together with the newly added bottom pins, and the target has no retained crystal above layer $h$. By the prefix lemma of Volume I, the `N`/`P` in layers $0$ through $t$ then form a stable prefix after $t$ pin pushes, so preplacing this lower prefix and the ground occupancy of every column into the start yields a compact-pillar start $U$ with the following properties: the two half shapes of $U$ are each manufacturable, the supports of the remaining `N`/`P` are provided by that prefix, and every added cell lies above the original column top in $U$. The same target therefore has a standard tail with $k = 0$. Layer-by-layer appending does not change this argument either, so one can always take $k\le\max(0,h-1)$. Q.E.D.

## A minimal criterion at four quadrants and four layers

### Necessary and sufficient conditions for a two-column half shape

A half at four layers has only $2 \times 4 = 8$ cells. This scale brings good news: the delicate assembly that first appears at five layers—a crystal suspended above a cavity, held temporarily by an adjacent sacrificial column—does not fit at four layers. The criterion therefore degenerates into two independent local checks, and the construction needs only one additional device.

**Theorem 1.2 (Two-column half criterion at four layers).** Let $T$ be a nonempty standard half shape of height at most four layers. Then $T$ is manufacturable if and only if $T$ is two-column stable and both columns $q_0, q_1$ satisfy column condition A.

**Proof.** Both necessity claims come from Paper I: a manufacturable shape must belong to $\mathcal{R}(4,4) \subseteq \mathcal{K}$, so one settlement leaves it unmoved; and every column of a manufacturable shape satisfies rules A1–A4, so both columns are compliant.

For sufficiency, $T$ is built in four steps. Assume $T$ is two-column stable and both columns are compliant.

1. **A column without crystals.** Attach an outward pillar of the same height made entirely of `N` and stack layer by layer. The support of a pin inside the column is provided by the cell directly below, guaranteed by rule A1; the pillar is all `N`, does not bond to any pin, and is unaffected by any crystal fusion.
2. **Columns with crystals, where every crystal has a nonempty cell directly below.** Fill the vacancies below the lowest crystal with auxiliary crystals to form a continuous grounded compact `N`/`C` prefix that can be built layer by layer; the pillar stays all `N`. Then apply one half cut to the main column together with the external crystal column on the other side, so that the filler crystals of the main column fuse across the seam with the external crystal column and the whole group is destroyed in the same settlement, while the target crystals do not cross the seam and stay in place. The fact that no filler component contains a target crystal follows from rules A3 and A4: the upper end of the empty run below a crystal must be `N`, and the empty run between two target crystals is likewise separated by `N`, so every filler crystal component is cut off by `N` and by target crystals.
3. **A column with crystals, where some crystal has an empty cell directly below.** Rule A at four layers permits only this form: `· N · C` from bottom to top. The reason is an inequality rather than an enumeration. The crystal at the upper end of the gap is on layer 3, with an empty cell immediately below it; A3 requires the first nonempty cell downward along the column to be `N`, so that single `N` can only lie on layer 1, and layer 0 is excluded as `N` by A1 together with the position of the lower edge of the gap. If the same column held a second gap, the lower crystal with a gap would be at most on layer 2, and it would need "two `N` cells enclosing an empty run" plus one more crystal, four or more layers in total, which conflicts with the cap. This column is built with one in-corner top break, as shown in the next section.
4. **Joint of the two corners.** The corner for the target column $q_0$ puts its pillar in $q_3$, and the corner for the target column $q_1$ puts its pillar in $q_2$. A swap joins the two corners into four columns, and a half cut retains $q_0, q_1$. The pillars contain only `N` and `P`, and the seam crosses no target crystal, so no fusion deletion is triggered; the retained cells are exactly $T$. Settlement groups the cells according to $T$, and the stability of $T$ keeps every cell in place. Materials and colors are restored along the retained cells.

Q.E.D.

In the implementation the first column check is a single bottom-to-top pass of a state machine, and the second is a layer-by-layer group support scan; together [corners.py :: CornerBuilder.accepts_half](../../../synthesis/corners.py#L59-L66) takes only a few lines:

```python
# File: shapez2_tmam/synthesis/corners.py :: CornerBuilder.accepts_half (L59–L66)
def accepts_half(self, target):
    """Two-column half criterion: column condition A plus stability."""
    if any(cell != EMPTY for row in target.layers for cell in row[2:]):
        raise ValueError("accepts q0/q1 only; rotate other directions first")
    if any(not self.admissible(tuple(row[q] for row in target.layers))
           for q in (0, 1)):
        return False
    return self.stable_half(tuple(row[:2] for row in target.layers))
```

The criterion itself is local, but how local it is deserves a side-by-side comparison. Both figures below pass the column conditions: in the left one the two columns are individually compliant and stable when joined together, while in the right one the top two cells of the right column have no landing point at all and the whole group falls as soon as settlement begins.

```shapegrid
meta: n = 4 (two-column half shape), H = 4
caption: Side-by-side comparison of the criterion for two-column half shapes at four layers: both figures pass every column condition A, and the difference lies only in how the two columns land as a whole
wrap: off
cols: q0 q1
z3: .  .
z2: .  .
z1: C  N
z0: N  .
note: the N of the right column bonds with the crystal of the left column on the same layer and is then held by the ground cell
---
wrap: off
cols: q0 q1
z3: .  C
z2: .  N
z1: N  .
z0: N  .
note: the crystal group has no same-layer edge to the left column; the N below the gap belongs to another group
```

### The unique suspended landing at four layers: one in-corner top break

The `· N · C` form mentioned in step 3 is the only column form at four layers that needs a top break. Its corner is assembled in the following order: the main column takes `· N C`, the adjacent near column takes `C N`, the far side takes a pin column `P P N`, and the opposite side takes a full-height crystal column. The opposite crystal column is same-layer adjacent to the bottom crystal of the near column and belongs to one crystal fusion component; after the pin push truncates the top layer on the opposite side that component is no longer complete, and the two vanish together; the two `N` cells of the main column and of the near column then rise one layer together with the target crystal, and the target crystal is held by head-to-tail ring bonding through the `N` on layer 3 of the far column. After that, stack the layer-2 pin and the layer-3 `N` of the near column, cut away the far column and the opposite column, and what remains is exactly the target column with a compliant pillar.

```shapegrid
meta: H = 4
caption: Corner construction for a suspended-landing column at four layers: the top break lifts the target crystal, and the temporary columns are cut away after the pin column is added
title: Four-column assembly before the top break
cols: q0 q1 q2 q3
z3: .  .  C  .
z2: C  .  C  N
z1: N  N  C  P
z0: .  C  C  P
VVV Pin + F
cols: q0 q1 q2 q3
z3: C . . N
z2: . . . P
z1: N N . P
z0: . P@new P@new P@new
```

The near column first stacks one pin and then one ordinary corner; each of the two feeds supplies a single layer. Then the right half is cut out, and the left half leaves through the other output at the same time.

```shapegrid
meta: H = 4
caption: The first single-layer stack supplies the layer-2 pin of the near column
cols: q0 q1 q2 q3
z3: C . . N
z2: . . . P
z1: N N . P
z0: . P P P
---
cols: q0 q1 q2 q3
z3: . . . .
z2: . . . .
z1: . . . .
z0: . P@2 . .
MERGE Stack + F
cols: q0 q1 q2 q3
z3: C . . N
z2: . P@2 . P
z1: N N . P
z0: . P P P
```

```shapegrid
meta: n = 4, H = 4
caption: After the top cell of the near column is stacked, the target and the pillar are cut out
cols: q0 q1 q2 q3
z3: C . . N
z2: . P . P
z1: N N . P
z0: . P P P
---
cols: q0 q1 q2 q3
z3: . . . .
z2: . . . .
z1: . . . .
z0: . N@2 . .
MERGE Stack + F
cols: q0 q1 q2 q3
z3: C N@2 . N
z2: . P . P
z1: N N . P
z0: . P P P
SPLIT Cut (left half) + F | Cut (right half) + F
wrap: off
cols: q2 q3
z3: . N
z2: . P
z1: . P
z0: P P
---
wrap: off
cols: q0 q1
z3: C N@2
z2: . P
z1: N N
z0: . P
```

The lower right figure is `· N · C` with its `P N P N` pillar. The next chapter generalizes this construction, taking the crystal gap and the landing of the ordinary cell as parameters.

### One tail push is exactly necessary in the worst case at four layers

The criterion settles the half shape, but a full shape still needs a tail segment. The first intuition at four layers is that pure appending stacks suffice; they do not: sometimes the tail cannot avoid one pin push, and exactly one suffices.

**Theorem 1.3 (Tight bound on tail pin pushes at four layers).** At four quadrants and four layers every manufacturable target has a manufacturing recipe with tail push count at most $1$; and there exists a target that no recipe can build without one tail pin push. The worst-case minimum tail push count is therefore exactly $1$.

**Proof.** By Proposition 1.1, $h \le 3$ at four layers gives $k \le 2$. Only $k = 2$ has to be excluded.

Take a two-push route for a crystal-bearing target. If all retained crystals come from the ground, Proposition 1.1 rewrites it directly to zero tail pushes. Otherwise one retained crystal sits on layer 1 of the start; rotate it to $q_0$. Using the [low-source standard form](../../proofs/07-reductions.md#s07-08), every ground crystal to be deleted fuses with one layer-1 crystal to be deleted. Same-layer crystals in $q_1$, $q_3$ would fuse with the retained crystal, so only $q_2$ can carry an independent component to be deleted, and at least one of the two pin pushes has no low deletion. A crystal-free target can be stacked layer by layer directly.

Take that pin push with no low crystal deletion. Raise the old lower part by one layer in advance: preplace bottom pins wherever the original ground was occupied, move the cells whose "first ground contact" happened early into the ground of the new start, and let the remaining ordinary cells that can descend be supplied in order by the landing records—if they adhered to a fixed ordinary cell they would fall together with it and carry no support for a fixed cell, so removing them breaks no support. After renumbering the deletion time slots, extend each crystal column to the new aligned height; the tower base stays on layer 2, at least one layer higher. Since this pin push deletes no low crystal and lifts the whole lower part by one layer, its effect is "one whole lift performed early", replaying the remaining records omits it, and the cell-by-cell correspondence is preserved. Every recipe with $k = 2$ therefore rewrites to one with $k \le 1$.

The lower bound comes from the start and the target given below: any zero-push recipe requires some two-column half shape to retain an `N` with no landing point, which contradicts the stability that half shape must have. Q.E.D.

The witness takes a three-layer target; the start consists of two individually stable half shapes, and after they are joined one pin push reaches the target cell for cell:

```shapegrid
meta: H = 4
caption: Tight witness for one tail pin push at four layers: both half shapes are individually stable and columnwise compliant, and one pin push after the swap into a start gives the target; no zero-push route exists
title: Start of two half shapes
cols: q0 q1 q2 q3
z3: .  .  C  .
z2: .  .  C  .
z1: C  N  C  N
z0: N  .  C  .
VVV Pin + F
title: Target
cols: q0 q1 q2 q3
z2: C  N  .  N
z1: N  .  .  .
z0: P  .  P  .
```

The pin push truncates the top layer of the opposite full-height crystal column, the whole fusion component is destroyed with it, and $q_2$ keeps only the newly added ground pin; the other three columns rise one layer as a whole, and the two `N` cells that were on the ground or against a neighboring column land on layers 1 and 2, completing the target exactly. Zero tail pushes are impossible: the layer-2 crystal of $q_0$ must already exist in the start, so layers 0 and 1 of $q_0$ are in the start as well; the layer-2 `N` cells of $q_1$ and $q_3$ each have an empty cell directly below them and cannot be merged into one added block (the retained crystal and an empty column lie between them), so they must also be in the start. But any two-column split puts the crystal of $q_0$ together with only one of these `N` cells in the same half shape, and the `N` of the other half has neither a same-layer non-pin neighbor nor a blocker directly below, so it is not a manufacturable half shape. Both cut directions contradict.

## Local half shapes and full-shape reverse derivation at four quadrants and five layers

### Peeling the last appending segment: the reverse stacking criterion

Once the height reaches five layers the first step is no longer "find a half shape" but "see how much of the last manufacturing segment can be peeled off". A pure `N`/`P` appending segment (several stacks) is the easiest to peel, because its inverse images can be enumerated column by column.

**Theorem 2.1 (Reverse stacking criterion).** Let the lower input $D$ belong to $\mathcal{K}$. If $T$ is obtained from $D$ by one appending segment of single-layer `N`, `P` feed, then

1. $D$ is a columnwise prefix of $T$ and retains every crystal of $T$;
2. write $\Delta = T \setminus D$. $\Delta$ contains only `N` and `P`; after grouping $\Delta$ by same-layer horizontally adjacent `N`, every block touches the ground in $T$ or has at least one member with a nonempty cell directly below, and every $P$ likewise touches the ground in $T$ or has a direct blocker below.

Conversely, if $D \in \mathcal{K}$ and both conditions hold, one segment of layer-by-layer appending reproduces $D$ to $T$.

**Proof.** Consider necessity first. Appending moves no old cell, creates no new crystal, and deletes no cell, and feed can only stop above an existing column top after landing; the old cells therefore keep their original layer numbers and labels, the sequence of every column of $T$ extends the sequence of the same column of $D$—that is, $D$ is a columnwise prefix—and every crystal of $D$ stays in $T$. Condition 2 comes from the landing: one feed segment settles as a whole according to horizontal adhesion groups, and a new block with no grounded member and no member with a nonempty cell directly below would land lower; a pin adheres to no cell, so every new $P$ must obtain ground contact or a direct blocker on its own.

Consider sufficiency. Stack $\Delta$ layer by layer in increasing layer number, one single-layer feed per layer: the landing blocker of each block in that layer is provided either by $D$ or by a lower layer, so the block stays entirely on that layer; a layer without `N` receives only isolated $P$ cells, each directly supported by a target cell already in place. After the layers are executed in order, the output of every layer agrees cell for cell with that layer of $T$, and the final state is $T$. Q.E.D.

This criterion is independent of the height cap, and the five-layer implementation needs only four prefix cursors: write $n_q$ for the number of nonempty target cells in column $q$, of which $r_q$ cells run from the bottom up to the highest crystal, and $r_q=0$ when the column holds no crystal. A prefix retains the first $p_q$ cells with $r_q\le p_q\le n_q$. The number of combinations is at most $6^4 = 1296$, and the forced prefix closure tightens the actual candidates further (Chapter 4).

### Five-layer half shapes: one parameter set for suspended landings

All the extra difficulty of five layers over four gathers in one place: once a cavity appears directly below a crystal, the static recipe "fill with auxiliary crystals and then cut them away" no longer holds, because the ordinary cells below the cavity must reach a specified layer through one top break. The minimal five-layer instance has a crystal on layer $r$ of the main column with an empty run below it, and the nearest `N` below landing on layer $m$.

**Theorem 2.2 (Two-column half criterion at five layers).** Let $T$ be a nonempty standard half shape of height at most five layers. Then $T$ is manufacturable if and only if $T$ is two-column stable and both columns $q_0, q_1$ satisfy column condition A.

**Proof.** Necessity is the same as in Theorem 1.2: $\mathcal{R}(4,5) \subseteq \mathcal{K}$, and every column satisfies rules A1–A4.

Sufficiency keeps the four-step skeleton and replaces only step 3 by a general construction. Suppose the main column has a crystal on layer $r$ with an empty cell directly below it, and the nearest `N` target landing below it is on layer $m$. Five layers and rule A together force $r \in \{3, 4\}$ and $1 \le m \le r - 2$: the gap needs one cell, its lower edge must be an `N`, room must remain below for "a landing below $m$", and no second target crystal may lie below $m$, since otherwise the lower crystal, the adjacent `N`, another `N` with an empty cell below it, the gap, and the upper crystal would need at least six layers.

The whole construction is thus decided by three parameters: the layer $r$ of the upper end of the gap, the landing layer $m$, and whether the ground target is empty, `N`, or `P`. The shape, the length, and the crystal deletion mask of the main column and the near-anchor column are written out directly from these three parameters, and the near-anchor column uniformly takes

$$A = N^{\,m-1}\, C^{\,r-m-1}\, N ,$$

The adjacent column chooses its pin slot position from $r, m$, and a full-height crystal column stands on the opposite side. The assembly order is fixed: first build the independent crystal prefix of the main column (including its filler crystals), add `N`/`P` helpers layer by layer, connect the near-anchor column and the pin-slot column, perform one top break, and finally append the `N`/`P` tail above the highest crystal layer by layer and half cut away the temporary support columns. The top break lifts the suspended ordinary cells of the main column and of the near-anchor column to layer $r-1$ together, and both then land on layer $m$ by the same landing formula: the highest blocker supplied by the near-anchor column is exactly $m - 1$, so the landing is uniquely determined; when the ground target is `N`, its pre-state is placed on layer $r-3$ and falls back to the ground on its own after the top break; when the ground target is `P`, the bottom sacrifice crystal of the main column is deleted, and the ground pin produced by the bottom occupancy before that deletion is kept; when the ground target is empty, no pin is added. The landing, the pin insertion, and the fusion separation depend only on $r, m$ and the ground material, and do not depend on color labels.

Finally the two corners are joined, a half cut retains $q_0, q_1$, and settlement groups by $T$ itself, as in step 4 of Theorem 1.2. Q.E.D.

This parameterization removed a historical burden. The early implementation branched on the complete five-cell column string and produced eight distinct "hard modes"; they are in fact different values of one $(r, m)$ construction. The current implementation keeps only two mechanisms: direct release without a suspended landing, and one top break with a suspended landing; a crystal-free column uses the same two-corner flow, and the corresponding corner is skipped when the target column is empty. The criterion, the labels, and the output are unchanged, and the branch count drops from "matching a string" to "reading three parameters".

### Pin inverse-image families: classified only by the top-layer crystal mask

Pin inverse images at five layers are no longer enumerated cell by cell. The physical effect of one pin push is "delete the top layer, raise everything one layer, insert pins where the old ground was nonempty", so almost all the freedom of an inverse image sits in the top layer.

**Definition 2.1 (Pin inverse-image family).** Fix the output $P$. The inputs $D$ satisfying the following four conditions are grouped into families by their top-layer crystal mask:

1. every retained crystal of $P$ comes from the cell one layer lower in the same column, and its label is restored unchanged;
2. the `N`/`P` cells other than the new ground pins are restored into the first four layers preserving column order, with source layer $a$ and output layer $z$ satisfying $a + 1 \ge z$;
3. every unoccupied source cell is either empty or holds an auxiliary crystal that finally vanishes, and an auxiliary crystal must not be adjacent to a mandatory crystal (vertically in the same column or horizontally on the same layer), since it would then belong to the same fusion component as a retained crystal and share its fate; the input ground occupancy agrees with the ground-pin mask of the output;
4. the fifth layer affects only fusion deletion, so one first decides with the largest permitted crystal cap and then filters on its submasks.

If a column has $f$ mandatory crystals and $a$ non-crystal cells to place, the candidates in the first four layers number at most $\binom{H-1-f}{a} 2^{\,H-1-f-a}$; more cells to place than free slots is rejected at once. The top layer allows at most one choice out of four per column. The number of physical inverse-image families of one parent target therefore has a loose upper bound of order $2^{24}$, and the actual number of members in a family is decided by the cap mask.

The third and the fourth of these conditions are necessary rather than technical tricks. As soon as an auxiliary crystal is adjacent to a retained crystal it enters the same fusion component, and deleting that component inevitably destroys the retained crystal; the top-layer mask decides which fusion components are truncated, and only components reached by the cap vanish.

### Two tail pushes are exactly necessary in the worst case at five layers

**Theorem 2.3 (Tight bound on tail pin pushes at five layers).** At four quadrants and five layers every manufacturable target has a manufacturing recipe with tail push count at most $2$; if layer 4 of the target holds no retained crystal, the count is at most $1$. There exists a target that must use both. The worst-case minimum tail push count is therefore exactly $2$.

**Proof.** By Proposition 1.1, $h \le 4$ at five layers gives $k \le 3$. Only one more push has to be saved.

In a three-push route the retained crystals can only come from layers 0 and 1 of the start. If all come from the ground, Proposition 1.1 gives a zero-push route. Otherwise take one retained crystal on layer 1, rotate it to $q_0$ as in the four-layer proof, and construct the low-part standard form. Four quadrants admit only one deletable low crystal column, so at least one of the three time slots can be rewritten by the whole-lift argument of Theorem 1.3. The remaining crystal columns at five layers can be extended by one more layer, and the supports and first-landing records after the lift stay valid, so at most two pushes are needed. If layer 4 of the target holds no retained crystal and the chosen route still uses two pushes, its retained crystals again come only from layers 0 and 1 of the start; when all touch the ground the route becomes zero pushes, and in the remaining cases at most one low deletion is left, so the same argument saves one push and at most one remains.

The lower bound is given by the figure below. The two half shapes are individually stable: the ground `N` of the first half holds the layer-1 crystal, which in turn holds the layer-2 crystal of $q_0$; the crystal column of the second half is suspended above an empty cell on layer 1 and forms a pin-containing interlocking ring through the far `N` on layer 4, the pin on layer 3, and the `N` on layer 2, stable inside a true half cut. The first push deletes the crystal column together with the far `N` on layer 4, and the layer-2 `N` of $q_3$ rises to layer 3 and stops there, adhering to the retained crystal through head-to-tail ring bonding; the second push truncates the pin that has become layer 4, lifts the remaining cells, and adds one bottom pin to each of the two middle columns. No stacking is needed between the two pushes.

Zero pushes and one push are both excluded. Zero pushes require the start to contain all retained crystals and both `N` cells without a blocker below, while the two supports require $q_1, q_0, q_3$ to sit in one half, and a half has only two columns; with one push the layer-3 ordinary cell of $q_0$ must come from layer 2 of the input and the highest ordinary cell of $q_3$ from layer 3 of the input, both are fixed after that push, the remaining lower cells can only be empty or pins, and the columnwise check yields the contradiction "the cell below an auxiliary crystal must be empty, yet the grounded pin prefix gains one more cell", so both cut directions violate half-cut stability. Two pushes are therefore tight. Q.E.D.

```shapegrid
meta: H = 5
caption: Tight witness for two tail pin pushes at five layers: the second half of the first panel contains a suspended crystal column and a pin ring, and two pin pushes reach the target cell for cell with no stacking between them
title: Start of two half shapes
cols: q0 q1 q2 q3
z4: .  .  C  N
z3: .  .  C  P
z2: C  .  C  N
z1: N  C  .  .
z0: .  N  N  .
VVV Pin + F
title: After the first pin push
cols: q0 q1 q2 q3
z4: .  .  .  P
z3: C  .  .  N
z2: N  C  .  .
z1: .  N  N  .
z0: .  P  P  .
VVV Pin + F
title: Target
cols: q0 q1 q2 q3
z4: C  .  .  N
z3: N  C  .  .
z2: .  N  N  .
z1: .  P  P  .
z0: .  P  P  .
```

### Five-layer completeness and manufacturing-tree size

**Theorem 2.4 (Five-layer completeness and node bound).** The decision procedure at five layers runs as follows: first check the column conditions and $\mathcal{K}$ of the target, and test the candidate swap starts with the two-column half criterion; then enumerate the finite sequences of "reverse stacking plus one pin inverse-image family" up to the depth bound, lowering the lowest retained crystal by one layer at every step; when the remaining depth is zero, finish with the starting family and the criterion of Theorem 2.2. This procedure returns a manufacturing tree equal to the target cell for cell exactly when the target is manufacturable, and negates it only after every branch is exhausted. Moreover every manufacturable target has a manufacturing tree with at most

$$573 + 3 + 4 \times 10 = 616$$

nodes.

**Proof.** Termination: the prefixes of every layer, the members of every family, and the choices of every appending segment are finite; every pin inverse image strictly lowers the lowest retained crystal, and the search ends once the lowest crystal touches the ground; the inverse-image families available to one parent target have a loose upper bound of order $2^{24}$ but still form a finite set.

Soundness: every leaf comes from a direct construction with a real certificate—the half shapes of the starting family are given by the corner construction of Theorem 2.2, a compact shape by columnwise crystallization followed by a cut, and basic feed by direct use; upward, only real pin pushes and layer-by-layer appending are executed and the complete result is compared at every step, so each returned step is a machine sequence executable in game and the final state is exactly the target.

Completeness: take the manufacturing tree of any manufacturable target. Trace back along the stacking lower-input branch and the inputs of pin pushes and rotations until the last cut, swap, crystallization, or basic input node. A stacking segment is restored to a columnwise prefix by the inverse relation of Theorem 2.1; a crystallization output is a compact shape whose subtree can be replaced wholesale by a columnwise construction; a cut output is an independent half shape, and a swap output is joined from two half shapes—exactly the starting family. Beyond the start only rotations, appending, and pin pushes remain, net rotation merges into the end of the segment, and the depth is bounded by Proposition 1.1. The procedure therefore has a candidate that hits the target. Conversely, if every branch is exhausted without a hit, assuming the target manufacturable would produce an already traversed candidate through the rewrite above, a contradiction.

Node bound: every manufacturable standard half shape has at most $2 \times 140 + 4 + 1 = 285$ nodes, where a simple corner without a suspended landing takes at most $61$ (crystal prefix and `N`/`P` suffix at most $33$, outer independent pillar at most $20$, joint at most $4$, half cut and orientation restoration at most $4$), and a corner with a suspended landing takes the loose upper bound $140$ (initial three-column manufacture and joint $51$, first half cut $3$, outer ordinary pillar and support handover $16$, near-anchor column and handover $20$, crystal spine and temporary pin column $35$, pin push with helper feed and final cut $13$, summing to at most $138$). Two half shapes plus orientation and swap form the start, at most $573$. A standard tail has at most three pin pushes and at most four appending segments, each with at most five single-layer feeds and five stacks, that is at most $10$ nodes. The total upper bound is $573 + 3 + 40 = 616$. This is an existence bound, neither a shortest step count nor a performance estimate. Q.E.D.

### The sum of local conditions is not enough

The criterion is tight at the half-shape level and not at the full-shape level. The three-layer target below is columnwise compliant and belongs to $\mathcal{K}$ as a whole, yet it cannot be manufactured.

**Example 2.1 (A three-layer non-manufacturable target that passes both the column conditions and the stable class).** Its cells are shown in the figure below.

Every column satisfies rule A; the large group on layer 3 reaches the ground through layers 1 and 0 of $q_2$, so the target belongs to $\mathcal{K}$. Yet it cannot be manufactured.

**Proof.** Consider zero tail pushes first. If some manufacturable $D$ yields this target through one appending segment, then the ground `N` of $q_0$ and the layer-2 crystal must both be retained; to keep that crystal, $D$ must retain the layer-2 `N` cells of $q_1, q_2$ (otherwise the group of the crystal loses its direct support), and the columnwise prefix condition of $q_2$ then forces its two lower cells to be retained. The only possible manufacturable appended pre-state is therefore the target itself. But the target does not belong to the starting family: cut along either pair of complementary halves, and the side containing $q_0$ cannot keep the layer-2 crystal—$\{q_0, q_1\}$ lacks the support of $q_2$, and $\{q_3, q_0\}$ has no same-layer helper. The two figures below are these half shapes; the `N` below the gap belongs to another group, so the crystal group has no landing point.

```shapegrid
meta: n = 4, H = 3
caption: The three-layer target and its half shapes in both cut directions: the column conditions and the stable class both pass, yet both half shapes lose their landing, so the target is not in the starting family
cols: q0 q1 q2 q3
z2: C  N  N  .
z1: .  .  N  .
z0: N  .  N  .
---
title: Cut direction q0–q1
wrap: off
cols: q0 q1
z2: C  N
z1: .  .
z0: N  .
---
title: Cut direction q3–q0
wrap: off
cols: q3 q0
z2: .  C
z1: .  .
z0: .  N
```

Now consider one push. If the input of the last pin push is $W$, the layer-2 crystal of $q_0$ forces a crystal on layer 1 of the same column in $W$; the ground target is `N`, so the ground of $W$ must be empty, since otherwise the pin push inevitably adds a ground pin that cannot vanish. The source of the ground `N` must lie below the layer-1 crystal of $W$, and only the ground cell required to be empty remains there; an `N` from above cannot descend through the retained crystal either. Contradiction. Two or more pin pushes would lift the retained crystal above layer 3, contradicting a target that occupies 3 layers. The target is therefore not manufacturable. Q.E.D.

This counterexample sets the boundary: a real gap separates $\mathcal{K} \cap \mathcal{A}$ from $\mathcal{R}(4,5)$, and any criterion built by "summing local conditions" admits such targets. That is also why the arbitrary-height algorithm of Chapter 4 does not stop at $\mathcal{K} \cap \mathcal{A}$ but must continue with a full-shape reverse derivation of the tail.

## Arbitrary shared height: columns with pillars and the forced prefix closure

### Two things that fail as the height grows

When the cap is pushed from five layers to an arbitrary $H$, two conclusions can no longer be carried over directly.

The first is the sufficiency direction for half shapes. A five-layer suspended landing has only the two integer parameters $(r, m)$, and every vertex of the construction stays within layer 4; once $H$ grows, one column can hold more than two crystals with gaps, the landing can lie below two or more runs of ordinary material, and the move "lift the landing cells to layer $r-1$" no longer suffices. The construction then switches to an ordinary support column: as soon as the target column satisfies the shared column conditions (pins have direct support, the pins below the crystals form a grounded prefix, a non-highest crystal has a direct cap above, a cavity below a crystal needs ordinary resources, and a gap between two crystals needs at least two ordinary cells), and satisfies either "the ground is a pin, or at least two empty cells lie below the lowest crystal" or "the base of every suspended crystal segment is either three consecutive crystals or a vertically adjacent `NN` pair between it and the nearest crystal below", the target column together with an adjacent all-ordinary pillar can be built within the same $H$.

The second is the division of labor between decision and construction. Once $H$ grows, two-column stability is no longer equivalent to manufacturability: a half shape can stand on an internal pin ring that spans both columns, and that ring does not exist inside a true half cut. The criterion then becomes "either the target itself is stable and both columns pass the column conditions, or the group containing the lower highest crystal determines a unique reverse lift of an ordinary pair, both columns of the pre-state pass the column conditions, and one real descent returns to the target", and the descent after the reverse lift can be checked by local conditions, with no need to rebuild a general physical simulation for every candidate.

Neither change touches the algorithm skeleton; both only change the criterion at the leaves.

### Forced prefix closure: compressing 1296 candidates into the unique minimal start

Even with the criteria complete, a zero-push start still requires enumerating prefixes column by column. As $H$ grows each column offers $H+1$ candidates and the count $(H+1)^4$ is no longer acceptable. The enumeration can be shown to be redundant: the great majority of cells belong to every feasible start.

**Definition 3.1 (Crystal-preserving prefix and forced cell).** Fix a cut direction. A columnwise prefix of $T$ that retains every crystal of $T$ is a **crystal-preserving prefix**. A target cell that belongs to every feasible crystal-preserving prefix of $T$ is a **forced cell**.

**Theorem 3.1 (Minimality of the forced prefix closure).** Fix a cut direction and start from the smallest crystal-preserving prefix $U_0$ that contains every crystal of each column. Repeatedly perform two kinds of cell addition. (i) For every currently unstable crystal group of the two half shapes, add the lowest target `N` witness that can supply an external blocker, together with its column prefix; if such a witness does not exist, reject this cut direction. (ii) Group the difference $\Delta = T \setminus U$ into horizontal `N` blocks and single `P` cells, move every whole block without direct support below it in the target into $U$, and complete the column prefixes. If some round adds no cell, the resulting $U^{*}$ is the unique smallest prefix for this cut direction that is "both halves stable with $\Delta$ appendable"; if some required witness is missing during the process, this cut direction has no zero-push source.

**Proof.** Induct on the loop invariant "the current prefix is contained in every feasible source $V$".

The initial value holds: appending can bring in no new crystal and cannot insert a new cell below an old column top, so every feasible $V$ contains the highest crystal of each column and all target cells below it. An addition of kind (i) is necessary: an `N` in the region above a newly added highest crystal can only act as a leaf of another cell on the same layer and cannot merge two existing crystal groups; the column that can add such a leaf must be one whose highest crystal is lower, and since the prefix of that column forms a chain in height, its lowest qualifying leaf belongs to every stable extension. A pure `N` group occupies one layer only, and its only possible new support is an `N` of another column on the same layer together with that cell's blocker below, which again belongs to every stable extension. An addition of kind (ii) is necessary: appending only removes cells from a bad block, the remaining sub-block still has no support below it in the target, and it can never settle.

At termination $U^{*}$ itself satisfies both requirements, so it is a feasible solution; and since every added cell is forced, it is contained in every feasible solution and is the unique minimum. Each round adds at least one occupied target cell, so every cut direction grows at most $4H$ times. The criterion only needs to scan the pin prefix, crystal-segment lengths (saturated at 3), adjacent `NN` endpoints, the count of empty cells before the lowest crystal (saturated at 2), and two-column stability, at $O(H)$ per round and $O(H^{2})$ for the whole decision. Q.E.D.

What matters is how the result is used: the criterion need not be rerun for every larger prefix. Two stable prefixes that contain all crystals and differ only in the `N`/`P` tail above the highest crystal share the same crystal core, so their column conditions, the two highest crystals chosen by the joint candidate, and the reverse lift position all depend only on that core, and they pass or fail together. Whether "some larger prefix can be manufactured" therefore never branches on the tail, and the closure result is the unique verdict.

### Depth bound and complete reverse derivation

Joining reverse stacking, pin inverse-image families, and the start closure gives the decision procedure for arbitrary height. The depth no longer comes from trials but from the target itself.

**Theorem 3.2 (Complete reverse derivation without a half-shape catalog).** Fix four quadrants and shared height $H \ge 2$ with zero-based layer numbers. For a crystal-bearing target $T$, let $h_{-}, h_{+}$ be the lowest and the highest crystal layers of the whole shape; for every crystal-bearing column $q$, let $c_q$ be the lowest crystal layer of that column, $m_q$ the number of ordinary cells below it, and $\delta_q$ whether those layers contain an empty cell. Define

$$b(T) = \min\left( h_{-},\ \max(0, h_{+} - 1),\ \min_{q}( c_q - m_q - \delta_q ) \right).$$

Then the following procedure, which checks reverse stacking and pin inverse images and switches to the start closure and the two-column criterion once the remaining depth is zero, returns a manufacturing tree equal to $T$ cell for cell exactly when $T$ is manufacturable, and strictly negates it once every candidate is exhausted.

**Proof.** Each of the three terms of the depth bound has its own source. $h_{-}$: every pin inverse image lowers the lowest retained crystal by one layer, and nothing lowers further once it touches the ground. $\max(0, h_{+}-1)$: Proposition 1.1. $\min_q (c_q - m_q - \delta_q)$: the ordinary cells and empty cells below the lowest crystal of column $q$ neither move nor increase, and each pin push raises the whole column by one layer, so the pushes stop after these materials are exhausted. Taking the minimum of the three terms gives $b(T)$.

Soundness follows by construction. Reverse stacking is filtered by the criterion of Theorem 2.1 (its proof uses only "old cells do not move" and the landing formula, independent of the height cap, and the prefix count is at most $(H+1)^4$); a reverse pin restores according to the four conditions of Definition 2.1, preserving column order, agreeing on the bottom occupancy and the ground-pin mask, and forbidding auxiliary crystals adjacent to retained ones, and a candidate is kept only after the real forward equality checks out; once the remaining depth is zero, the closure of Theorem 3.1 gives the unique minimal start, and the column-with-pillar construction or the pair reverse lift actually builds both half shapes, which are then joined by a swap. Every step corresponds to a forward machine action and is compared cell by cell on return, so the recipe is real.

Completeness rests on rewriting a real manufacturing tree. Trace back along the lower-input branch and the single inputs until the last cut, swap, crystallization, or basic input node: a stacking segment is restored to a columnwise prefix by Theorem 2.1; a crystallization output is a compact shape whose subtree can be replaced wholesale by a columnwise construction; and the outputs of a cut and of a swap are exactly the two half shapes. Rotations after the start merge into the end of the segment, the tail keeps only appending and pin pushes, and the push count is bounded by $b(T)$. Every manufacturable target therefore lies inside the checked candidate set; conversely, if the candidate set is exhausted without a hit, assuming the target manufacturable produces an already checked candidate, a contradiction. Termination follows from "the prefixes of every layer are finite, the members of every family are finite, and every inverse image strictly lowers the lowest retained crystal". Q.E.D.

**Corollary 3.3 (Equivalence for all four-quadrant shapes).** For every $H \ge 2$ the decision and construction of Theorem 3.2 give

$$\mathcal{C}(4,H) = \mathcal{R}(4,H) .$$

At the same time $\mathcal{K} \cap \mathcal{A}$ is strictly larger: Example 2.1 belongs to $\mathcal{K} \cap \mathcal{A}$ at five layers but not to $\mathcal{R}(4,5)$.

### Boundaries and open ends

Three boundaries must be stated explicitly so that a bound is not mistaken for a conclusion.

First, $b(T)$ bounds the search depth, not the running time. The physical inverse-image families of one parent target reach order $2^{24}$, the actual member count of a family is multiplied by the choice of cap mask, and the candidate count can still be large; a depth of only three or four layers does not mean a short wait.

Second, 616 is an existence bound on nodes and holds only up to five layers. As $H$ grows the corner construction is replaced by the column-with-pillar version, the node bound rises with it, and it has not been compressed back to a constant.

Third, six quadrants do not satisfy the $\mathcal{K}$ closure of four quadrants: the geometric fact of a narrow half shape that "one layer holds at most two non-adhering groups" fails in the half shapes of the three cut directions, so suspended pin-free cycles can really appear. None of the recursions, depth bounds, or closures of this paper carries over to six quadrants, and Theory III starts again from three-column release and two families of forbidden patterns.

## Online checks and partial tables: footprint and search cost

The half-shape criterion, minimal prefix, and physical replay can run online. A partial table handles the step that branches most in a pin inverse image: generating source columns from a target column. Different targets can then reuse the same column generation rules.

For a three-symbol projection, count empty cells, crystals, and ordinary cells or pins as three classes. The full-grid key space has $3^{4H}$ words, about 3.5 billion at five layers. Reachable shapes occupy only part of that space, and exact recognition still has to distinguish ordinary cells from pins. Even this coarse full-grid ROM has an exponentially growing key space. The corresponding single-column key space is $O(3^H)$. This counts logical keys. An exact table also needs to encode the ordinary/pin distinction and the source witnesses associated with each key.

Table-free inverse search also has a combinatorial cost. Before checking column constraints and crystal deletion, each source cell below the cap has up to four roles: empty, ordinary, pin, or crystal. That gives up to $(4^{H-1})^4$ assignments over four columns, with a separate choice of cap. Source generation can first constrain each column by the order of retained cells, the ground pin, and the retained crystal positions. It then checks fusion against the crystal cap mask and replays settlement. An empty site, ordinary cell, or pin in the cap is truncated, so candidates with the same lower rows and crystal cap share one settlement check. The role transition rules can be reused at every height with a constant-size rule table. Row indices, the target cells to match, the candidate count, and replay still depend on the input.

The depth bound $b(T)$ in Theorem 3.2 is independent of the column-word implementation. A target with a ground crystal needs no pin attempts in the tail. For a manufacturable crystal-bearing target let $p_{\min}(T)$ be its minimum tail pin count. The zero-based highest crystal layer $h_+$ is at most $H-1$, so for $H\ge 2$, $p_{\min}(T)\le b(T)\le H-2$. Crystal-free targets admit a zero-pin tail. The bound limits the number of tail pins. The number of candidates at each step still depends on the target.

### Measurements at five layers

The following `4q5l` figures compare time multiplexing and two source ROMs. Platform counts are estimates for `3×3` platforms at 60%–75% three-dimensional utilization. Attempt and rejection figures were measured for this implementation. [Engineering comparison](../../../README.md#engineering-balance-online-rules-vs-partial-tables)

| Scheme | Gates | Source ROM rows | Compute entities | Est. platforms | `I3 / I4` max attempts | Slowest rejection |
|---|---:|---:|---:|---:|---:|---:|
| R2 baseline, no time multiplexing | 22,202 | 229 | 32,757 | 55–82 | 2,122 / 8,727 | 194,811 |
| R3 single lane, generic mask table | 5,805 | 58 | 8,167 | 17–29 | 4,240 / 22,762 | 55,858 |
| R3 single lane, exact column words | 6,147 | 229 | 8,851 | 18–31 | 2,122 / 177 | 20,517 |

On one R3 lane, the exact column-word table adds 171 ROM rows, 684 compute entities, and roughly one or two platforms. Maximum `I4` attempts fall to about $1/129$ of the previous value, and the slowest rejection falls to about $1/2.7$. Among these three measured designs, the generic mask table takes the least space and the exact column-word table gives the lowest worst-case attempt and rejection counts. At arbitrary height the theorem supplies the pruning bound. Entity counts and rejection times depend on the layout and scheduling.

## References and Proof Volume Index

| Module and symbol | Content in this paper | GitHub source location |
|---|---|---|
| `CornerBuilder.accepts_half` | Two-column half criterion at four and five layers | [corners.py L59–L66](../../../synthesis/corners.py#L59-L66) |
| `CornerBuilder.build` | Branching between direct release and the landing-parameter top break | [corners.py L110–L131](../../../synthesis/corners.py#L110-L131) |
| `Constructor.paired_halves` | Joint of two corners as a half-shape start | [construct.py L52–L82](../../../synthesis/construct.py#L52-L82) |
| `Solver4.solve` | Depth bound $b(T)$ and the complete tail search | [solver4.py L37–L61](../../../synthesis/solver4.py#L37-L61) |
| `Solver4._tail` | Finite recursion over appending segments and pin inverse images | [solver4.py L80–L114](../../../synthesis/solver4.py#L80-L114) |
| `pin_families` | Five-layer pin inverse-image families | [inverse.py L258–L322](../../../synthesis/inverse.py#L258-L322) |
| `pin_predecessors` | Column source generation and shared settlement at arbitrary height | [inverse.py L50–L151](../../../synthesis/inverse.py#L50-L151) |
| `minimal_start` | Layer-by-layer cell addition of the forced prefix closure | [prefix_closure.py L118–L159](../../../synthesis/prefix_closure.py#L118-L159) |
| `pin_prefix_limits` | Source-capacity bound for columns without a ground pin | [pin_constraints.py L8–L14](../../../synthesis/pin_constraints.py#L8-L14) |

| Scope in this paper | Topic | Full proof volume location |
|---|---|---|
| Outer bound and terminology | Starting family, standard tail form, depth bound | [07-14 Four-layer tight bound](../../proofs/07-reductions.md#s07-14-four), [01-08 Prefix lemma](../../proofs/01-foundations.md#s01-08) |
| Four-layer criterion and one tail push | Two-column criterion, corner construction, `· N · C` top break, witness for one tail push | [02-03 Columnwise corner construction](../../proofs/02-four-quadrants.md#s02-03), [02-16 Four-layer half shapes](../../proofs/02-four-quadrants.md#s02-16), [07-14 Four layers](../../proofs/07-reductions.md#s07-14-four) |
| Five-layer reverse derivation and two tail pushes | Reverse stacking, landing parameters, inverse-image families, tight two-push bound and node bound | [02-06 Catalog-free reverse derivation](../../proofs/02-four-quadrants.md#s02-06), [02-08 One-tail-push counterexample](../../proofs/02-four-quadrants.md#s02-08), [07-14 Five layers](../../proofs/07-reductions.md#s07-14-five) |
| Closure at arbitrary height | Columns with pillars, pair reverse lift, forced prefix closure, $b(T)$ | [02-11 Columns with pillars](../../proofs/02-four-quadrants.md#s02-11), [02-13 Reduction of two candidates](../../proofs/02-four-quadrants.md#s02-13), [02-14 Zero-tail-push closure](../../proofs/02-four-quadrants.md#s02-14), [02-16 Complete reverse derivation](../../proofs/02-four-quadrants.md#s02-16) |
