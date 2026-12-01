# TMAM Theory IV: Six Quadrants and Five Layers: Suspended Pin-Free Cycles and Complete Decision

**Abstract.** Paper I bounds four-quadrant manufacturability at arbitrary height by $\mathcal{K} \cap \mathcal{A}$. Papers II and III give catalog-free criteria for four quadrants and for six quadrants at four layers, using `Solver4` and three-column peeling. At six quadrants and five layers (`6q5l`), a true half shape can contain a suspended pin-free cycle $H_3$, and swapping two same-orientation skeletons gives an unstable full shape $V_3$. We classify the non-$\mathcal{K}$ halves into $8 \times 12 = 96$ reflection classes, or $192$ oriented skeletons. Of the $69,744$ reflection-normalized keys where peeling fails in both directions, `FiveLayerHalf` certifies $40,711$ cell by cell and excludes $29,033$, leaving zero unresolved. The worst-case minimum for `6q5l` full shapes is $2$ tail pins. If the top layer contains no retained crystal, $1$ suffices.

**Keywords:** six quadrants and five layers; suspended pin-free cycles; 192 oriented skeletons; 69,744 normalized keys; tight two-tail-pin bound; `FiveLayerHalf`

## Introduction: Why Five Layers Leave the Existing Closure

### Existing Closure and the Out-of-Closure Point

Fix an even number of quadrants $n \ge 2$ and a layer cap $H \ge 2$. A shape is written as a four-state grid whose layer indices `z0..z(H-1)` run bottom to top and whose quadrant columns `q0..q(n-1)` close into a ring, each cell taking only empty (`.`), ordinary corner (`N`), crystal (`C`), or pin (`P`). Starting from single-layer crystal-free feed, the nonempty shapes reachable by any finite sequence of Rotate, Cut, Swap, Stack, Pin, Crystallize, and Tint form the **truly manufacturable set $\mathcal{R}(n, H)$**. Every processing stage that triggers falling, crystal shattering, or height truncation uses the same single-settlement operator $F$ (Paper I, Chapter 3).

$F$ only checks whether the cell directly below each adhesive group is ground or another group that does not disappear, so the support relation is local. By whether the support graph has a cycle and whether that cycle passes through an independent pin, stable shapes split into three classes: the **fully grounded class $\mathcal{G}$**, in which every group reaches ground along support edges; the **stable pin-bearing cycle class**, in which some group fails to reach ground but every group reaches ground or an independent pin; and the **suspended pin-free cycle class**, in which some group reaches neither ground nor a pin. The first two together form the **stabilizable class $\mathcal{K}$**, and the third is exactly the complement of $\mathcal{K}$. Four further necessary conditions kill a column from its history alone; together they form **rule A**, and the set of shapes whose every column satisfies rule A and whose bottom layer is nonempty is written $\mathcal{A}$ (Paper I, Chapter 4).

Paper I gives $\mathcal{R}(4, H) \subseteq \mathcal{K} \cap \mathcal{A}$ at four quadrants and arbitrary height: on the four-column ring two mutually non-adhesive groups can neither stagger their heights nor avoid adhering, so at some layer they form a fusion barrier that shuts out the chain of top-truncated crystal shattering, and Pin therefore cannot hollow out the support. Paper III pushes the three-column peeling criterion to six quadrants and four layers, where both the cut outputs and the full shapes still stay on stable halves. Both props rest on the same premise: a half has no room for a cycle free of ground and pins.

Three columns of width do hold a cycle; the obstacle is height. When a gap opens below the lowest crystal of a crystal spine, rule A demands that the first nonempty cell beneath it be an ordinary corner, so a suspended cycle first needs one full empty row separating the frame from the ground and then three rows for the cycle itself: $4$ rows above ground in total, which pushes the cap to exactly $H = 5$. The five-layer `6q5l` is the first mode falling inside this window, and the existing closure admits genuine counterexamples here.

### Four Research Questions

Written as questions that can be attacked one by one, the out-of-closure phenomenon becomes:

**Question one (skeletons).** How many geometries do non-$\mathcal{K}$ halves have?

**Question two (candidate domain).** After removing the halves that peel in one direction, how many stable candidates need an independent decision?

**Question three (decision).** Can this candidate domain be settled key by key, with an exact manufacturability certificate or an exclusion reason, without a catalog of halves?

**Question four (tail pins).** Once the halves are settled, how many tail pins does full-shape reverse search need in the worst case?

The four chapters below deliver the numbers $192$, $69,744$, $40,711$ and $29,033$, and $2$ in that order.

```flow
caption: The decision line of this paper: the out-of-closure witness reduces the problem to finitely many skeletons and finitely many candidates, which local constructions then close
start: 6q5l target | the K-class closure and the peeling criteria of Papers I to III no longer suffice here
down: first find the smallest out-of-closure witness
step: half H3 and full shape V3 | three columns interlock over z2..z4, with z1 a full empty row
down: exhaust the skeletons of all non-K halves
step: 8 middle columns and 12 opposite sides per crystal-spine direction | 192 oriented skeletons in total
down: reverse-engineer the remaining candidates from the skeletons
check: one-directional peeling succeeds, return directly | if both directions fail, the middle column holds two suspended non-pin groups
branch:
  ok: manufacturable | 40,711 normalized keys obtain cell-by-cell certificates
  fail: not manufacturable | 29,033 normalized keys are structurally excluded
endbranch
ok: candidate domain closed | all 69,744 normalized keys are resolved and the tail-pin bound tightens to 2
```

## Three-Column Halves and Two Out-of-Closure Witnesses

### Half Cuts, Halves, and Peeling Directions

At six quadrants a half cut splits the ring along two opposite seams into the two consecutive three-column segments `q0–q2` and `q3–q5`, each called a **true half**. A true half is real machine output: it passes the fusion-group check and then $F$ on its own, so it is stable and makes every column satisfy rule A.

Whether a stable half can be produced by deleting columns alone is decided by the **peeling direction**: peeling from the left succeeds exactly when, reading only the middle and right columns, every non-pin group confined to the middle column touches ground or has a nonempty cell directly beneath its lowest cell; peeling from the right takes the mirror condition (Reference Volume 03, Section 03-11). A half that fails in both directions **fails bidirectional peeling**; deleting columns is then no route, and only a local preimage remains.

The bidirectional failure domain is also deduplicated up to reflection: taking the edge column that catches the lower suspended group as the left fixes the mirror direction uniquely, and each reflection-normalized representative is a **normalized key**. The number of pins at the tail of a full-shape reverse search that lift retained crystals is the **tail-pin count**.

### The Suspended Pin-Free Cycle $H_3$

The smallest witness comes from one ordinary half cut. In the figure below the left half retains `q3–q5` and the right half retains `q0–q2`; the input is a stable full shape, and the three-column half output at the right branch is $H_3$.

```shapegrid
width: 300pt
meta: n = 6, H = 5
caption: The suspended pin-free cycle H3 obtained by taking the right half of a half cut (Cut 1 in, 2 out; the three-crystal pillar of the input reaches ground through column q3)
cols: q0 q1 q2 q3 q4 q5
z4: C@1 N@1 N@1 .   .   N@1
z3: C@1 .   N@1 .   .   N@1
z2: C@1 N@1 N@1 N@1 .   N@1
z1: .   .   .   N@1 .   P@1
z0: N@1 .   .   N@1 .   N@1
SPLIT Cut (left half) + F | Cut (right half) + F
wrap: off
cols: q3 q4 q5
z4: .   .   N@1
z3: .   .   N@1
z2: N@1 .   N@1
z1: N@1 .   P@1
z0: N@1 .   N@1
---
wrap: off
cols: q0 q1 q2
z4: C@1 N@1 N@1
z3: C@1 .   N@1
z2: C@1 N@1 N@1
z1: .   .   .
z0: N@1 .   .
```

Split the cells of $H_3$ into two blocks: the outer frame $G$ consists of the three-crystal run `z2..z4` of `q0` together with the two ordinary strips at `z4` and `z2`, and the single cell $B$ is the ordinary corner at $(z_3, q_2)$. Directly below $(z_4, q_2)$ of $G$ sits $B$, and directly below $B$ sits $(z_2, q_2)$ of $G$, so the two blocks block each other; and below the lowest `z2` row of $G$ lies a full empty row, while the `z0` ordinary corner of `q0` is separated from $G$ by `z1` and only two crystals adhere vertically, so this ordinary corner makes no contact. Hence $G$ and $B$ form a directed cycle in the support graph that contains neither ground nor a pin: $H_3$ is stable and $H_3 \notin \mathcal{K}$.

### Merging Same-Orientation Skeletons Gives the Unstable Full Shape $V_3$

Send $H_3$ and a copy rotated by three quadrants into Swap as two complete inputs. One pre-cut on each input gives two cycles that stay in place and two empty outlets in total; `MergeHalves` merges cells outright when it cross-assembles (Paper I, Mechanism 1). The cross-seam contacts after merging join the two outer frames over the `z4` and `z2` rows, and the two inner cells at `z3` each attach to the opposing crystal spine, so `z2..z4` fuse into a single non-pin group while `z1` stays entirely empty.

```shapegrid
width: 440pt
meta: n = 6, H = 5
caption: Pre-cut and cross-assembly of two same-orientation skeletons: layers 2 to 4 of the right outlet V3 fuse into one group, and the left outlet is empty
cols: q0 q1 q2 q3 q4 q5
z4: C@1 N@1 N@1 . . .
z3: C@1 . N@1 . . .
z2: C@1 N@1 N@1 . . .
z1: . . . . . .
z0: N@1 . . . . .
---
cols: q0 q1 q2 q3 q4 q5
z4: . . . C@2 N@2 N@2
z3: . . . C@2 . N@2
z2: . . . C@2 N@2 N@2
z1: . . . . . .
z0: . . . N@2 . .
SPLIT Cut (left half) + F | Cut (right half) + F | Cut (left half) + F | Cut (right half) + F
wrap: off
cols: q3 q4 q5
z4: . . .
z3: . . .
z2: . . .
z1: . . .
z0: . . .
---
wrap: off
cols: q0 q1 q2
z4: C@1 N@1 N@1
z3: C@1 . N@1
z2: C@1 N@1 N@1
z1: . . .
z0: N@1 . .
---
wrap: off
cols: q3 q4 q5
z4: C@2 N@2 N@2
z3: C@2 . N@2
z2: C@2 N@2 N@2
z1: . . .
z0: N@2 . .
---
wrap: off
cols: q0 q1 q2
z4: . . .
z3: . . .
z2: . . .
z1: . . .
z0: . . .
XMERGE Merge | Merge
cols: q0 q1 q2 q3 q4 q5
z0: . . . . . .
---
cols: q0 q1 q2 q3 q4 q5
z4: C@1 N@1 N@1 C@2 N@2 N@2
z3: C@1 . N@1 C@2 . N@2
z2: C@1 N@1 N@1 C@2 N@2 N@2
z1: . . . . . .
z0: N@1 . . N@2 . .
```

This group has neither ground nor pin support, so one pass of pure gravity settlement on $V_3$ drops the whole block, every crystal inside shatters through `DestroyOnFallDown`, and the ordinary corners that land back pick up support from below. $V_3$ and its material variants are exactly the full outputs of merging same-orientation skeletons (Reference Volume 04, Section 04-21), so **manufacturable shapes that are themselves unstable** appear for the first time in `6q5l`, and the four-quadrant habit of demanding a stable lower input first does not transfer directly.

## Skeleton Classification of Non-$\mathcal{K}$ Halves and the $192$ Count

**Theorem 3.1 (Unique skeleton of a non-$\mathcal{K}$ half).** Let $X$ be a true half of `6q5l` with $X \notin \mathcal{K}$. Then, up to reflection, every cell of $X$ lies in one of the positions listed in the table below; conversely, every table entry satisfying rule A has a true half-cut certificate.

| Layer | Crystal-spine column | Middle column | Opposite column |
|---|---|---|---|
| `z4` | `C` | `N` or `C` | `N` or `C` |
| `z3` | `C` | empty | `N` or `C` |
| `z2` | `C` | `N` or `C` | `N` or `C` |
| `z1` | empty | empty | empty |
| `z0` | `N` | constrained by rule A | constrained by rule A |

When the opposite column takes `C` at `z3`, both `z2` and `z4` there are `N`; the color and subtype of crystals and ordinary corners are arbitrary. The crystal spine sits in the left or in the right column, and the two orientations are mirror images.

**Proof.** Take the set $U$ of groups in a stable half that cannot reach ground or any pin along support edges. This set is closed under outgoing edges and every group in it has an outgoing edge, so it contains a pin-free directed cycle; ground-touching groups are not in it.

Fix the layers first. If a group in $U$ holds a `z1` crystal, rule A3 demands a nonempty cell directly below it, and a cell directly below a crystal cell is ground, so the group owns a support edge to ground, a contradiction; and if a group occupies only ordinary cells at `z1` without a crystal in the group, stability likewise requires a nonempty cell directly below its lowest cell, which again supplies support. Hence all groups in $U$ lie in `z2..z4`.

Fix the skeleton next. For two distinct non-pin groups within three columns of width to span one pair of adjacent layers at the same time, each needs a vertical crystal edge, and the contact column of the two groups cannot be adjacent to either vertical edge. Three columns leave only three usable layer indices, so take the group $G$ with the lowest base along the cycle: it spans the three layers `z2..z4`, and the other group $B$ occupies only `z3`. On $z_3$ the two groups take one end each, so the two crystal edges of $G$ share one column and form the crystal spine; the support contacts above and below both lie at the other end, so $G$ fills continuously from one end to the other over the `z2` and `z4` rows. When $B$ takes a crystal it does not fuse with $G$ above and below, so those two cells are ordinary corners; if the middle column carried a pin at `z3`, an extra cycle containing a pin would appear between the two rows of $G$, so that cell is empty; if `z1` were nonempty, the full `z2` row would reach ground through it, so the whole `z1` row is empty; and rule A3 forces the `z0` cell of the crystal-spine column to be `N`.

Conversely, when the table and rule A hold, $G$ and $B$ block each other and the upper part is completely cut off from ground; peel along the crystal-spine side, complete the high ordinary pillar at the other end, then peel the middle column away step by step, where the remaining cells still touch the helper, and finally cut out the half along the outer edge (column-by-column scaffolding in Reference Volume 03, Section 03-04). Q.E.D.

The count reads directly off the table. With the crystal spine fixed on one side, the middle column has $8$ forms: when `z2` and `z4` are both ordinary corners, `z0` ranges over all four materials; when `z2` is a crystal, `z0` can only be an ordinary corner and `z4` cannot take a crystal; when `z4` is a crystal while `z2` is an ordinary corner, `z0` may be empty, a pin, or an ordinary corner. The opposite side has $12$ forms: with `z3` an ordinary corner, the `z2`, `z4` pairs `NN`, `NC`, `CN`, `CC` allow $4$, $3$, $1$, $1$ ground cells respectively, $9$ in total; with `z3` a crystal there are $3$ further forms. Multiply the two blocks and count both mirror directions:

$$2 \times 8 \times 12 = 192$$

```shapegrid
width: 300pt
meta: n = 6 (only q0–q2 shown), H = 5
caption: Two oriented instances of the skeleton: the three-crystal spine and the middle-column empty cell at z3 are fixed, and the opposite side takes an ordinary corner or a crystal at z3
wrap: off
title: Opposite z3 is an ordinary corner
cols: q0 q1 q2
z4: C N N
z3: C . N
z2: C N N
z1: . . .
z0: N P .
note: the ground cells of the middle column and the opposite side take values according to rule A
---
wrap: off
title: Opposite z3 is a crystal
cols: q0 q1 q2
z4: C N N
z3: C . C
z2: C N N
z1: . . .
z0: N P .
note: when the opposite z3 is a crystal, z2 and z4 must be ordinary corners
```

The solver need not store a table for such halves. Once the rotation is aligned, [solver6.py :: `_spine`](../../../synthesis/solver6.py#L24-L34) performs three slices only, first requiring the middle-column `z3` to be empty and the `z2`, `z4` rows to contain neither empty cells nor pins, and then trying only the left and right edge columns as the three-crystal spine:

```python
# File: shapez2_tmam/synthesis/solver6.py :: Solver6._spine (L24–L34)
    @staticmethod
    def _spine(rows, start: int) -> int | None:
        """Return the edge-column offset of the crystal spine, or None."""
        low, middle, high = (rows[z][start:start + 3] for z in (2, 3, 4))
        if middle[1] != EMPTY:
            return None
        if any(c in (EMPTY, PIN) for c in (*low, *high)):
            return None
        for side in (0, 2):          # left or right column as the spine
            inner = 2 - side
            spine = all(row[side][0] == "c" for row in (low, middle, high))
            if not spine or middle[inner] in (EMPTY, PIN):
                continue
            # opposite z3 bonded to same-column crystals above and below:
            # the interlock of the two groups disappears
            if middle[inner][0] != "c" or (
                low[inner][0] != "c" and high[inner][0] != "c"
            ):
                return side
        return None
```

[solver6.py :: `_unstable`](../../../synthesis/solver6.py#L36-L46) wraps it: the target must have five layers with the whole `z1` row empty, and after enumerating the three starting column alignments, two half faces whose crystal spines point the same way are judged a same-orientation skeleton merge and the recipe is returned directly.

## The Bidirectional Peeling Failure Domain: Closing the $69,744$ Normalized Keys

### Counting the Candidate Domain

Taking the edge column that catches the lower suspended group as the left fixes the mirror direction; the stable candidates of the bidirectional peeling failure domain are exactly $69,744$ normalized keys, or $139,488$ counting both orientations. The count uses only column rules and the stationarity criterion and constructs no recipe: enumerate the $4^5$ material columns and keep the $476$ columns, the empty column included, that satisfy rule A; take each of them in turn as the middle column $M$ and write out, from low to high, the middle-column non-pin groups $I_1, I_2$ whose lowest cell is suspended and does not touch ground; an edge column contacts $I_j$ exactly when a layer occupied by that group holds a non-pin cell; enumerate only combinations in which the left column contacts $I_1$ alone and the right column contacts $I_2$ alone; finally keep only the combinations in which all cells of the three columns belong to the stationary set.

### Local Constructions

The $192$ skeletons return directly through one-directional peeling, and the remaining keys may not be tabulated. [half5.py :: `FiveLayerHalf.build`](../../../synthesis/half5.py#L72-L78) first screens once with rule A and the stationarity criterion, then tries the local constructions in order:

```python
# File: shapez2_tmam/synthesis/half5.py :: FiveLayerHalf.build (L72–L78)
    def build(self, target: Shape) -> Recipe | None:
        columns = self._columns(target)
        cells = self.rules.cells(target)
        # screen: all three columns obey rule A and the half is stationary
        admissible = all(CornerBuilder.admissible(c) for c in columns)
        if not admissible:
            return None
        if self.rules.stationary(cells) != cells.keys():
            return None
        # local constructions: crystal release, safe append, internal pin
        return (
            self._release(target, columns)
            or self._append(target)
            or self._one_pin(target, columns)
        )
```

- **`_release` (crystal release by switching the cut direction).** When neither inside of the three columns peels, first lend support to the other half and assemble the two halves from the other cut direction; the final cut runs along the target outer edge, the fusion edges between the temporary crystals on the outer pillar and the retained crystals fire, the whole auxiliary crystal chain is destroyed, and the target stays in place.
- **`_append` (safe appends).** Truncate each column to a prefix that keeps all crystals, take a prefix that already peels in one direction, and then restore the truncated column tops layer by layer from low to high. In the initial screening the "ordinary high additions" class alone matches $26,694$ keys.
- **`_one_pin` (internal pin).** When the middle column suspends a single crystal at `z4` with empty cells in between and the bottom layers of both edge columns are pins, shorten all three columns by one layer, lift them with one Pin while refilling the bottom pins, and then cut out the half along the outer edge of the three-column target.

```shapegrid
width: 250pt
meta: n = 6 (only q0–q2 shown), H = 5
caption: Preimage and output of a local construction (Pin 1 in, 1 out): Pin truncates the cell at z4, every remaining cell rises one layer, and the bottom layers that were nonempty receive a new pin
wrap: off
cols: q0 q1 q2
z3: N   C@1 N
z2: N   N@1 N
z1: N   N@1 N
z0: N@1 .   N@1
VVV Pin + F
wrap: off
cols: q0 q1 q2
z4: N   C@1 N
z3: N   N@1 N
z2: N   N@1 N
z1: N@1 .   N@1
z0: P@new . P@new
```

### Complete Decision

**Theorem 4.1 (Complete decision of the `6q5l` bidirectional failure domain).** Of the $69,744$ reflection-normalized keys, $40,711$ receive cell-by-cell manufacturing certificates from the three-step constructions of `FiveLayerHalf`, $29,033$ are not manufacturable, and the unresolved count is zero.

**Proof.** The manufacturable side only needs cell-by-cell evidence: the four direct construction classes of the initial screening match $26,694$, $6,039$, $1,776$, and $84$ keys, crystal-preserving prefix appends and cross-direction final cuts then supply $315$ and $3,051$ certificates, and the projection closure adds $2,752$ more. Every certificate is a real machine sequence, checked cell by cell against the target.

The initial screening excludes $4,576$ keys. In the corresponding forbidden patterns, the solid prefix below the retained crystal on the right locks the low cells of the right column in place. Comparing the available source layers of the middle ordinary cell one at a time, a fixed non-pin cell would keep a raised ordinary cell adhered in place or block it from reaching the target layer, so this ordinary cell must be retained in place. When Pin lifts an old ground ordinary cell it must add a ground pin, which contradicts the empty ground cell of the middle column. Before Cut the low middle group can only be caught by the same-layer cell on the left, and a potential middle ground crystal is isolated by the retained cells on both sides and the ordinary cell above, leaving no fusion deletion. An internal Swap removes the support of one suspended group; Stack can only trace the same structure back to the lower input. Together with the height and continuity constraints of base feed and crystallization, induction along the manufacturing tree excludes them. The exact additional conditions of the three forbidden patterns are in [local constructions and exclusions](../../proofs/03-general-construction.md#s03-14-local).

The remaining keys are decided on the reverse graph of reflection-normalized three-column projections. A projection reaches a terminal when it passes the middle-column support check in either direction, or when it holds only ground crystals or no crystal at all. Cut reverse edges keep crystals in place and preserve the within-column order of ordinary cells and pins, erase auxiliary crystals that can reach the window edge first, and then filter by the actual settlement; an internal Swap inside the window removes the support of the suspended group. Stack reverse edges of a stable lower input enumerate column prefixes that keep all crystals, and a new ordinary block may use a blocker inside the window, or borrow a blocker outside it when it touches the window edge. Pin reverse edges check the order-preserving source, the support of fixed groups, and the landings of mobile blocks; auxiliary crystals are traced from the top edge and from both sides of the window, and auxiliary crystals that cannot be deleted by top contact may still vanish by shattering as they fall. Once edge columns are allowed to take auxiliary support from outside the window, every true projection step has a matching reverse edge or has already reached a terminal. Hence a projection that cannot reach a terminal is not manufacturable. The [projection closure](../../proofs/03-general-construction.md#s03-14-closure) visits $35,477$ normalized projections and excludes $24,457$ keys; all $2,752$ keys inside the closure take separate concrete certificates, of which $2,651$ take a final-cut prefix and then append, $87$ append with outer pillars, and $14$ use a one-Pin preparation. Hence $40,711 = 34,593 + 6,118$ and $29,033 = 4,576 + 24,457$, with nothing unresolved. Q.E.D.

The $30,575$ keys after the initial screening form $22$ clusters by $(a,b,M)$; the table below aggregates them by base-layer pair $(a,b)$, and all three classes have zero unresolved keys:

| Base-layer pair $(a, b)$ | After screening | Newly manufacturable | Newly excluded | Unresolved |
|---|---|---|---|---|
| $(1, 3)$ | 13,088 | 2,214 | 10,874 | 0 |
| $(1, 4)$ | 10,308 | 3,348 | 6,960 | 0 |
| $(2, 4)$ | 7,179 | 556 | 6,623 | 0 |
| Total | 30,575 | 6,118 | 24,457 | 0 |


## Full-Shape Reverse Search and the Tight Two-Tail-Pin Bound

### Reverse Search for Stable Targets

With `FiveLayerHalf` in place, `Solver6(Rules(6, 5))` from Paper III can run the full-shape reverse search. The order is: if a five-layer target is itself unstable, first require the whole `z1` row to be empty and let `_unstable` recognize a same-orientation skeleton merge and return the recipe directly; stable crystal-free targets are built layer by layer; the remaining crystal-bearing targets are reversed for tail-pin counts $0, 1, 2$ over column prefixes that keep all crystals, and only the first two levels are tried when `z4` holds no retained crystal. The tail budget enters as `pin_bound = min(2 if 4 in crystal_layers else 1, ...)`: it takes $2$ only when a retained crystal touches `z4`, and $1$ in every other case.

### Witness Targets for Two Tail Pins

**Theorem 4.2 (The minimum tail-pin count for `6q5l` full shapes is tightly 2).** For every stable manufacturable `6q5l` target: when the highest layer `z4` holds no retained crystal, a recipe with at most $1$ tail pin exists; when it holds a retained crystal at `z4`, at most $2$ tail pins suffice, and some target necessarily uses two.

**Proof.** Prove the upper bound first. Crystal-free targets are built layer by layer; when the tail needs at least four pins the retained crystals all come from the ground, and the [zero-tail-pin rewrite](../../proofs/01-foundations.md#s01-08) applies. A three-pin route draws its retained crystals at most from layer 1 of the starting point; the case where all of them come from the ground is eliminated in the same way. For the remaining routes, [the low-source normal form](../../proofs/07-reductions.md#s07-08) records the moment each non-crystal block first enters the low part and its landing. Independent crystals awaiting deletion at layer 1 appear at most at $q_2,q_4$, so one of the three time slots has no low deletion. Raise the old low part by one layer, refill pins according to the old ground occupancy, preset the cells that already began to touch ground or refill their pins during the replay; the remaining crystal towers are lengthened according to the new deletion order. The two low cells on each side still have a blocker in their own column, and ordinary cells lacking a same-column blocker still have their original same-layer support, so the two new halves can be peeled and manufactured separately. After replaying the retained low material and the ordinary cells and pins of layer 4, the tail needs at most two pins ([global lifts and first landings](../../proofs/07-reductions.md#s07-14)).

If the target `z4` holds no retained crystal while the route above still uses two pins, the retained crystals again come only from layers 0 and 1 of the starting point. When one of the two pins has a time slot free of low deletion, a global lift removes that pin; if both pins delete low crystals, split the low part after the first Pin along $(q_5,q_0,q_1)$ and $(q_2,q_3,q_4)$ into two separately peelable halves, rebuild the Swap starting point directly, and then replay the remaining upper feed and the last pin. Both cases give at most one pin.

The lower bound is given by the target $T$ below: it is obtained by two Pins, and both the zero-pin and the one-pin manufacturing trees are excluded. Take $n = 6$ and $m = 3$, write $I = (q_1, q_2)$, $a = q_3$, $J = (q_4, q_5)$, and $u = q_4$; the starting point $D$ is assembled in Swap from two three-column halves along the two cut directions $(q_0, I)$ and $(a, J)$.

```shapegrid
width: 250pt
meta: H = 5
caption: The two-tail-pin target T (n = 6, m = 3): the two halves of the starting point D are each stable, and no Stack occurs between the two Pins
cols: q0 q1 q2 q3 q4 q5
z4: .   .   .   C@1 N@1 .
z3: .   .   .   C@1 P@1 .
z2: C@1 .   .   C@1 N@1 N@1
z1: N@1 C@1 C@1 .   .   .
z0: .   N@1 N@1 N@1 .   .
VVV Pin + F: delete the crystal pillar of column a and z4 of column u
cols: q0 q1 q2 q3 q4 q5
z4: .   .   .   .   P@1 .
z3: C@1 .   .   .   N@1 N@1
z2: N@1 C@1 C@1 .   .   .
z1: .   N@1 N@1 N@1 .   .
z0: .   P@new P@new P@new . .
VVV Pin + F: truncate the old pin and refill ground pins for I and a
cols: q0 q1 q2 q3 q4 q5
z4: C@1 .   .   .   N@1 N@1
z3: N@1 C@1 C@1 .   .   .
z2: .   N@1 N@1 N@1 .   .
z1: .   P@1 P@1 P@1 .   .
z0: .   P@new P@new P@new . .
```

The first pin deletes the crystal pillar of column $a$ (`q3`) hanging over the `z1` empty cell and the `z4` ordinary cell of column $u$ (`q4`); after the `z2` ordinary cell of $J$ rises to `z3` it adheres across the ring edge `q5`–`q0` to the retained crystal, the `z2` ordinary cell of $q_0$ is still held by the crystal group of $I$, and the pin originally at layer 3 of column $u$ rises to `z4`. The second pin truncates this pin, every other cell rises one layer, and a bottom pin layer is added for $I$ and $a$, giving $T$.

A zero-pin plan requires the `z3` ordinary cell of $q_0$ and the `z4` ordinary cells of the right half to sit in the Swap starting point from the outset. That cell at $q_0$ has nothing below it in its own column and can only be caught by the crystal at $q_1$; the `z4` ordinary cells of the right half can only stand in their halves by borrowing the same-layer crystal at $q_0$. The two supports span $m + 1$ columns together, while a half has only $m$ columns, so they do not fit.

A one-pin plan takes $W$ as the input of the single Pin. The `z3` ordinary cell of $q_0$ must come from `z2` of $W$: a lower source cannot reach the landing, a higher one is blocked by a retained crystal, so it stays fixed after the Pin; the `z4` ordinary cells of the right half cannot be added by tail Stack and can only come from `z3` of $W$, so they are fixed after the Pin as well. Then, by within-column order preservation and the origin of ground pins, neither fixed cell may have an ordinary cell or a pin below it; the middle column `z3` can hold neither a crystal (it would fuse with a retained crystal) nor an ordinary cell (it would adhere to the fixed group), leaving only empty cells and pins that must belong to the continuous ground-pin prefix, and the latter would add an extra old pin conflicting with the two bottom pin layers of $T$. If $q_0$ and all of $J$ lie in one half, that half is full and lacks the $q_1$ that supports $q_0$; if some column of $J$ lies in the other half, layer 3 of that half can only borrow the auxiliary crystal of column $a$ for lateral support, yet that crystal has an empty cell directly below it and layer 4 has no usable blocker outside its group. Every cut direction therefore violates the stability of a true half cut. The reference volume gives the [complete lower bound and manufacturing certificate](../../proofs/07-reductions.md#s07-14-five), the six-quadrant certificate has $181$ steps, and the one-pin reverse search enumerates $4$ crystal-preserving prefixes and $1,536$ physical preimages. Q.E.D.

At this point the four major modes on the main line (`4q4l`, `4q5l`/`4qHl`, `6q4l`, `6q5l`) are all closed. Paper V turns to the panoramic map and general framework for arbitrary quadrants and arbitrary layers, and Papers VI and VII descend into wider widths and operation lower bounds.

## References and Proof Volume Index

| Module and symbol | Content in this paper | GitHub source location |
|---|---|---|
| `Rules.stationary` | maximal stationary set on the support graph | [`physics.py` L105–L131](../../../synthesis/physics.py#L105-L131) |
| `Rules.collapse` | single settlement $F$ and the column-top scan | [`physics.py` L133–L154](../../../synthesis/physics.py#L133-L154) |
| `Rules.cut/stack/pin/swap` | half cut, Stack, Pin, and merge without recomputation | [`physics.py` L163–L204](../../../synthesis/physics.py#L163-L204) |
| `CornerBuilder.admissible` | single-pass decision of rule A | [`corners.py` L25–L57](../../../synthesis/corners.py#L25-L57) |
| `in_support_class` | support decision for the grounded and pin classes | [`support.py` L8–L30](../../../synthesis/support.py#L8-L30) |
| `Solver6._spine/_unstable` | full-shape recognition of same-orientation pin-free-cycle skeletons | [`solver6.py` L24–L46](../../../synthesis/solver6.py#L24-L46) |
| `FiveLayerHalf.build` | dispatch of the local constructions | [`half5.py` L72–L78](../../../synthesis/half5.py#L72-L78) |

| Scope in this paper | Topics | Full reference proof volume |
|---|---|---|
| Chapter 1 | the three support classes, rule A, and the five-layer window | [Volume 01 `s01-01-h1`](../../proofs/01-foundations.md#s01-01-h1), [Volume 01 `s01-07`](../../proofs/01-foundations.md#s01-07) |
| Chapter 2 | construction of $H_3$ and the $V_3$ output of a same-orientation merge | [Volume 03 `s03-02`](../../proofs/03-general-construction.md#s03-02), [`s03-02-h5`](../../proofs/03-general-construction.md#s03-02-h5), [Volume 04 `s04-21`](../../proofs/04-stacking.md#s04-21) |
| Chapter 3 | skeleton classification and the $192$ count, column-by-column scaffolding | [Volume 03 `s03-13`](../../proofs/03-general-construction.md#s03-13), [Volume 03 `s03-04`](../../proofs/03-general-construction.md#s03-04) |
| Chapter 4 | peeling criteria and closure of the $69,744$ normalized keys | [Volume 03 `s03-11`](../../proofs/03-general-construction.md#s03-11), [`s03-14`](../../proofs/03-general-construction.md#s03-14), [`s03-14-local`](../../proofs/03-general-construction.md#s03-14-local), [`s03-14-closure`](../../proofs/03-general-construction.md#s03-14-closure) |
| Chapter 5 | full-shape reverse search, stack reduction, and the tight two-tail-pin bound | [Volume 07 `s07-14-five`](../../proofs/07-reductions.md#s07-14-five), [Volume 04 `s04-21`](../../proofs/04-stacking.md#s04-21), [`s04-02`](../../proofs/04-stacking.md#s04-02), [`s04-04`](../../proofs/04-stacking.md#s04-04) |
