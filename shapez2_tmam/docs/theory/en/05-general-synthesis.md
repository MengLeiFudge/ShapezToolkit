# TMAM Theory V: A Synthesis Framework for Arbitrary Quadrants and Arbitrary Layers

**Abstract.** With the four-quadrant and six-quadrant decisions complete, the question turns to scale: when the width is extended to $8, 10, 12$ quadrants, when odd quadrant counts are used, or when the height cap is raised without bound, at which step do the constructions and necessary conditions established so far give way? This paper takes $(n, H)$ as the only parameter and walks through the same physics once more, obtaining four boundaries: for $n \le 4$ or $H \le 4$ every output lies in the steady controllable class $\mathcal{K}$; for $H \le 5$ every true half cut at arbitrary width is always stable; the same holds while the retained half-width stays within four columns; and only when the height reaches six layers and the retained half-width reaches five columns does a retained side appear that collapses as soon as the cut is made, whose smallest witness is ten quadrants and six layers. The paper then gives the in-place unequal-split manufacturing rules for odd quadrants, along with the $O(n H)$ tail-length bound valid for arbitrary $(n, H)$ and the zero-tail-pin elimination for fully grounded original crystals. Finally, it combines true halves and exact upper-feed summaries into one finite joint closure, and explains why `HalfCatalog` keeps the pre-cut original input rather than the post-cut result as its recipe credential.

**Keywords:** arbitrary quadrants; arbitrary height; phase map; true half cut; odd quadrants; potential function; zero tail pin; joint closure

## Phase Map: Two First-Failure Boundaries in Height and Width

### Standing Conventions: Four-State Grid, Settlement Operator, Support Classes, and the Column Condition

Paper I has already pressed shapes down to a four-state skeleton and pinned down the single common settlement operator of the whole game. Every conclusion of this paper is stated in that language, so the recurring objects are fixed first.

**Convention 1.1 (Four-state grid, operator $F$, support classes, and closure).** A shape is a two-dimensional grid of layers $z_0, \dots, z_{H-1}$ by columns $q_0, \dots, q_{n-1}$ closed into a ring at both ends, and each cell takes one of empty `.`, ordinary corner `N`, crystal `C`, and pin `P`. $F$ is the **single settlement operator** of the decompiled source `ShapeLogic.Collapse`: it groups cells by their current position and deletes the crystal fusion groups recorded in advance, lets every group not directly blocked by the ground or by a stationary group fall one cell (crystals inside a falling group shatter), then truncates the residue at layer numbers not less than $H$ and collapses the output (implementation in [physics.py :: Rules.collapse](../../../synthesis/physics.py#L133-L154)). A shape $X$ is **stable** if $F(X) = X$.

Taking the maximal adhesion groups as vertices, and drawing a directed edge $u \to v$ when some cell of group $u$ has a cell of another group $v$ directly beneath it, gives the **support graph** of $X$. Stable shapes fall into three classes by the origin of their support cycles: the **fully grounded class** $\mathcal{G}$ (every group reaches the ground along support edges); the **pin-bearing steady-cycle class** $\mathcal{K} \setminus \mathcal{G}$ (the ground groups together with the pins as seeds cover every group, while the ground groups alone do not); and the **suspended pin-free cycle class** (some group reaches neither the ground nor a pin along support edges). The first two together are the **steady controllable class** $\mathcal{K}$ (decision in [support.py :: in_support_class](../../../synthesis/support.py#L8-L30)). A set $S$ is **closed** under the operation set if every shape in $S$ stays inside $S$ after Rotate, Cut, Swap, Stack, Pin, Crystallize, or Paint; the least closed set containing a given seed is its **closure**. A nonempty closure generated from legal basic feed is the truly manufacturable set $\mathcal{R}(n,H)$.

**Definition 1.2 (True half cut, retained half-width, and the column condition).** One outlet of a cut is a **true half cut**, and the number of columns that outlet retains is the **retained half-width** $w$: for an even quadrant count $w = n/2$, while for an odd quadrant count the short outlet is $a = \lfloor n/2 \rfloor$ and the long outlet is $b = \lceil n/2 \rceil$. A shape satisfies the **column condition** if every column passes the A1–A4 single-column scan of Paper I (an $\mathcal{O}(H)$ criterion, implementation in [corners.py :: CornerBuilder.admissible](../../../synthesis/corners.py#L36-L57)); the class of all compliant shapes is $\mathcal{A}$, and $\mathcal{R}(n, H) \subseteq \mathcal{A}$.

### Raising Layer by Layer and Widening Column by Column: Two Single-Variable Tests

The question can be put concretely: the four-quadrant and six-quadrant conclusions rest on “a half has only two or three columns” and “the height does not exceed four or five layers” respectively, so when the width extends to $8, 10, 12$ quadrants, when odd quadrants are used, or when $H$ rises arbitrarily, which of the two gives way first?

The analysis splits scale into two single-variable experiments. First, the retained-side width is fixed while only the height is raised, to see whether a true half cut still lands safely; then the height is fixed while the retained side is widened one column at a time, to see from which column the supports borrowed across the seam stop fitting. The two tests cut the $(n, H)$ plane into four blocks.

```flow
caption: The derivation path that splits (n, H) into two single-variable tests
start: Question: after four and six quadrants, does height or width give way first?
down: first test: fix the retained-side width and only raise the height
check: within five layers, can a true half cut collapse on the spot?
branch:
  step: H <= 5 always stable | cross-column separation lets each retained segment stand on its own
  step: counterexamples only from H >= 6 | a five-column retained side must carry the supports borrowed across the seam at once
endbranch
down: second test: fix six layers and widen the retained side column by column
check: is it still always stable within four columns?
branch:
  step: w <= 4 always stable | the interval overlap graph of a four-column segment has no cycle
  step: counterexample at w = 5 | ten quadrants and six layers is the smallest witness
endbranch
ok: combine the two boundaries to obtain the (n, H) phase map
```

**Theorem 1.1 (Four boundaries in the $(n, H)$ plane).** For even $n \ge 2$ and $H \ge 2$:

1. **Four-layer and four-quadrant closure.** If $n \le 4$ or $H \le 4$, then $\mathcal{R}(n, H) \subseteq \mathcal{K}$.
2. **Five-layer half cuts at arbitrary width are always stable.** For $H \le 5$, every nonempty true half-cut output is stable at any quadrant count.
3. **Retained sides within four columns are always stable.** For retained half-width $w \le 4$ (that is, $n \le 8$), true half-cut outputs are stable at any $H$.
4. **First instability at five columns and six layers.** For $H \ge 6$ and $w \ge 5$ (that is, $n \ge 10$) there are legal inputs whose true half-cut output is unstable; the smallest size is exactly ten quadrants and six layers.

**Proof.** Item 1: four quadrants follow from $\mathcal{R}(4, H) \subseteq \mathcal{K}$ in Paper I; at two quadrants, distinct non-pin groups with intersecting height intervals adhere horizontally on the shared layer, so direct support between groups strictly lowers the layer, and pin-bearing support paths are preserved by the manufacturing steps. The four-layer bound holds at arbitrary width. Consider first the retained side after the cut has deleted fusion groups but before settlement: if a crystal survives in layer 1, the site directly beneath it was previously nonempty; if that site held a crystal it lives and dies with the retained crystal, and if it did not, fusion deletion leaves it untouched, so the group containing the layer-1 crystal touches ground; if a non-pin group occupies layer 1 with no crystal of its own on that layer, it occupies only that layer and any support reaches ground directly. A pin-free support cycle that is not grounded can therefore use only layers 2 and 3. Cut those two layers into maximal consecutive non-pin intervals and draw one cross-layer edge only where two intervals share a column; the resulting undirected graph is a forest (an interval with the smallest endpoint on a cycle would force two cross-layer intervals to share that endpoint), and contracting the vertical crystal edges leaves no cycle either, so no interlocking cycle exists. After a Pin lift, all of layer 1 stands on the new ground pins, the sites originally directly beneath the layer-2 crystals are left behind by the same fusion or non-crystal retention rule, pin-free cycles are again pushed back into layers 2 and 3 without cross-layer crystal edges, and support between groups strictly lowers the layer. Stack, Swap, Crystallize, and Rotate all preserve the class, so induction over the manufacturing tree gives the claim for full shapes.

Item 2: let a maximal group $M$ of a five-layer output have no external downward stop. If $M$ contains a crystal in layer 1 it touches ground; if it occupies layer 1 without a crystal of its own it occupies only that layer and needs a direct downward stop, so $M$ lies entirely in layers 2 to 4. A ring of old fixed groups that support one another inside $M$ must mark two kinds of column positions on every maximal consecutive layer-3 segment: “layer 3 of this column holds a crystal” and “layer 4 of this column belongs to $M$”. If a newly landed cell lies between adjacent marks, the gap holds a column that belongs to $M$ neither in layer 2 nor in layer 4, and after deleting this bridge the old ring cannot close, a contradiction.

Item 3: a segment as wide as four columns satisfies the [one-pass resettlement stability theorem](../../proofs/06-forced-words.md#s06-19-h1). Its geometric restriction comes from the cells an interlocking inner group occupies on a consecutive inner interval: a newly landed cell that could glue the inner and outer old groups must enter the middle of that interval, yet its fall is blocked by the outer group, or the cell has already adhered to the outer group back at its source layer. After fusion deletion a true half-cut input occupies only this linear column interval, and the final truncation does not damage the supports that stay within the height cap either, so its settlement output is stable. Cutting again in the same direction finds no outer crystal and keeps the original cell positions.

Item 4 is necessary by the first three: neither $H \le 5$ nor $w \le 4$ can lose stability, so first instability requires $H \ge 6$ and $w \ge 5$ together, and $w = 5$ demands $n \ge 10$. Sufficiency is given by the witness below.

### The Smallest Instability Witness at Ten Quadrants and Six Layers

The bounds above only show that “five columns and six layers comes first as a possibility”. Whether the case can really be built depends on whether the cut across the seam truly takes the support of the retained side away. Ten quadrants and six layers does exactly that, with a single independent pillar.

```shapegrid
meta: n = 10 (only q0–q5 shown), H = 6
caption: The unstable half cut at ten quadrants and six layers: after the cross-seam crystal is deleted, the z5 ordinary cell of q3 drops to z3 and joins the two previously interlocking groups
wrap: off
cols: q0 q1 q2 q3 q4 q5
z5: .  .  .  N  C  C
z4: C  N  N  .  N  N
z3: C  .  N  .  C  N
z2: C  N  N  N  C  N
z1: .  .  .  .  .  N
z0: N  .  .  .  N  N
SPLIT Cut (left half) | Cut (right half)
wrap: off
cols: q0 q1 q2 q3 q4 q5
z5: .  .  .  .  .  .
z4: .  .  .  .  .  N
z3: .  .  .  .  .  N
z2: .  .  .  .  .  N
z1: .  .  .  .  .  N
z0: .  .  .  .  .  N
---
wrap: off
cols: q0 q1 q2 q3 q4 q5
z5: .  .  .  N  .  .
z4: C  N  N  .  N  .
z3: C  .  N  .  C  .
z2: C  N  N  N  C  .
z1: .  .  .  .  .  .
z0: N  .  .  .  N  .
VVV F | F
wrap: off
cols: q0 q1 q2 q3 q4 q5
z5: .  .  .  .  .  .
z4: .  .  .  .  .  N
z3: .  .  .  .  .  N
z2: .  .  .  .  .  N
z1: .  .  .  .  .  N
z0: .  .  .  .  .  N
---
wrap: off
cols: q0 q1 q2 q3 q4 q5
z5: .  .  .  .  .  .
z4: C  N  N  .  N  .
z3: C  .  N  N  C  .
z2: C  N  N  N  C  .
z1: .  .  .  .  .  .
z0: N  .  .  .  N  .
note: the lowest cell sits on z2 and z1 is entirely empty, so the output is unstable
```

**Proposition 1.2 (The five-column retained side at ten quadrants and six layers is unstable).** For even $n \ge 10$ and $H \ge 6$ there is a legal manufacturable input for which one true half cut retains an unstable five-column shape.

**Proof.** Let the retained side be $q_0, \dots, q_4$ and the other side of the seam be $q_5$ (all remaining columns are empty; for widths above ten, keep the empty columns on the left and peel them away first). The outer frame $G$ of the retained side consists of the two three-layer crystal spines in $q_0$ and $q_4$, the $z_2$ bottom bar, and the $z_4$ top cap; the inner block is a single ordinary corner at $z_3$ of $q_2$. The inner block rests on the bottom bar and the top cap of the frame stands on the inner block, so the two interlock into a support cycle that contains no ground and the whole block stands firm. The ordinary corner at $z_4$ of $q_4$ stands on the right crystal spine, and the ordinary corner at $z_5$ of $q_3$ stops by pulling laterally on the crystal cap at $q_4$. Every column satisfies the column condition, and the five-column half is produced by fixed peeling scaffolding on the left that releases the columns one by one from the outside; joining an independent compact pillar onto $q_5$ then gives the pre-cut input of the figure.

Cutting away $q_5$ along the original seam leaves the cross-seam fusion group with only the crystal $(5, q_4)$ of the retained side and $(5, q_5)$ of the discarded side; the group is incomplete and is destroyed as a whole. The cell $(5, q_3)$ thus becomes an isolated single cell whose site directly beneath, $(4, q_3)$, is empty; during settlement it falls all the way to layer 3 and is stopped by $(2, q_3)$. Gravity still runs on the original grouping, so the inner and outer groups interlock and stay put in this round; after write-back the newly landed cell adheres both to the inner block at $(3, q_2)$ and to the crystal spine at $(3, q_4)$, the two groups merge into one new group whose lowest cell sits on layer 2, and layer 1 is entirely empty with no stop, so the output is unstable. The top crystal of the other outlet is deleted at the same time, and the remaining five-cell ordinary pillar stays in place. Q.E.D.

The fourth item of Theorem 1.1 now holds, which proves Theorem 1.1. Writing the four boundaries as a single table:

| Spec range | Full shapes and Swap | True half-cut retained side | Solver response |
|---|---|---|---|
| $n \le 4$ at any $H$, or $H \le 4$ at any $n$ | always inside $\mathcal{K}$ | always stable | a tail stack splits losslessly into a sequence of single-layer basic feed |
| $H = 5$, any $n$ | Swap can lose stability when both sides have at least three columns | always stable at any width | build the two halves separately and check stability after the merge |
| any $H$, $w \le 4$ ($n \le 8$) | unstable swaps can occur | always stable | a half within four columns serves directly as an entity credential |
| $H \ge 6$, $w \ge 5$ ($n \ge 10$) | unstable swaps and multiple resettlement rounds can occur | can collapse on the spot | the retained side must be registered by its original input and never assumed stable |

## Small Widths and Odd Quadrants: In-Place Unequal Split and Case-by-Case Decision

The cutter advances along `PartCount / 2`, so an odd quadrant count inevitably splits unequally: at $n = 2k + 1$ one side retains $k$ columns and the other $k + 1$, both outlets still use the original $n$ column coordinates, and Swap merges the two complementary outlets in place. The natural question is: can two unequal half cuts still assemble any column into the target?

Yes, and equal halving is not needed. Take any column $q$ of the target as an endpoint and take one long window of width $k + 1$ in each of the two opposite directions; the two opposite long windows intersect in exactly the single column $q$. Build a compact pillar or a compact segment inside either long window first and cut it out along the window boundary; the content of the same-named column on the other side comes from the complementary outlet. A consecutive segment is joined along the seam between the existing segment and the added pillar, and ordinary helper pillars take no part in crystal fusion, so this joining route is isomorphic to the even case.

```shapegrid
meta: H ≥ 2
caption: Two three-column long windows onto the same five-quadrant target: the long outlet retains q2–q4 and the opposite long window retains q0–q2, so the two intersect only at q2 and every column is reachable from either side; columns outside the windows are drawn empty
cols: q0 q1 q2 q3 q4
z1: .  .  .  .  N
z0: .  .  N  .  N
---
cols: q0 q1 q2 q3 q4
z1: .  N  .  .  .
z0: N  N  N  .  .
note: the cells of the shared column are identical in both windows
```

**Proposition 2.1 (Decisions for two, three, and five quadrants, and the first long-outlet instability at nine quadrants).**

1. $n = 2$, any $H$: a crystal-bearing target $T$ is manufacturable exactly when $T$ is stable, every column satisfies the grounded pin prefix condition (every pin with a crystal above it belongs to the pin prefix that runs upward from `z0` without a break), and below the layer of the highest crystal of $T$ every nonempty column is continuously occupied from `z0`; a crystal-free target only needs to be stable. At $H = 1$ every legal single-layer target is produced by one cut and needs no Pin.
2. $n = 3$, any $H$: every manufacturable output lies in $\mathcal{K}$.
3. $n = 5$, any $H$: Swap outputs are always stable; at $H = 5$ full shapes are always stable as well.
4. $n = 9$, $H \ge 6$: the long outlet reaches five columns for the first time, and an unstable long half cut of the same origin as the ten-quadrant six-layer case appears.

**Proof.** Item 1: the height range of any non-pin group in two columns is a consecutive interval, and once the height intervals of two distinct non-pin groups overlap they overlap or lie horizontally adjacent on the shared layer and belong to one group, so support edges between them point strictly from the higher interval to the lower one and no pin-free cycle can form; conversely, erase all crystals, and a stable target is built by appending blocks in increasing height order. The crystal-bearing case additionally needs the pin prefix and the continuity of every column below the highest crystal: a half cut keeps only one column and Swap only joins two such columns, while Stack and Pin each preserve both properties (if layer $r$ holds a retained crystal, the fusion path from a lower crystal to the old top layer must pass through layer $r$; that layer has only two columns and any crystal site there is attached to a retained crystal, so the path cannot belong to the component to be deleted). Sufficiency comes from two independent pillars: take the two consecutive column prefixes below the highest crystal layer, build a compact crystal core in each, refill the bottom pins first and then add the ordinary cells and pins above the crystals, and join them with Swap. Above the highest crystal, blocks are appended layer by layer, and target stability guarantees a direct downward stop for every horizontal ordinary group and every isolated pin. The construction has length $O(H)$ and holds at most three active items at once. At $H=1$ it uses single-column crystals and single-layer joining and occupies one layer throughout ([direct manufacturing at two quadrants](../../proofs/03-general-construction.md#s03-05-h7)).

Item 2: at three quadrants any two columns are directly adjacent in the ring, non-pin cells of one layer belong to one group, and the height intervals of distinct non-pin groups are disjoint, hence every support cycle passes through a pin; maximal stationary group settlement for Cut and Pin, the grounded or pin-bearing support of both halves in Swap, and the preservation property of Stack together give the induction over the manufacturing tree.

Item 3: Swap uses a three-column long half and a two-column short half, and neither two nor three columns leave room for instability within five layers: the height intervals of distinct non-pin groups in the short half are disjoint, the long half is stable once actually cut, and a merged group inherits the ground or pin path supplied by the short half. Five-layer full shapes also exclude a two-layer pin-free cycle — on a five-column ring two nonadjacent vertical crystal edges have no contact column that stays clear of both.

Item 4: for odd $n \le 7$ both sides are at most four columns wide, and the segment theorem used in item 3 of Theorem 1.1 depends only on the retained width, so both sides are always stable. The long outlet at $n = 9$ is five columns wide and directly accommodates the five-column construction of Proposition 1.2, so nine is the first odd quadrant count at which an unstable long half cut can appear. Q.E.D.

In the integer split model at $n=1$ the long outlet retains the single column and the short outlet is empty. A nonempty shape is manufacturable exactly when it is continuously occupied from the ground and every pin below its highest crystal belongs to the grounded pin prefix. Necessity comes from single-column downward stops and the pin-prefix invariant; for sufficiency, compact ordinary cells and a crystal core are built layer by layer, the prefix is refilled with Pin, and finally the ordinary cells and pins above the crystals are appended. Crystal-free pillars are stacked directly layer by layer ([the one-quadrant model](../../proofs/03-general-construction.md#s03-09)).

## Tail Length for Arbitrary $(n, H)$: Potential-Function Bound and Zero-Tail-Pin Elimination

Once the height cap is released, a long series of Pin and Stack operations still follows the last Swap. Does this tail grow exponentially with the height? If not, does a bound linear in both $n$ and $H$ at once hold?

Take the trunk of the manufacturing tree: trace backward from the product $T$ along the lower-feed branch of a Stack and along the single input of Pin and Rotate, and stop at the nearest Cut, Swap, Crystallize, or basic feed output $A$. The stretch in between, which contains only Stack, Pin, and Rotate, is the **trunk tail**. For a shape $S$ let $b(S)$ be the number of ordinary-corner and pin cells and $c(S)$ the number of crystal cells; the **potential function** is $\theta(S) = b(S) - c(S)$. If the tail has already performed $i$ pins, the **augmented potential** is $\Omega = \theta + n i$. Let $h$ be the layer number of the lowest crystal in $T$, $p$ the number of tail pins, $s$ the number of effective stacks, and $L = p + s$, and let $p_{\min}(T)$ be the minimum tail-pin count over all manufacturing routes.

**Theorem 3.1 (An $O(n H)$ trunk-tail bound for crystal-bearing targets).** For any quadrant count $n\ge1$, $H \ge 2$, and crystal-bearing target $T$, after deleting identity stacks and redundant rotations,

$$
p \le h, \qquad s \le \theta(T) - \theta(A) + (n - 1) p, \qquad L = p + s \le n(3H - 1).
$$

For example the trunk of `6q5l` needs at most $84$ steps and that of `8q8l` at most $184$ steps.

**Proof.** The tail contains only Stack, Pin, and Rotate, and Rotate does not change $\theta$.

1. **Every product crystal is already at the start.** Stack lifts the whole upper feed beyond $H + 1$, so upper-feed crystals either shatter as they fall or interlock outside the cap and are truncated as a whole; the upper feed therefore contributes no product crystal. Pin first erases the fusion components touching the top and truncates the old top layer, then lifts the remaining cells one layer, refills the ground pins, and settles. Every crystal of $T$ is thus already in $A$, and each tail pin lifts it one layer as a whole and never introduces a new crystal.
2. **An effective stack must increase the potential.** The retained lower-feed part of a Stack output is $F(D)$, and the upper feed can only add ordinary cells and pins. Let $a$ be the number of upper-feed cells actually retained and $d$ the number of lower-feed crystals lost; then the increase of $\theta$ is exactly $a + d$. When $a = d = 0$ no upper-feed cell survives and no lower-feed crystal is lost, the output coincides with the lower feed, and this step is deleted outright. Every non-identity stack therefore raises $\theta$ by at least $1$.
3. **A pin must raise the augmented potential.** Pin deletes the $t$ ordinary or pin cells of the old top layer and refills $g \ge 1$ new pins according to the ground occupation before deletion, so the single-step change of $\theta$ is $g - t + d \ge 1 - n$ and $\Omega = \theta + n i$ grows by at least $1$ per step.
4. **Combined count.** Accumulating over the $s$ stacks and the $p$ pins separately gives $s \le \theta(T) - \theta(A) + (n - 1)p$ and $L \le \theta(T) - \theta(A) + n p$. Since every product crystal sits no lower than `z0` in $A$ and each pin lifts it only one layer, $p \le h \le H - 1$; with $-nH \le \theta \le nH$ this gives $L \le n(3H - 1)$. Q.E.D.

This bound covers the trunk only, excludes the manufacturing subtrees of the individual upper feeds, and is not a bound on search time or building count. The simplification theorem below releases shapes whose product crystals already sit on the start ground from the tail pins altogether.

```shapegrid
meta: H = 3
caption: Zero-tail-pin rewrite (4q3l, p = 1): the lift of the P–C compact pillar moves into the preparation stage, the lower feed is already the merged whole, and a single basic stack remains in the tail
cols: q0 q1 q2 q3
z2: .  .  .  .
z1: C  .  .  .
z0: P  .  N  .
---
cols: q0 q1 q2 q3
z2: .    . . .
z1: .    . . .
z0: N@2 . . .
MERGE Stack + F
cols: q0 q1 q2 q3
z2: N@2 . . .
z1: C   . . .
z0: P   . N .
```

**Theorem 3.2 (Zero tail pins for fully grounded original crystals).** If a tail contains $p$ pins while all crystals of the product sit on the ground `z0` in the start $A$, then the same target has a route with zero tail pins: put every `P^p C` compact pillar into the preparation stage and then refill ordinary corners and pins layer by layer. In particular, for $p \ge H - 1$ the crystals that remain in the product can sit only on `z0` in $A$, so a target with $p_{\min}(T) > 0$ necessarily satisfies $p_{\min}(T) \le H - 2$.

**Proof.** Let $E_i$ denote the ordinary corners and pins of layers $0$ through $i$ of the current item once the tail has performed $i$ pins.

1. **Prefix lemma: $E_i$ is stable on its own without crystals.** The start $E_0$ holds ground cells only. Stack deletes no old ordinary cell, and a block newly entering the prefix is necessarily stopped by a lower ordinary cell or by the ground; Pin lifts $E_i$ one layer as a whole and refills pins at the sites of the original ground occupation, re-merging same-layer ordinary blocks swallows no support edge of the next layer either, and the new landing cells are likewise stopped by lower ordinary cells or by the ground. Rotate only renumbers columns.
2. **Target crystals share one layer.** Every product crystal comes from the ground of $A$ and is lifted as a whole to layer $p$ by the $p$ pins; because every pin refills pins at the sites of the original ground occupation, each target crystal column is exactly one crystal on top of $p$ consecutive grounded pins, with neither a hole inside the column nor room for other material to insert.
3. **Explicit reconstruction.** For every target crystal column, perform $p$ pins from a ground crystal in the preparation stage, which gives a `P^p C` compact pillar (each step feeds a crystal below the cap, so nothing is truncated from above). Assemble these independent compact pillars inside the two complementary halves with the remaining columns empty, cut out the halves, and Swap them to obtain a new start $B'$. Then append the remaining ordinary corners and pins of the target from the bottom up: the material below each compact pillar is already fixed, and every added horizontal ordinary block or single pin is stopped by lower ordinary cells or by the ground and lands exactly at the target height; the ground through layer $p$ of a crystal column is already filled, and the higher cells are appended in target order. This gives a route with zero tail pins.
4. **Special case.** For $p \ge H - 1$ the crystals of the start at layer 1 and above all lie above the cap once lifted $p$ layers, so a product that contains crystals draws them necessarily all from the ground; a product without crystals gets a zero-tail-pin route from the prefix lemma and layer-by-layer appending as well. Hence $p_{\min}(T) > 0$ forces $p_{\min}(T) \le H - 2$. Q.E.D.

The two theorems together show that the tail length is capped linearly by $n$ and $H$, while a genuine need for pins arises only when the crystal sources lie below the target layers, and the minimum tail-pin count never exceeds $H - 2$.

## The General Half Catalog: Pre-Cut Original Inputs, Exact Upper-Feed Summaries, and Joint Closure

With the boundaries and the length bound in hand, what remains is decision and recipe: halves and upper feeds both explode under enumeration, so how can a finite procedure answer “manufacturable or not” for an arbitrary target and attach a real manufacturing tree? Treating the post-cut half directly as an entity input does not work — the two halves joined by Swap no longer recompute gravity, and a true half cut has already been shown to be possibly unstable, so taking an unstable half result as input changes the physical semantics. The upper-feed side cannot be enumerated one by one either.

**Definition 4.1 (True half, original-input credential, and upper-feed summary).** Each outlet output of a true cut is a **true half**, and the complete input recipe before the seam that produces it is the **original-input credential** of that half. For any upper feed $U$, order the ordinary blocks and single pins that would still land inside the height cap after the lift by increasing source layer (and by smallest quadrant within a layer), each entry recording only its column set and its ordinary-part or pin label, which gives the **upper-feed summary** $P(U)$; the summary contains neither crystals nor blocks that are necessarily above the cap.

**Theorem 4.1 (Exact upper-feed decomposition).** For any legal lower feed $D$ and upper feed $U$,

$$
S(D, U) = E(F(D), P(U)),
$$

where $S(D,U)$ is the Stack with lower feed $D$ and upper feed $U$, and $E$ drops the blocks one by one starting from the column tops of $F(D)$. Lower feeds with the same $F(D)$ share one original recipe, and upper feeds with the same $P(U)$ share one original recipe.

**Proof.** Stacking keeps the two feeds initially separate, and every lower-feed source layer lies below every upper-feed source layer, so the lower-feed contribution is exactly $F(D)$ and independent of $U$; computing the landing sites of the upper feed needs only the retained cells and column tops of $F(D)$. Once lifted to $H + 1$ the upper feed touches no ground; group it at its original cell positions and peel the stationary groups away with an empty ground seed, which leaves exactly the upper-feed groups that never moved — they are finally truncated as a whole yet still have to stop the blocks above them. Crystals of the remaining groups shatter on the first step, and ordinary corners and pins split into single-layer ordinary blocks and single pins; processing by increasing source layer, a block whose columns already hold a higher obstacle is necessarily above the cap under any lower feed and is dropped as a whole. For a block that survives, lower same-column obstacles can come only from $F(D)$ or from an earlier retained block, so only the precedence relations between blocks that share a column matter; blocks of equal rank have disjoint column sets and can be permuted freely. The landing therefore depends only on the column tops, which gives the identity. Q.E.D.

**Theorem 4.2 (Finite complete coverage by two catalogs).** Take the crystal-free shapes that can be manufactured layer by layer and the compact crystal-bearing shapes that can be assembled column by column as seeds. Each round starts from a seed, a true half of one catalog, or the original-input join of two complementary halves, appends only pins and stacks, and registers the true half-cut outlets and upper-feed summaries of the new endpoints into the catalogs until no catalog grows any further; then the manufacturability of every nonempty target is decidable with a manufacturing tree attached, and the total number of catalog keys is at most

$$
4^{aH} + 4^{bH} + 3^{nH},
$$

where $a = \lfloor n/2 \rfloor$ and $b = \lceil n/2 \rceil$.

**Proof.** The half catalogs are stored by outlet width and internal column order, and an empty marker means that the outlet carries no item. A round reads only the two catalogs of the previous round; the join of two complementary halves sends the two pre-cut credentials into Swap, and the machine performs exactly one true half cut inside, so even an unstable true half is registered safely. Every crystal-bearing start appends only pins and stacks (rotation is absorbed into the start and the upper-feed orientation), an endpoint that still holds crystals has a trunk tail of length at most $n(3H - 1)$, and a route that loses all crystals on the way falls back into the crystal-free seeds; every enumerated endpoint is compared against the target directly, and its full set of true half-cut outlets and upper-feed summaries enters the next round. The key count is estimated from the two side widths and the full-shape width: the two half catalogs hold at most $4^{aH}$ and $4^{bH}$ entries, the upper-feed summaries at most $3^{nH}$ (each cell empty, ordinary corner, or pin), and a catalog only grows and is finite, so the iteration stops after finitely many rounds and the resulting closure covers every manufacturable target. Q.E.D.

Written as a flow chart, this iteration is the overall skeleton of the solver:

```flow
caption: The joint expansion loop of the half catalog and the upper-feed summary catalog
start: the seeds are the crystal-free shapes manufacturable layer by layer and the compact crystal-bearing shapes assembled column by column
down: a round reads only the two catalogs of the previous round
step: the start is a seed, a true half, or the original-input join of two complementary halves | the join sends two pre-cut credentials and the machine performs exactly one true half cut inside
down: from this crystal-bearing start append only pins and stacks
step: each stack is evaluated with an entity representative from the upper-feed catalog and the landing comes from the exact summary | an endpoint that still holds crystals has a trunk tail of length at most n(3H-1)
down: register the true half-cut outlets and upper-feed summaries of the new endpoints into the catalogs
ok: stop when no catalog grows | this yields the finite complete decision and manufacturing tree at (n, H)
```

The repository's `HalfCatalog` covers only the half side of this, yet it gets the credential point exactly right:

```python
# File: shapez2_tmam/synthesis/half_catalog.py :: HalfCatalog.add (L15–L26)
def add(self, recipe: Recipe) -> None:
    """Pick the better outlet by steps, then slots.
    Only the key of the back half rotates, never the credential.
    """
    rules, half = self.builder.rules, self.builder.rules.quadrants // 2
    for start in range(rules.quadrants):
        # rotate to the current cut orientation, then take the true halves
        source = self.builder.apply("rotate", recipe, parameter=-start)
        front, back = rules.cut(source.result)
        back = rules.rotate(back, half) if back is not None else None
        for table, key in ((self.fronts, front), (self.backs, back)):
            previous = table.get(key)
            cost = (source.step_count, source.register_count)
            # the key is the cut half, the value the pre-cut source
            if previous is None or cost < (
                previous.step_count, previous.register_count
            ):
                table[key] = source
```

The decisive line is `table[key] = source`: the key is the half after the cut, while the value is the complete input recipe from before the cut. Hence when `join()` finally calls `apply("swap", first, second)`, Swap performs one true half cut on each original shape inside the machine, so cross-seam fusion and gravity match the machine and no semantic drift from “cut once and glue back” enters the recipe; it compares step count and then slot count, picks the best solution over all cut orientations, and finally rotates back to the original orientation ([half_catalog.py L34–L53](../../../synthesis/half_catalog.py#L34-L53)). Together these two points are where the earlier conclusion that a true half cut can be unstable lands in the engineering: the catalog never assumes that a post-cut result can serve directly as input and stores only original shapes that match the physics.

Paper VI uses exactly this panoramic map to enter deep water: once the width is fully released, which new support structures still emerge at four, five, and six layers, and which lower bounds no width can escape.

## References and Proof Volume Index

| Module and symbol | Content in this paper | GitHub source location |
|---|---|---|
| `Rules.collapse` | the settlement operator $F$ and the column-top scan | [`physics.py` L133–L154](../../../synthesis/physics.py#L133-L154) |
| `Rules.cut` | fusion groups settle separately on each side of the half cut, and odd quadrants take $\lfloor n/2 \rfloor$ | [`physics.py` L163–L169](../../../synthesis/physics.py#L163-L169) |
| `Rules.stack/pin/swap` | upper-feed lift, pin refill, and a merge that does not recompute gravity | [`physics.py` L171–L204](../../../synthesis/physics.py#L171-L204) |
| `in_support_class` | linear flooding for $\mathcal{G}$ and $\mathcal{K}$ | [`support.py` L8–L30](../../../synthesis/support.py#L8-L30) |
| `CornerBuilder.admissible` | the $\mathcal{O}(H)$ state machine of the column condition | [`corners.py` L36–L57](../../../synthesis/corners.py#L36-L57) |
| `HalfCatalog.add/join` | pre-cut original-input credentials and half indexing | [`half_catalog.py` L15–L53](../../../synthesis/half_catalog.py#L15-L53) |

| Scope in this paper | Topics | Full reference proof volume |
|---|---|---|
| Chapter 1 | the four boundaries, four-layer closure, five-layer universal stability, and the ten-quadrant six-layer witness | [06-19 Stability boundary of four-column halves](../../proofs/06-forced-words.md#s06-19), [s06-19-h6](../../proofs/06-forced-words.md#s06-19-h6), [s06-19-h5-all-widths](../../proofs/06-forced-words.md#s06-19-h5-all-widths), [s06-19-h3](../../proofs/06-forced-words.md#s06-19-h3) |
| Chapter 2 | the two-quadrant criterion, three and five quadrants, and the odd unequal split | [03-05 Two quadrants at arbitrary layers](../../proofs/03-general-construction.md#s03-05), [03-09 Unequal half cuts and odd quadrants](../../proofs/03-general-construction.md#s03-09) |
| Chapter 3 | the potential function, the linear tail bound, and zero-tail-pin elimination | [01-07 Linear tail bound](../../proofs/01-foundations.md#s01-07), [01-08 Zero-tail-pin elimination](../../proofs/01-foundations.md#s01-08) |
| Chapter 4 | exact upper-feed summaries and the half–upper-feed joint closure | [04-06 Exact upper-feed summary](../../proofs/04-stacking.md#s04-06), [03-10 Joint closure](../../proofs/03-general-construction.md#s03-10) |
