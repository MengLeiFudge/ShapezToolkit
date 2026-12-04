# TMAM Theory III: The Hexagon Standard Mode (6q4l): Three-Column Release and Catalog-Free Decision

**Abstract.** The manufacturability criterion at four quadrants and four layers has only two gates: every column satisfies condition A, and the whole shape is stable. Turning the quadrant count to six changes the half width from two columns to three while the height stays at four layers, so this paper asks whether these two gates are still sufficient at `6q4l`. Starting from column-by-column peeling, which deletes one column and fills a full-height ordinary pillar at the other end, the analysis first presses the three-column problem back onto two columns, obtaining an exact peeling criterion on the failing side. It then proves that when both directions fail at once the middle column can only take the narrow form $(\cdot, N, \cdot, Y)$ with exactly two dangling places, which cuts the whole failure domain into three manufacturable constructions and two non-manufacturable forbidden patterns and yields a necessary and sufficient criterion for three-column halves. That criterion then feeds a full-shape reverse search that reads no half catalog, and fixes the worst-case tail-pin count at the tight value one. Finally a four-column counterexample shows that the three-column criterion necessarily misses at eight quadrants and four layers, and a same-layer strip proposition extends the gap to any fixed window width.

**Keywords:** six quadrants and four layers; `6q4l`; column-by-column peeling; bidirectional peeling failure domain; tight tail-pin bound; four-column blind spot

## Research Question: Why Three-Column Halves Cannot Reuse the Two-Column Criterion

Fix six quadrants $n = 6$ and the shared manufacturing cap $H = 4$, number layers from $z_0$ upward, and write $X_z$ for the cell of column $X$ at layer $z$. Paper I already sandwiched the manufacturable set between two necessary conditions: a manufacturable shape is stable, that is $F(T) = T$; and every bonded group reaches ground or a pin-bearing support cycle along support edges (these shapes form $\mathcal{K}$), while every column also satisfies four single-column necessary conditions (condition A, with $\mathcal{A}$ the set of shapes whose columns are all legal). Paper II proves that a two-column half at four quadrants and four layers is obtained by the two-column construction with ordinary pillars whenever it satisfies condition A and is stable.

A single half cut at six quadrants leaves three consecutive columns, which gives the object used throughout this paper.

**Definition 1.1 (Halves and three-column halves).** Any shape obtained by cutting a shape in half under the native rules is called a **half**, and the copy that after settlement actually lands on the outlet is called a **true half**. A single half cut at six quadrants leaves three consecutive columns; if these three columns, with everything outside them empty, are stable, the shape is called a **three-column half** and its three columns are named $L, M, R$ from left to right, where $L$ and $R$ are not directly adjacent inside the shape.

To carry the two-column criterion over to three columns, the cheapest route first peels one column away so that the remaining two columns fall back into the solved case.

**Definition 1.2 (Column-by-column peeling).** **Peeling from the left** means: temporarily delete $L$, add a full-height ordinary pillar outside $R$ as a helper, manufacture the remaining two columns $M, R$ by the ordinary-cell and scaffolding rules, then add the column contents of $L$ back, and finally cut the helper away along the outer edge of the target three columns; **peeling from the right** is symmetric. When one direction can be carried through by these steps, that direction **passes**, and when neither direction passes, the three-column half is in a state of **bidirectional peeling failure**.

Whether either direction can be carried through depends only on whether the groups of the middle column still stand once one column is deleted.

**Lemma 1.1 (Criterion for a peeling direction).** Let $T$ be a stable half occupying three consecutive columns $L, M, R$ whose columns satisfy condition A. Left peeling passes if and only if, in the group diagram that reads only columns $M, R$, every non-pin group confined to the middle column touches ground or has an occupied cell directly beneath its lowest cell. Right peeling takes the symmetric condition.

**Proof.** After the first peel removes $L$, the full-height ordinary pillar outside $R$ is adjacent to $R$ at every layer, so every non-pin group that occupies $R$ bonds with the helper as one body and thereby gains support through the grounded helper. A group confined to $M$ cannot reach the helper, and because its cells are consecutive inside that column the only possible blocker is the cell directly beneath its lowest cell; when that cell is empty the whole group hangs free and the peel fails on the spot. If every middle-column group has a blocker, descending group by group along these blockers strictly decreases the layer index, so within finitely many steps the descent reaches a group that touches ground or a group supported by the helper, and the first peel completes. The second peel keeps only the original $R$ and two helpers, so all non-pin groups touch a helper and the later checks pass automatically; the column contents of $L$ are added back layer by layer by the ordinary-cell and scaffolding rules, and the cell directly beneath each pin still satisfies condition A1. Judging the middle-column groups needs only a sequential scan of the height intervals of the two columns. Q.E.D.

Lemma 1.1 presses the three-column problem back onto two columns, but it draws no conclusion when both directions fail at once. This is no edge case: in the half below every column satisfies condition A and the whole shape is stable, yet each direction leaves one dangling place.

```shapegrid
meta: n = 6 (empty columns omitted), H = 4
caption: The dangling places a three-column half leaves on both sides when both peeling directions fail: the left panel shows the middle and right columns with the outer helper after deleting L, the right panel shows the left and middle columns with the outer helper after deleting R
title: Low middle cell unsupported after left peeling
wrap: off
cols: M R Helper
z3: C N N
z2: . P N
z1: N P N
z0: . P N
note: The cell below layer 1 of column M is empty and not adjacent to the helper
---
title: High middle cell unsupported after right peeling
wrap: off
cols: Helper L M
z3: N . C
z2: N C .
z1: N N N
z0: N N .
note: The cell below layer 3 of column M is empty and not adjacent to the helper
```

In the first panel the low cell of the middle column is caught only by $L_1$, and in the second panel the high cell of the middle column is caught only by $R_3$, so deleting either side leaves a dangling segment in the middle column. The next section proves that no machining route produces this half, while its close relative is produced by one extra step; the whole difference lies in the concrete shape of those two dangling places in the middle column.

```flow
caption: Decision route for three-column halves at six quadrants and four layers
start: Three-column half | Every column satisfies condition A and the whole shape is stable
down: Try column-by-column peeling first: delete one column and fill a full-height ordinary pillar at the other end
check: Does one peeling direction pass the scaffolding check? | The criterion reads only the lowest cell of each middle-column group after the deletion
branch:
  ok: One direction passes | The remaining two columns reuse the four-quadrant ordinary-cell and scaffolding construction and give the manufacturing tree directly
  fail: Both directions fail | The middle column keeps only two dangling places, so the failure-domain decision takes over
endbranch
down: Once the failure domain closes, full-shape reverse search needs only finite depth
ok: Three constructions and two forbidden patterns cover the domain exclusively | The construction set and the forbidden-pattern table sandwich into a necessary and sufficient criterion
```

## The Bidirectional Peeling Failure Domain: Three Constructions and Two Forbidden Patterns

The negation of Lemma 1.1 squeezes the failure domain so narrow that its manufacturable and non-manufacturable parts can be exhausted outright.

**Lemma 2.1 (Shape of the bidirectional failure domain).** Let $T$ be a stable half occupying three consecutive columns $L, M, R$ whose columns satisfy condition A, and suppose both peeling directions fail. Mirroring the whole shape if necessary so that $M_1$ is caught by $L$ and $M_3$ by $R$, the middle column reads $(\cdot, N, \cdot, Y)$ from bottom to top with $Y \in \{N, C\}$, while $M_0, M_2$ are empty, $L_0$ is occupied, $L_1$ is a non-pin cell, $L_3$ is empty or a pin, $R$ occupies all four layers consecutively, $R_1 = P$, and $R_3$ is a non-pin cell.

**Proof.** By the negation of Lemma 1.1, each direction supplies a non-pin group that is confined to the middle column and has an empty cell directly beneath its lowest cell. The two groups cannot be one group: if they were, it would have neither a same-layer non-pin neighbor nor a blocker inside the full half, contradicting stability. The lowest cell of the lower group can lie only at layer 1 and the lowest cell of the higher group only at layer 3, since otherwise the cell directly beneath the lowest cell of the higher group is no longer empty; each group is a single cell, so $M_0$ and $M_2$ are empty and $M_1$, $M_3$ are two single-cell non-pin groups.

$M_1$ cannot be a crystal: the cell directly beneath it, $M_0$, is empty, and condition A3 requires the first occupied cell downward in that column to be ordinary, yet no cell lies further down in that column. Hence $M_1 = N$ and $M_3 = Y$ is ordinary or crystal.

Inside the full half each group must attach to one outer column, otherwise it still has no support. If both groups attached to the same side, then after deleting the other side both groups would reach that outer column through neighboring cells and that direction would pass, contradicting the hypothesis. So the two groups attach to different sides, and by convention $M_1$ attaches to $L$ and $M_3$ to $R$. Attaching $M_1$ to $L$ means bonding with the same-layer neighbor $L_1$ into one group, so $L_1$ is neither empty nor a pin. $M_3$ does not attach to $L_3$, so $L_3$ is only empty or a pin; likewise $R_1$ is empty or a pin.

$R_2$ is occupied: the group of $M_3$ contains $M_3$ and $R_3$, and if $R_2$ were empty as well every cell of that group would have an empty cell directly beneath it and the whole group would hang free. If $R_1$ were empty, then $R_2$ itself or its group would likewise lose its blocker, so $R_1$ is a pin, and condition A1 then forces $R_0$ to be occupied. If $R_3$ were a pin, $M_3$ could not bond to it and $M_3$ would have no support. Finally $L_0$ is occupied: the group containing $M_1$ gains support only through $L$, and $L_0$ beneath $L_1$ is the only ground path of that group. Q.E.D.

**Theorem 2.1 (Necessary and sufficient criterion for three-column halves at six quadrants and four layers).** Let $T$ be a stable half occupying three consecutive columns $L, M, R$ whose columns satisfy condition A. If some peeling direction passes the criterion of Lemma 1.1, then $T$ is manufacturable. Otherwise $T$ is in a state of bidirectional peeling failure, and then $T$ is manufacturable if and only if at least one of the following three items holds:

1. $Y = N$ and $R_3 = N$;
2. $Y = N$, and at least one of the following holds: $L_2=N$, or $L_1=N$ and $L_2\ne C$;
3. $Y = C$, $L_1 = N$, $L_2$ contains no crystal, and $R_2 = P$.

Every other stable half satisfying Lemma 2.1 is not manufacturable.

**Proof.** A manufacturing tree is constructed for each of the three items, and the remaining sources are ruled out one by one by tracing manufacturing trees backwards.

**Item 1.** Deleting $M_3$ and $R_3$ leaves a prefix. Its middle column keeps only $M_1$, which already bonds to $L_1$, so peeling from the right passes by Lemma 1.1. Stack $M_3, R_3$ as one single-layer horizontal pair: the column tops under the two cells of the pair are $M_1$ and $R_2$, the horizontal pair falls rigidly as one body, and the landing is decided by the higher pin top $R_2$, so the pair stops exactly at $z_3$, where the two ordinary cells bond to each other on landing.

```shapegrid
meta: n = 6 (three-column half), H = 4
caption: Construction for item 1: the prefix with the top pair deleted is manufacturable by right peeling, and the two ordinary cells are then stacked in as one single-layer horizontal pair
wrap: off
cols: L M R
z3: . . .
z2: . . P@1
z1: N@1 N@1 P@1
z0: N@1 . P@1
---
wrap: off
cols: L M R
z3: . . .
z2: . . .
z1: . . .
z0: . N@2 N@2
MERGE Stack + F
wrap: off
cols: L M R
z3: . N@2 N@2
z2: . . P@1
z1: N@1 N@1 P@1
z0: N@1 . P@1
```

**Item 2.** First build a preparation half outside $L$: the outermost column takes $N, N, N, C$, and $L_3$ temporarily holds an auxiliary crystal; when $L_2$ is a pin or empty, the same auxiliary crystal tower continues downward along $L$ and occupies $L_2$ and the empty positions below, which keeps it from fusing with the ground crystal retained in $L$. The cells $M_1$ and $M_3$ bond to $L_1$ and $L_3$, respectively, and these three columns are manufacturable by peeling from the $M$ side. Then swap in the independent compact pillar $R$ and cut the outer pillar away along the outer edge of the target three columns: the top crystal of the outer pillar and $L_3$ belong to one fusion group, which the cut destroys as a whole; $M_3$ shares no fusion edge with the two crystals and still bonds to $R_3$ after the cut, and the empty $M_2$ cannot drag the middle column along.

```shapegrid
meta: n = 6 (empty columns omitted), H = 4
caption: Construction for item 2: the top crystal of the outer pillar fuses with L_3, which is temporarily replaced by a crystal, so the final cut along the outer edge destroys that whole group while the high middle cell stays bonded to R_3
wrap: off
cols: Helper L M R
z3: C C N C
z2: N N . P
z1: N N N P
z0: N N . P
SPLIT Cut (left half) + F | Cut (right half) + F
wrap: off
cols: Outer
z2: N
z1: N
z0: N
---
wrap: off
cols: L M R
z3: . N C
z2: N . P
z1: N N P
z0: N . P
```

**Item 3.** First stand a full-height ordinary pillar outside $L$ and preset only the ground cell of $L$; the left-and-middle ordinary pair of target layer 1 is raised as a whole to layer 2, so $Y$ sits on the heads of that ordinary pair. These three columns are manufacturable by peeling from the $M$ side. After swapping in the continuous compact pillar $R$, remove the outer pillar: $R_2$ is a pin, the raised pair cannot bond to it, the whole block falls back one layer, and it lands exactly on $L_0$; $Y$ stays in place, held by $R_3$ and the pin top $R_2$. Finally the non-crystal suffix of $L$ that has not yet settled is added back.

```shapegrid
meta: n = 6 (empty columns omitted), H = 4
caption: Construction for item 3: the outer pillar holds the ordinary pair at layer 2, and after the pillar is removed the pair falls back to layer 1 while the middle crystal is held by R_3 and R_2 throughout
wrap: off
cols: Helper L M R
z3: N . C N
z2: N N N P
z1: N . . P
z0: N N . P
SPLIT Cut (left half) + F | Cut (right half) + F
wrap: off
cols: Outer
z3: N
z2: N
z1: N
z0: N
---
wrap: off
cols: L M R
z3: . C N
z2: . . P
z1: N N P
z0: N . P
```

The negation of the three items lands exactly on two **forbidden patterns**, so the two formulas and the three items are complements of each other. When $Y = C$ item 3 fails, which is equivalent to at least one of $L_1, L_2$ being a crystal or $R_2$ being a non-pin cell (forbidden pattern one); when $Y = N$ items 1 and 2 fail together, which is equivalent to $R_3 = C$, at least one of $L_1$ and $L_2$ being a crystal, and $L_2 \ne N$ (forbidden pattern two). Checking this needs only the two cases for $L_1$: when $L_1 = C$ item 2 necessarily fails, and when $L_1 = N$ a single branch remains, whether $L_2$ equals $N$.

```shapegrid
meta: n = 6 (three-column half), H = 4
caption: The two forbidden patterns: in the left panel the middle crystal is a same-layer neighbor of the temporary top crystal, so the final cut deletes it along with the group; in the right panel the upper right is a crystal and the low part of the left column is a crystal, so the top pair cannot be added and the temporary crystal tower cannot survive either
title: Forbidden pattern one: the middle crystal shares a layer with a crystal on the left
wrap: off
cols: L M R
z3: . C N
z2: N . P
z1: C N P
z0: N . P
note: The temporary top crystal and the middle crystal belong to one fusion group
---
title: Forbidden pattern two: the upper right is a crystal and the lower left is a crystal
wrap: off
cols: L M R
z3: . N C
z2: . . P
z1: C N P
z0: N . P
note: The top pair cannot be added afterwards, and the temporary crystal tower fuses with the retained crystal
```

**Forbidden pattern one.** If $L_1$ or $L_2$ is a crystal, $M_1$ has nowhere to land: the cell directly beneath it is empty, its right neighbor $R_1$ is a pin, and a left neighbor that is a crystal cannot be passed through, while above an ordinary left neighbor the retained crystal $L_2$ sits flush, so a cell falling from a higher layer hits that crystal first; adding the left-and-middle pair together at layer 1 by stacking fails as well, since the fed crystal always shatters during stacking and the crystal at $L_1$ can only come from the lower input. If instead $L_1 = N$ and $L_2$ contains no crystal, item 3 is the only route left, but $Y$ is a same-layer neighbor of $L_3$, so as soon as the temporary top crystal lands at $L_3$ it belongs to the same fusion group as the middle crystal, the final cut that destroys the outer pillar deletes the middle crystal with it, and a non-pin $R_2$ also blocks the raised pair from falling back.

**Forbidden pattern two.** $R_3$ is a crystal, so the top pair of item 1 cannot be added afterwards: the fed crystal always shatters, and a tower truncated beyond the cap cannot survive either. $L_2$ is not ordinary and at least one of $L_1$ or $L_2$ is a crystal, so the temporary crystal tower of item 2 either fuses vertically with the retained crystal at $L_1$ or is stopped below by the retained crystal at $L_2$, and fusion across the seam necessarily deletes the cells of $L$ that must be retained.

**Joint exclusion.** No other machine supplies these cells. The starting state cannot preset $M_1$: the target $M_0$ is empty, and a cell at $M_0$ cannot be deleted, since a crystal there would fuse only with the equally retained $L_0$ and deleting it removes that retained cell as well, while an ordinary cell or a pin there never disappears. A cut retains the whole column $R$, which stays in place bonded as one body with the same-layer source cells in $M$, so $M_1$ gains no landing; and when $M_0$ is empty the cut settlement gives it no new landing either, so the pre-cut input carries the same two forbidden patterns. A pin operation adds bottom pins only in columns whose old ground is occupied, so it adds no pin where $M_0$ is empty, and after the lift the middle column still has no landing. If a swap cuts inside the three columns, the copy containing the middle column loses the support of $M_1$ or $M_3$ on one side, contradicting the stability required of a half-cut output; when all three columns fall on one side, the problem returns to the pre-cut input. In a stack the old cells stay in place, and $R_3$ is either a crystal, which can lie only in the lower input that has already settled, or it needs the support of $R_2$ from the lower input, so the whole column $R$ lies in the lower input; when $Y$ is a crystal, $M_1$ lies in the same column beneath it and therefore in the lower input as well, where $M_1$ already bonds to $L_1$, so $L_1, L_0$ are old cells too; when $Y$ is ordinary, the low crystal of $L$ with the prefix beneath it lies in the lower input, and $M_1$ and $M_3$ have neither a same-layer ordinary neighbor added in the same batch nor a blocker in their own column. Crystallization writes only crystals, and basic feed supplies a single layer, so neither produces these ground gaps or the isolated top crystals. Every machine therefore hands the same three-column constraint unchanged to a smaller subtree until basic feed can no longer provide it, a contradiction. Q.E.D.

The repository writes these three constructions as three entry points and rejects the remaining branches directly against the forbidden-pattern table, see [corners.py :: CornerBuilder._four_layer_half](../../../synthesis/corners.py#L240-L264): `supported_half` handles the prefix of item 1, `_cut_top_helper` corresponds to item 2, and `_cut_lower_pair` corresponds to item 3.

```python
# File: shapez2_tmam/synthesis/corners.py :: _four_layer_half (L240–L261)
    def _four_layer_half(self, target: Shape) -> Recipe | None:
        """Complete the addition and the two final-cut releases."""
        rows = target.layers
        assert len(rows) == 4
        low = 0 if rows[1][0] not in (EMPTY, PIN) else 2
        high = 2 - low
        top_crystal = rows[3][1][0] == "c"
        low_clear = rows[1][low][0] != "c" and rows[2][low][0] != "c"
        if not top_crystal and rows[3][high][0] != "c":
            cells = self.rules.cells(target)
            del cells[3, 1], cells[3, high]
            prefix = self.rules.fold(cells)
            assert prefix is not None
            source = self.supported_half(prefix)
            assert source is not None
        elif top_crystal and low_clear and rows[2][high] == PIN:
            source = self._cut_lower_pair(target, low, high)
        elif not top_crystal and (low_clear or _material(rows[2][low]) == 1):
            source = self._cut_top_helper(target, low, high)
        else:
            return None
        result = self.builder.append_noncrystal(source, target)
```

## Catalog-Free Full-Shape Reverse Search and One Tail Pin

Theorem 2.1 decides halves. A full shape still raises two questions: with which cut orientation to start, and how many pins the tail needs. The machining segment after the last cut or swap in a manufacturing tree is called the **tail**, its number of pin operations is written $p$, and this count is called the **tail-pin count**.

For a crystal-bearing target $T$, let $h_-$ and $h_+$ be the lowest and highest crystal layers of the whole shape, and for every crystal-bearing column $q$ let $c_q$ be its lowest crystal layer, $m_q$ the number of ordinary cells beneath it, and $\delta_q \in \{0, 1\}$ indicate whether an empty cell occurs among those layers. The reverse-search skeleton matches the four-quadrant version of Paper II: reverse-search a stacking run first, then reverse-search one pin operation, with the depth read off directly from the crystal positions; the only difference is that the depth bound must be recomputed for six quadrants.

**Theorem 3.1 (The worst-case tail-pin count at six quadrants and four layers is 1).** Every manufacturable target at six quadrants and four layers has a recipe with $p \le 1$, and some target requires $p = 1$.

**Proof.** First establish the upper bound. If all retained crystals of a two-pin route come from layer 0 of the starting state, the [zero-tail-pin rewrite](../../proofs/01-foundations.md#s01-08) applies. Every remaining route has one layer-1 source crystal; rotate it to $q_0$ and prepare the standard form of the low part together with its deletion slots. At most two crystal towers are then deletable low down: layer 1 holds only the retained crystal at $q_0$ and the two independent components awaiting deletion at $q_2, q_4$, so there are at most two deletion slots. If there is at most one slot, raise the whole old low part by one layer and add one layer of bottom pins following the old ground occupancy and the first landings; this pin operation is then absorbed into the starting state, and replaying afterwards at the original heights turns two pins into one. If both slots are used, take the state right after the first pin operation: the occupied cells of layer 0 are all pins, every cell of layer 1 has a bottom pin in its own column, layer 2 keeps only the retained crystal at $q_0$ and the crystal awaiting deletion at $q_4$, and $q_2$ is already empty; $q_1$ adjoins $q_0$, $q_3$ adjoins $q_4$, and $q_5$ adjoins both low-part crystals, so a pin originating in an odd column, if it falls because a low crystal is deleted, lands only on a bottom pin. This state can be prepared directly as the two halves $(q_5, q_0, q_1)$ and $(q_2, q_3, q_4)$: the low support on each side is complete, the crystal-bearing columns are continuous, and only the ordinary cells of layer 2 may lack a blocker in their own column. After the swap, replaying every operation after the first pin operation, including the low-part feed records, keeps a single pin operation in the tail.

Now the lower bound. In the target below the two halves are supported by a short $N, C$ pillar at $q_0$ and a full-height crystal pillar at $q_3$, respectively; first swap and combine the two halves, then delete the crystal tower at $q_3$ with one pin operation while lifting the whole shape, which yields $N, N, C, N, N$ around $q_0$ at layer 2 and only the ordinary cell at $q_0$ at layer 1. Without a tail pin the cells directly beneath those four high ordinary cells are all empty, so they can appear only together with the middle crystal in a zero-tail-pin starting state; any cut orientation leaves one segment of that span in a half that lacks both the crystal and a blocker, and a half-cut output cannot be stable. Hence $p = 1$ cannot be skipped. The slot-by-slot accounting and the cell-by-cell verification of low-source trajectories appear in [07-14 Tight four-layer tail-pin bound](../../proofs/07-reductions.md#s07-14-four).

```shapegrid
meta: H = 4
caption: A four-layer target that must use one tail pin: each half is stable and manufacturable, and after the swap and combination one pin operation deletes the right crystal tower and lifts the middle span to layer 2
cols: q0 q1 q2 q3 q4 q5
z3: . . . C . .
z2: . . . C . .
z1: C N N C N N
z0: N . . C . .
VVV Pin + F
cols: q0 q1 q2 q3 q4 q5
z3: . . . . . .
z2: C N N . N N
z1: N . . . . .
z0: P@new . . P@new . .
```

**Theorem 3.2 (Catalog-free complete reverse search at six quadrants and four layers).** Take

$$b_6(T)=\min\left(1,\ h_-,\ \max(0,\ h_+-1),\ \min_{q}\left(c_q-m_q-\delta_q\right)\right),$$

and try $p = 0$ upward to $b_6(T)$ in turn: reverse-search a stacking run first, then reverse-search one pin operation and decrement $p$; the reverse stack keeps only the column prefixes of the target and retains every crystal, the added cells contain only ordinary cells and pins, and every added pin and every added horizontal ordinary block touches ground or has direct support in the target; the reverse pin enumerates previous states through the order-preserving source relation column by column and then verifies them against the exact forward equality; at $p = 0$ it checks two true halves in each of the three cut orientations and decides by Theorem 2.1. The procedure returns a manufacturing tree exactly when $T$ is manufacturable, and it never reads a half catalog.

**Proof.** Positive decisions hold: every step is verified through cell equalities and the physical semantics, the terminal case gives a true recipe by Theorem 2.1, and the materials and labels of individual cells are filled back along the retained cells. Completeness traces a true manufacturing tree backwards: the last cut gives two true halves, the last swap itself gives the two halves, and basic feed and compact crystallized shapes are each manufacturable; every stacking segment of the tail reduces to basic blocks inside $\mathcal{K}$, and both the prefix criterion and the landing formula are independent of height. The positions of retained crystals give $p \le h_-$, the columnwise count below crystals gives $p \le c_q - m_q - \delta_q$, and when $p = h_+ > 0$ all retained crystals lie on the original ground, so the zero-tail-pin rewrite applies; Theorem 3.1 then caps the bound at $1$. At least one route therefore lies inside the searched depth. The depth is finite and every layer has finitely many branches, so exhausting them refutes the target. Q.E.D.

The enumeration counts depth in the four material classes, while recipe code also keeps the individual labels (the label-abstraction proposition of Paper I). In the repository, [solver6.py :: Solver6.solve](../../../synthesis/solver6.py#L48-L109) joins the depth bound with the reverse stack and the reverse pin into one `search` routine, and the half entry point is still the three constructions of Theorem 2.1. The finite check gives three numbers: of the $1680$ oriented structures that fail both peeling directions, $834$ obtain cell-by-cell certificates and the rest are excluded by the manufacturing-tree argument of Theorem 2.1; $377$ forward-reachable samples together with the target above that requires a tail pin pass full-shape reverse search; and at four layers the $697$ double-deletion-crystal starting points are made directly in the same cut orientation into the low part after the first crystal deletion, followed by one pin operation, with cell-by-cell verification to the same cells and labels.

## The Four-Column Blind Spot and the Failure of Fixed Windows

Theorem 2.1 decides the three-column window completely. Once a half becomes four columns ($L, M_1, M_2, R$ at eight quadrants and four layers), this criterion is no longer sufficient: the three-column forbidden patterns remain necessary exclusions, yet they are not sufficient.

**Theorem 4.1 (The four-column counterexample is not manufacturable).** The four-column half below satisfies condition A and is stable as a whole, no consecutive three-column window shows either forbidden pattern of Theorem 2.1, and yet it has no manufacturing tree.

```shapegrid
meta: n ≥ 8 (four-column half), H = 4
caption: The four-column blind-spot counterexample: the low ordinary cells of the two interior columns keep each other company, the left three columns cannot see the right pin pillar and the right three columns cannot see the low crystal on the left, yet the whole span is unsolvable
wrap: off
cols: L M1 M2 R
z3: . C  C  C
z2: . .  .  P
z1: C N  N  P
z0: N .  .  P
note: Inside the figure the four columns are pairwise adjacent, and the two ends are not directly adjacent
```

**Proof.** Column by column: all four columns satisfy condition A, the whole shape is stable, the low ordinary pair is held by the crystal at $L_1$ and by $L_0$ on the ground, and the three top crystals are held by the right pin pillar. The left three columns $(L, M_1, M_2)$ lack the right pin pillar that Theorem 2.1 requires, since column $M_2$ holds no pin at all; in the right three columns $(M_1, M_2, R)$ the low-side column $M_1$ is ordinary at layer 1 and empty at layer 2 and contains no crystal, so neither forbidden pattern applies. Every three-column magnifier passes it.

Exclude by reverse tracing. The interior layer-1 ordinary cells have no direct blocker, and cut settlement never invents landings for them, so they already sit in place in the pre-cut input: should the ground hide a crystal awaiting deletion, it is trapped between the retained cells of the two ends and the layer-1 ordinary cells and cannot reach a seam; a crystal awaiting deletion at layer 2 fuses into the retained top crystals; ordinary cells and pins are never cut away, so the pre-cut input still carries the same four columns. If a swap cuts between the four columns, at least one post-cut half loses the low crystal at the left end or loses the support that the right pin pillar gives the top crystals, contradicting the stability required of a half-cut output; when all four columns fall on one outlet, the problem returns to the pre-cut input. Stacking retains the crystals and the prefix beneath them, and the two low ordinary cells have no blocker and cannot be added in the same batch as a crystal, so they already lie in the lower input. Crystallization writes only crystals, and basic feed supplies a single layer once. Induction along the manufacturing tree gives the contradiction. Q.E.D.

The same mechanism extends to any span. Replace the middle column of Theorem 2.1 by a consecutive strip of length $k \ge 1$, give every column the same low structure $(\cdot, N, \cdot, Y)$, keep the two end conditions unchanged, and $k = 2$ is exactly the four-column family at eight quadrants and four layers.

**Proposition 4.1 (Same-layer strips of any span).** Let the consecutive column segment be $L, M_1, \dots, M_k, R$, where $L$ has layer 0 occupied, layer 1 non-pin, and layer 3 empty or a pin, while $R$ occupies all four layers with a pin at layer 1 and a non-pin cell at layer 3, and every interior column reads $(\cdot, N, X_i, Y_i)$ from bottom to top with $X_i$ any of the four material classes and $Y_i \in \{N, C\}$, and let the whole segment be stable as an isolated half with every column satisfying condition A. The segment is manufacturable if and only if one of three items holds: at least one $X_i$ is occupied; all $Y_i$ and $R_3$ are ordinary; or $L_1 = N$, $L_2$ contains no crystal, and $R_2 = P$.

**Proof.** The constructions only spread the three steps of Theorem 2.1 over the span: in the branch where interior cells carry the bands, build the prefix with $R$ removed so that both the high and the low band have an interior blocker, peel column by column along the end of the strip, and after swapping in $R$ cut again along the outer edge; the ordinary-cell branch first deletes the top cells of the interior columns and of $R_3$, then peels column by column from the right end, and finally restores them with one single-layer ordinary feed spanning the whole strip; the $R_2 = P$ branch raises the whole row of low ordinary cells together with $L_1$ to layer 2, and after the pillar is removed $R_2$ is a pin while the whole row drops exactly onto $L_0$. Exclusion runs the same way: when all three branches fail, the source of each interior layer-1 ordinary cell lies at most at layer 2, while the same column still keeps a retained cell at layer 3; a moving block that is to reach layer 1 must meet ground resistance in some column, but the interior columns have empty ground and $R_1$ is a pin, so it can only land on $L_0$ through $L_1$ of the same block. When $L_1$ or $L_2$ is a retained crystal this single path is occupied; the remaining case is $Y = C$ with a non-pin $R_2$, where the rightmost interior layer-1 ordinary cell stays in place against the fixed $R_2$, and before settlement it can gain support only by joining the same-layer ordinary strip to $L$, so any break in between drops it with that segment and the whole low band therefore stays in place. Q.E.D.

**Corollary 4.1 (A fixed window width does not suffice).** Take the interior strip $(\cdot, N, \cdot, C)$ of arbitrary length, the left end $N, C, \cdot, \cdot$, and the right end $P, P, P, C$. The whole half is not manufacturable, yet every proper subinterval occurs in a manufacturable half of the same width: without the left end, replace that end by $N, N, \cdot, \cdot$ and follow item 3; without the right end, replace that end by $N, N, N, C$, and on peeling from the left both the high and the low band reach one common full-height outer pillar through the new right end. Any local forbidden-pattern table of fixed maximum window width, even with condition A and stability added, therefore inevitably misses sufficiently long forbidden shapes.

The boundary of the three-column window is now clear: as long as the width is short enough for a forbidden-pattern table to cover, condition A plus stability plus the three branches of the failure domain form a necessary and sufficient criterion; once the width can grow freely, a state machine that tracks cross-column support and strips of arbitrary length is required, which is the subject of Papers V and VI. Before that, the next paper stays with the hexagon and raises the height to five layers: three columns of width and five layers of height just accommodate a suspended cycle with neither ground nor pins, and the containment $\mathcal{R} \subseteq \mathcal{K}$ that closes at four layers fails there for the first time.

## References and Proof Volume Index

| Module and symbol | Corresponding content in this paper | GitHub source |
|---|---|---|
| `CornerBuilder.supported_half` | Column-by-column peeling and the segment-by-segment reassembly with two-column helpers | [`corners.py` L184–L238](../../../synthesis/corners.py#L184-L238) |
| `CornerBuilder._four_layer_half` | The three construction branches of the failure domain and the rejection by forbidden patterns | [`corners.py` L240–L264](../../../synthesis/corners.py#L240-L264) |
| `CornerBuilder._cut_top_helper` | The outer crystal-topped pillar and the final cut of item 2 | [`corners.py` L266–L275](../../../synthesis/corners.py#L266-L275) |
| `CornerBuilder._cut_lower_pair` | Raising the ordinary pair and dropping it back in item 3 | [`corners.py` L277–L285](../../../synthesis/corners.py#L277-L285) |
| `CornerBuilder._cut_prepared_half` | Swapping in the independent compact pillar and cutting the helper away along the outer edge | [`corners.py` L287–L295](../../../synthesis/corners.py#L287-L295) |
| `Solver6.solve` | The combination of the depth bound with the reverse stack and the reverse pin | [`solver6.py` L48–L109](../../../synthesis/solver6.py#L48-L109) |
| `Solver6.solve` depth bound | The minimum of the four terms of $b_6$ and the columnwise count below crystals | [`solver6.py` L69–L78](../../../synthesis/solver6.py#L69-L78) |

| Scope in this paper | Topic | Full proof volume |
|---|---|---|
| Research question and peeling criterion | Three-column halves, column-by-column peeling, and the criterion for a peeling direction | [03-11 Support and stacking constructions](../../proofs/03-general-construction.md#s03-11) |
| Bidirectional failure domain | Shape of the failure domain, three constructions, and two forbidden patterns | [03-12 Three-column halves and full-shape reverse search](../../proofs/03-general-construction.md#s03-12), [03-03 Three-column release](../../proofs/03-general-construction.md#s03-03), [03-04 Outer scaffolding](../../proofs/03-general-construction.md#s03-04) |
| Full-shape reverse search and the tail-pin bound | Complete reverse search for $b_6$ and the tight one-pin bound at four layers | [03-12 Full-shape decision and orientation support](../../proofs/03-general-construction.md#s03-12), [07-14 Tight four-layer tail-pin bound](../../proofs/07-reductions.md#s07-14-four), [02-16 Target reverse search](../../proofs/02-four-quadrants.md#s02-16) |
| Four-column blind spot and strips | The four-column counterexample, same-layer strips, and the fixed-window limitation | [03-12 Four-column obstruction](../../proofs/03-general-construction.md#s03-12), [03-12 Homogeneous strips and the fixed-window limitation](../../proofs/03-general-construction.md#s03-12-strips) |
