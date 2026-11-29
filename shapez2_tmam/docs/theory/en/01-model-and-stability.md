# TMAM Theory I: Model, Invariants, and Stability Boundaries

**Abstract.** This paper formulates the single-pass settlement $F$ of the Shapez 2 True Make Anything Machine (TMAM), gives an exact finite closure, and provides an $O(m\log m+n)$ settlement algorithm, where $m$ counts occupied cells and $n$ counts quadrants. Pin prefixes below crystals, gaps below crystals, and separators between crystals give column constraints. Direct support from below and strict crystal decrease bound the length of the main spine for crystal-bearing targets. Acyclic inputs and linear inputs up to four columns wide stabilize in one pass. At arbitrary width, every manufacturable full shape of height at most four belongs to the pin-cycle support class, and every true half-cut at height five is stable. The width and height boundary for instability after a true half-cut is five retained columns and a shared height cap of six.

**Keywords:** Shapez 2, True Make Anything Machine (TMAM), single-pass physical settlement, directed support graph, column invariants, cyclic support, linear tail bound

## 1. Formal Operation Model and Single-Pass Physical Settlement

### 1.1 Cell State Space, Bonded Groups, and Basic Manufacturing Operations

Fix an even number of quadrants $n \ge 2$ and a manufacturing height cap $H \ge 2$ shared by all steps. Index the columns (quadrants) by the ring $\mathbb{Z}_n = \{0, 1, \dots, n - 1\}$, writing them as $q_0, q_1, \dots, q_{n-1}$, with $q_{n-1}$ and $q_0$ adjacent within a layer. Use 0-indexed layer coordinates $z \in \{0, 1, \dots, H - 1\}$, with $z = 0$ denoting the ground layer and $z = H - 1$ the highest allowed layer.

**Definition 1.1 (Cell materials and state encoding).** In the structural theory of manufacturability, each cell $(z, q)$ takes one of four material states: a vacancy (written $\cdot$ or `-`), an ordinary shape $N$ (a rigid, bondable piece such as a circle, square, star, or windmill), a pin $P$, or a crystal $C$. A single legal crystal color suffices to trigger all crystal fusion rules. Color differences leave horizontal and vertical crystal bonds intact. A finite map of occupied cells uniquely specifies a nonempty state and stores no history of grouping. Write $\mathcal{R}(n, H)$ for the set of all nonempty states reachable under parameters $(n, H)$ by finitely many legal operations from base materials.

**Definition 1.2 (Maximal adhesive groups, crystal fusion groups, and directed support graph).** For a state $X$, the current occupied cells define two undirected connectivity partitions and one directed support graph:

1. **Maximal adhesive groups.** Join occupied non-pin cells ($\in \{N, C\}$) horizontally when they are adjacent in the ring within a layer ($(z, q)$ and $(z, q \pm 1 \bmod n)$). Join two vertically adjacent cells in a column ($(z, q)$ and $(z + 1, q)$) when both are crystal ($= C$). Each pin cell $P$ forms its own singleton group. The connected components of this undirected graph are the maximal adhesive groups of $X$.
2. **Crystal fusion groups.** Retain the horizontal and vertical adjacency edges above only between crystal cells $C$ and take the connected components. If any crystal in a fusion group shatters across a cut line, upon reaching the height cap under pin pushing, or when it starts falling, the entire group disappears in a chain reaction.
3. **Directed support graph.** Its vertices are all maximal adhesive groups of $X$. Add a directed edge $G \to B$ if some cell $(z, q)$ ($z \ge 1$) in group $G$ has the cell immediately below it $(z - 1, q)$ in another group $B \neq G$. Vertical contacts inside a group contribute no edge. Groups with a ground-layer ($z = 0$) cell are ground-touching.

**Definition 1.3 (Single-pass settling operator $F$ and basic manufacturing operations).** One settlement of the game engine, corresponding to `ShapeLogic` and the `ShapeOperation*` rules, groups newly contacting pieces only at the start of the pass:

1. **Single-pass settlement $F$.** For an arbitrary cell shape, including temporary upper material at $z \ge H + 1$ during stacking, form the maximal adhesive groups and support edges. Peel away all suspended groups that cannot reach a ground-touching group or a nontrivial directed support cycle, and let them start falling. All $C$ in each falling group immediately shatters. Split the remainder into single-layer horizontal $N$ components and independent singleton $P$. These crystal-free blocks keep their columns and fall vertically in order of increasing source layer until they meet the ground ($z = 0$) or a lower stationary cell or settled block in one of their columns. **New horizontal or vertical contacts do not regroup cells during the same pass.** Finally, remove all overheight cells at $z \ge H$ and return the remaining cells.
2. **Base supply ($\mathrm{Base}$).** Place any nonempty crystal-free single layer, containing only $N, P$ and vacancies, on the ground $z = 0$.
3. **Rotation ($\mathrm{Rotate}$) and painting.** Rotation shifts the columns by an integer number of quadrants, $q \mapsto (q + t) \bmod n$. Painting changes only the color tags of ordinary cells in the top layer, leaving their material and positions unchanged.
4. **Half-cut ($\mathrm{Cut}$) and half-shape swap ($\mathrm{Swap}$).** A half-cut splits the ring into two equal halves of $n/2$ consecutive columns. It deletes every crystal fusion group that crosses a cut line or lies on the discarded side, then applies one settlement $F$ to the retained side. A swap applies complementary half-cuts to its two inputs, including their fusion deletion and settlement, then joins the resulting halves at their original layers **without an additional settlement $F$**.
5. **Pin push ($\mathrm{Pin}$).** Given a nonempty input $D$, let $G_0 = \{q \mid D(0, q) \neq \text{empty}\}$ be the set of originally occupied ground-layer columns. Delete every fusion group with a crystal in the original top allowed layer $z = H - 1$ and remove the remaining $N/P$ cells at $z = H - 1$. Lift every surviving cell by one layer ($z \mapsto z + 1$), insert a new pin $P$ at $z = 0$ in every column in $G_0$, then perform one settlement $F$.
6. **Crystallization ($\mathrm{Crystal}$).** Let $h_{\max}$ be the highest occupied layer of the current shape. Replace every vacancy and pin $P$ within that height ($0 \le z \le h_{\max}$) with crystal $C$ of the specified color.
7. **Stacking ($\mathrm{Stack}$).** Given lower material $D$ and upper material $U$, lift $U$ by $H + 1$ layers ($z \mapsto z + H + 1$). This places the original ground layer of $U$ at $z = H + 1$, with an empty layer $z = H$ between it and the lower material at $z \le H - 1$. The initial grouping then separates the inputs entirely and allows no vertical crystal bond between them. Merge their cells and apply one settlement $F$, including final height truncation at $z \ge H$.

Each operation thus groups only its input cells and returns only cell positions. In general $F$ is non-idempotent, so $F(F(X)) \neq F(X)$ can occur. The required stack lift is $H + 1$. To see the effect of a lift of $H$, take $H = 2$, lower material consisting of a bottom-to-top `N C` two-cell column at $q_0$, and upper material containing horizontal neighbors `C N` in columns $q_0, q_1$ at $z = 0$. With $z \mapsto z + H + 1$ leaving the empty layer $z = 2$, the upper crystal shatters as the upper material starts falling, and the ordinary cell at $q_1$ falls to the ground and survives. With $z \mapsto z + H$, the two crystals instead bond directly at $(1, q_0)$ and $(2, q_0)$, fixing the upper ordinary cell above the height cap, where truncation removes it.

**Definition 1.4 (Stability and support classes $\mathcal{K}, \mathcal{G}$).** A state $X$ is **stable** if one settlement leaves its cells unchanged, that is, $F(X) = X$. A state $X$ belongs to the **grounded support class $\mathcal{G}$** if every maximal adhesive group can follow directed support edges to a ground-touching group. A state $X$ belongs to the **pin-cycle support class $\mathcal{K}$** if every maximal adhesive group can follow support edges to a ground-touching group or to a directed support cycle containing at least one pin vertex. We have $\mathcal{G} \subseteq \mathcal{K}$, and every shape in $\mathcal{K}$ is stable. Section 2 shows that the converse fails for $n \ge 6$.

### 1.2 A Linearithmic Algorithm for Single-Pass Settlement and Reachability Closure

Let $m$ be the number of occupied input cells and $n$ the number of quadrants. Direct scans to find the least unvisited cell, successive full fixed-point filters, and scans of all lower obstacles for every falling block give a worst-case time of $O(m^2 + m n)$ for one settlement. The next four propositions give deterministic algorithms equivalent cell by cell to Definitions 1.2–1.4. One settlement takes $O(m \log m + n)$ with a dense array of column tops. For fixed $n$, or with a sparse index over the at most $m$ occupied columns, this simplifies to $O(m \log m)$. Producing a dense output matrix adds the product of the actual output height and $n$.

**Proposition 1.1 (Ordered single-pass grouping).** Sort all $m$ occupied cells lexicographically by $(z, q)$. Scan in order, skipping visited cells, and use breadth-first or depth-first search from each unvisited cell, following its at most $4$ legal bond neighbors: horizontal non-pin neighbors and vertical crystal neighbors. This gives the same partition and representative order as repeatedly taking the least remaining cell. The total time is $O(m \log m)$, with a graph traversal of $O(m)$ after sorting. In particular, the crystal-free moving blocks after splitting are already ordered by source layer and then by lowest column index.

**Proposition 1.2 (Greatest stationary set by reverse support peeling).** For each vertex of the directed group support graph $(V, E)$, count its distinct direct supports still in the candidate set and maintain reverse adjacency. Initialize the queue with non-ground-touching groups whose support count is $0$. When peeling a group from the queue, decrement its reverse dependents' support counts by $1$. Enqueue a non-ground-touching dependent the first time its count reaches zero. Ground-touching groups always remain. When the queue empties, the remaining groups are exactly the greatest stationary fixed point of Definition 1.3. Peeling takes $O(|V| + |E|) = O(m)$.

**Proof.** The greatest-fixed-point property follows in two steps.

1. A peeled group touches no ground and has no supporting group in the remaining set. It belongs to no subset satisfying the stationary support equation, so peeling preserves the greatest fixed point.
2. When the queue is empty, each remaining group touches the ground or has at least one support in the remaining set. The remaining set is itself stationary and, by step 1, is the greatest fixed point obtained by successive full scans.

Each group on a directed support cycle, including a suspended pin-free cycle, starts with count at least $1$ and survives. Groups standing directly or indirectly on a cycle also survive. If the ground seed set is empty, treating every group as non-ground-touching, the same queue algorithm gives the stationary set of the lifted upper material in $\mathrm{Stack}$. Q.E.D.

**Proposition 1.3 (Landing heights by scanning fixed obstacles in source-layer order).** Sort stationary cells by increasing layer $z$ and maintain the effective obstacle top $h[0 \dots n-1]$ of each column, initially $-1$. Process moving blocks in strictly increasing source layer $s$. Before processing all blocks from $s$, incorporate just the stationary cells strictly below $s$ into the column tops ($h[q] \leftarrow \max(h[q], z_{\text{fixed}})$). A moving block occupying columns $J$ lands at $z' = 1 + \max_{q \in J} h[q]$. Update the column tops for $q \in J$ to $z'$. After processing all blocks, truncate the cells at $z \ge H$. The scan costs $O(m + n)$ after sorting, or $O(m)$ with sparse storage for occupied columns and default $-1$. The total settlement takes $O(m \log m + n)$ and gives the same landing positions as scanning every lower obstacle for every block.

**Proof.** Stationary cells above the source layer $s$ do not block a fall from $s$, so their heights enter $h[q]$ only when the scan reaches them. Before processing any moving block from source layer $s$, $h[q]$ is the highest layer in column $q$ among stationary cells of original height $< s$ and settled moving blocks of source height $< s$. Earlier blocks originate strictly below $s$ and gravity only moves them downward, so their landing heights are strictly below $s$. Different crystal-free moving blocks from layer $s$ occupy disjoint columns and can be processed in any order. Stationary upper-material cells at $z \ge H + 1$ also block falls once incorporated into the scan and remain until final height truncation, as in the physical operation. Q.E.D.

**Proposition 1.4 (Least $\mathcal{K}/\mathcal{G}$ reachability closures and a crystal-free shortcut).** First verify that each pin $P$ lies at $z = 0$ or has an occupied cell immediately below. One directed breadth-first traversal then obtains the reachable cells for $\mathcal{K}$, seeded by ground cells and all pins, and for $\mathcal{G}$, seeded by ground cells alone, in $O(m)$ time. There are three kinds of propagation edges: (i) from an occupied cell upwards to its immediate neighbor in the column, which may be $P$, (ii) bidirectional edges between ring neighbors in the same layer, both non-$P$, and (iii) downward crystal-to-crystal edges between vertically adjacent cells. If the surviving cells after fusion deletion contain no $C$, the stationary set without ground seeds is empty. With ground seeds, peeling can be skipped and all single-layer blocks passed directly to the source-layer scan in Proposition 1.3, with the same cell-level result.

**Proof.** The three propagation edges implement within-group bonds and the reverse of intergroup downward support in Definition 1.4. Forward propagation from the seed set excludes suspended pin-free cycles without a seed. This is dual to the greatest fixed point of Proposition 1.2, which retains such cycles. With no surviving $C$, every group is a single-layer block and support edges strictly decrease layer height. Without ground seeds, all groups fall. With ground seeds, induct on the source layer. Every originally stationary group has support from an originally stationary group below or from the ground and thus lands at its original layer in the scan. The outputs agree cell by cell. Q.E.D.

## 2. Non-Idempotent Settlement, Suspended Cycles in Wide Half-Shapes, and Parametric Counterexamples

Manufacturable four-quadrant shapes at any height belong to support class $\mathcal{K}$, by Theorem 7.5. With six quadrants, manufacturing already yields stable half-shapes with pin-free cycles and single-pass outputs that become unstable upon regrouping.

### 2.1 Eight-Quadrant, Eight-Layer Construction: Stable Shapes Outside $\mathcal{K}$ and Legal Unstable Outputs

Use even parameters $n = 8, H = 8$ (layers $z \in \{0, \dots, 7\}$), with single-quadrant rotations, arbitrary crystal-free single-layer supplies, and one legal crystal color.

#### Preparing Independent Columns and Combining Them into $D$

First manufacture the eight isolated $N/C$ columns in the table, each continuously occupied from the ground. Each string is written bottom to top, in order $z = 0, 1, \dots$.

| Column | Occupied cells, bottom to top | Column | Occupied cells, bottom to top |
|---|---|---|---|
| $q_0$ | `C N C C C` | $q_4$ | `C N C C C` |
| $q_1$ | `C` | $q_5$ | `C` |
| $q_2$ | `C C` | $q_6$ | `C C C C C C C C` |
| $q_3$ | `C` | $q_7$ | `C` |

Make each column by layerwise crystallization with ordinary auxiliary columns, then extract it by half-cut, with crystals on at most one side of each cut line so that the target crystals survive. Pair adjacent columns by swaps to make two-column pieces, then four-column halves, then the full shape. Each cut line lies in the vacant space outside the current piece and preserves internal crystal bonds. The eight $C$ cells at $z = 0$ form a full ring. The crystal at $z = 1$ in $q_2$ and the crystal tower in $q_6$ reaching $z = 7$ form part of the same auxiliary fusion group. The crystals in $q_0, q_4$ at $z = 2, 3, 4$ are separated by their respective $N$ at $z = 1$ and lie outside that auxiliary group.

Next perform three successive base-layer stacks. (1) Stack an ordinary three-cell block on $q_1, q_2, q_3$. The highest column top in the interval is $z = 1$ in $q_2$, so the block stops at $z = 2$ and connects the crystal columns $q_0$ and $q_4$ horizontally. (2) Stack a singleton $N$ in $q_2$. It stops at $z = 3$ and remains separate from both crystal columns, with a column between it and each of them. (3) Stack an ordinary two-cell block on $q_2, q_3$. It stops at $z = 4$ and joins crystal column $q_4$. The resulting preparation shape $D$ has this cell matrix:

```text
 z   q0 q1 q2 q3 q4 q5 q6 q7
 7    .  .  .  .  .  .  C  .
 6    .  .  .  .  .  .  C  .
 5    .  .  .  .  .  .  C  .
 4    C  .  N  N  C  .  C  .
 3    C  .  N  .  C  .  C  .
 2    C  N  N  N  C  .  C  .
 1    N  .  C  .  N  .  C  .
 0    C  C  C  C  C  C  C  C
```

In $D$, frame group $G$ contains the crystals at $z = 2, 3, 4$ in $q_0, q_4$, the three-cell ordinary bridge at $z = 2$, and the ordinary cap on $q_2, q_3$ at $z = 4$. The ordinary cell $q_2$ at $z = 3$ forms inner group $B$. Group $G$ is blocked by $B$ at $(4, q_2)$, and $B$ is blocked at $(3, q_2)$ by the $(2, q_2)$ cell of $G$, forming a two-vertex interlocking support cycle.

#### Breaking the Auxiliary Fusion Group by Pin Push to Obtain Stable $S$ Outside $\mathcal{K}$

Apply one $\mathrm{Pin}$ to $D$. The original top crystal $(7, q_6)$ shatters and deletes the entire bottom and right auxiliary fusion group: all eight $C$ at $z = 0$, the $C$ at $(1, q_2)$, and the whole tower in $q_6$. All eight columns were occupied at original $z = 0$, so eight ground pins $P$ are inserted at $z = 0$. The ordinary cells originally at $(1, q_0), (1, q_4)$ lift to $z = 2$ and fall back onto the ground pins at $z = 1$. Interlocking groups $G$ and $B$ lift by one layer to $z = 3, 4, 5$ and continue to support one another. The output $S$ is:

```text
 z   q0 q1 q2 q3 q4 q5 q6 q7
 5    C  .  N  N  C  .  .  .
 4    C  .  N  .  C  .  .  .
 3    C  N  N  N  C  .  .  .
 2    .  .  .  .  .  .  .  .
 1    N  .  .  .  N  .  .  .
 0    P  P  P  P  P  P  P  P
```

In $S$, the two-vertex cycle formed by $G$ and $B$ is suspended above empty layer $z = 2$ and has no pin and no path to the ground, so $S \in \mathcal{R}(8, 8) \setminus \mathcal{K}$ and $F(S) = S$. The construction uses the eight-layer preparation tower $D$. Its output $S$ has six layers, while the assertion $S \in \mathcal{R}(8, 6)$ requires a construction under the six-layer cap.

#### Further Stacking Gives Unstable Output $T$ and Irreducible Stack Output $V$

Stack one ordinary base cell at $q_1$ onto $S$. The column top at $q_1$ is $z = 3$, so the new cell lands at $(4, q_1)$. Groups $G$ and $B$ remain separate and support one another throughout this settlement. After landing, the new cell touches the crystal at $(4, q_0)$ and inner group $B$ at $(4, q_2)$ horizontally. Definition 1.3 postpones regrouping, so all crystals survive and the actual output $T$ is:

```text
 z   q0 q1 q2 q3 q4 q5 q6 q7
 5    C  .  N  N  C  .  .  .
 4    C  N  N  .  C  .  .  .
 3    C  N  N  N  C  .  .  .
 2    .  .  .  .  .  .  .  .
 1    N  .  .  .  N  .  .  .
 0    P  P  P  P  P  P  P  P
```

**Theorem 2.1 (Non-idempotent settlement and irreducibility to base-block stacking).** Under parameters $(n, H) = (8, 8)$:

1. The legal output $T \in \mathcal{R}(8, 8)$ above satisfies $F(T) \neq T$: a legal machine output can be unstable. For example, stack an unrelated ordinary singleton at $q_7$ onto $T$. Regrouping at the input merges $G, B$ with $(4, q_1)$ into one suspended group. The whole group falls and its crystals shatter because $z = 2$ is empty.
2. With the same lower material $S$ and a two-layer ordinary column $U$ at $q_1$ prepared by two base stacks, one $\mathrm{Stack}(S, U)$ makes both cells land at $(4, q_1)$ and $(5, q_1)$ while preserving the frame, yielding the legal output $V \in \mathcal{R}(8, 8)$. No route from the same $S$ reaches $V$ by stacking single-layer base blocks only.

**Proof.** The bonding and merging of $T$ prove part 1 directly. For part 2, suppose a sequence of single-layer base stacks leads from $S$ to $V$. Pure stacking preserves settled $N/P$ cells below the height cap and leaves columns unchanged, so the cells added and retained at each step must belong to $V \setminus S = \{(4, q_1), (5, q_1)\}$. A base layer contains at most one cell at $q_1$. The first effective stack must therefore place a singleton $N$ in $q_1$, landing at $(4, q_1)$ and producing exactly $T$. The next stack regroups using $T$, and the frame falls and shatters its crystals immediately. Pure stacking cannot replace those crystals, a contradiction. Q.E.D.

### 2.2 Suspended Pin-Free Cycle Family $H_k$ and Unstable Full-Shape Family $V_k$ at General Even Width

The phenomenon extends from the eight-quadrant, eight-layer example to all even widths in $n \ge 6, H \ge 5$.

**Theorem 2.2 (Wide families of half-shapes outside $\mathcal{K}$ and unstable full shapes).** With single-quadrant rotation, equal half-cut, arbitrary crystal-free base layers, and the standard local physics, for every even $n = 2k \ge 6$ (that is, $k \ge 3$) and height cap $H \ge 5$ there exist:

$$
H_k \in \mathcal{R}(n, H) \setminus \mathcal{K} \quad (\text{stable half-shape}), \qquad V_k \in \mathcal{R}(n, H) \quad (F(V_k) \neq V_k,\ \text{unstable full shape}).
$$

**Construction and Proof.** The target half-shape $H_k$ occupies only $k$ consecutive columns $\{q_0, \dots, q_{k-1}\}$ and leaves the other $k$ columns empty. Its 0-indexed layers $z \in \{0, \dots, 4\}$ are as follows:

| 0-indexed layer $z$ | $q_0$ | $q_1 \sim q_{k-2}$ | $q_{k-1}$ |
|---|---|---|---|
| $4$ | $C$ | all $N$ | $N$ |
| $3$ | $C$ | all empty | $N$ |
| $2$ | $C$ | all $N$ | $N$ |
| $1$ | empty | all empty | empty |
| $0$ | $N$ | all empty | empty |

In $H_k$, the three crystals at $q_0$ and the horizontal ordinary caps at $z = 2, 4$ form outer group $G$. The singleton ordinary piece at $(3, q_{k-1})$ forms inner group $B$. Since $k \ge 3$, $q_{k-1}$ and $q_0$ are nonadjacent and $B$ stays separate from $G$. The top cap of $G$ is blocked by $B$, which is blocked in turn when $B$ rests on the bottom cap of $G$. This forms a suspended pin-free two-vertex cycle, so $H_k$ is stable with $H_k \notin \mathcal{K}$. The following four steps manufacture $H_k$ and $V_k$ under height cap $5 \le H$.

1. **Make and release a three-column piece.** Manufacture independently the continuous ground-touching columns $q_0$ (`C N C C C`), $q_1$ (`C`), and $q_{2k-1}$ (`N P N N N`). Two halves of length $k$ can intersect only at the target column, as with $\{q_0, \dots, q_{k-1}\}$ and $\{q_{k+1}, \dots, q_{2k-1}, q_0\}$, so crystallize with crystal-free auxiliary columns and cut out the result. The three adjacent columns $\{q_{2k-1}, q_0, q_1\}$ have width $3 \le k$, allowing swaps with cut lines outside each retained column. Next half-cut to retain $\{q_{k+1}, \dots, q_{2k-1}, q_0\}$. Removing crystal $(0, q_1)$ triggers fusion deletion of crystal $(0, q_0)$. The $N$ at $(1, q_0)$ falls to ground at $(0, q_0)$, and the three crystals in $q_0$ at $z = 2, 3, 4$ remain on the auxiliary column $q_{2k-1}$ via same-layer neighbors such as $(4, q_{2k-1})$. This gives the stable auxiliary half-shape $A$ occupying only $q_0$ (`N - C C C`) and $q_{2k-1}$ (`N P N N N`).
2. **Make complementary ordinary scaffold $B_{\text{scaf}}$.** On complementary half $\{q_1, \dots, q_k\}$, stack these base layers in order: a double layer of $N$ at $q_k$ (occupying $z = 0, 1$), a continuous strip of $N$ on $q_1 \sim q_k$ (landing at $z = 2$), a singleton $N$ in $q_{k-1}$ (landing at $z = 3$), and a continuous strip of $N$ on $q_1 \sim q_{k-1}$ (landing at $z = 4$).
3. **Join and cut the two scaffolds away to obtain $H_k$.** Rotate $A$ and $B_{\text{scaf}}$ into complementary halves and join by $\mathrm{Swap}$. The outer group and inner block already interlock, and $q_k, q_{2k-1}$ still supports the outer group. Half-cut to retain $\{q_0, \dots, q_{k-1}\}$. The discarded side $\{q_k, \dots, q_{2k-1}\}$ contains no crystals, so the operation triggers no fusion deletion. The interlocking groups stay at their layers, giving exactly $H_k$. Every occupied column in $H_k$ has its top at $z = 4$, so by Section 4's tests for ground support and potential bonding, $H_k$ lies outside $\mathcal{K}$ and belongs to the safe addition class $\mathcal{K}_{\mathrm{add}}$.
4. **Join two copies of $H_k$ to obtain unstable shape $V_k$.** Manufacture two copies of $H_k$ independently, rotate the second by $k$ columns onto complementary half $\{q_k, \dots, q_{2k-1}\}$, and apply $\mathrm{Swap}$. The preliminary cuts remove only vacancies, and joining applies no further gravity. The legal output $V_k$ fills the ring at both layers $z = 2, 4$, merging the outer frames across the cut lines. Cell $(3, q_{k-1})$ also contacts crystal $(3, q_k)$, and $(3, q_{2k-1})$ contacts crystal $(3, q_0)$, merging all cells at $z = 2, 3, 4$ into one suspended group. The layer $z = 1$ immediately below is empty, so the whole group falls and shatters at the next settlement, giving $F(V_k) \neq V_k$. Q.E.D.

Setting $k = 3$ gives a concrete six-quadrant, five-layer (`6q5l`) counterexample. Four quadrants with five layers ($k = 2$) fall outside $k \ge 3$, and their closure $\mathcal{R}(4, 5) \subseteq \mathcal{K}$ remains valid.

### 2.3 Assumptions That Fail at General Parameters and Completeness of the Exact Finite Closure

Theorems 2.1 and 2.2 rule out four standing assumptions for a general even-parameter theory: (i) all manufacturable shapes are stable, (ii) every output can be replaced without loss by its stable limit under repeated gravity, (iii) support class $\mathcal{K}$ contains all manufacturable shapes at all parameters, and (iv) stacking complex upper material is always equivalent to a sequence of single-layer base stacks. The raw state space at fixed $(n, H)$ is finite, and the following exact finite closure gives completeness.

**Theorem 2.3 (Completeness of the exact finite closure at fixed even parameters).** For fixed even $n \ge 2$ and height cap $H \ge 2$, there are at most $4^{n H} - 1$ nonempty four-material cell encodings. Seed $\mathcal{S}_0$ with all crystal-free base layers. Each round retains the exact raw outputs of rotation, painting, half-cut, swap, pin push, crystallization, and two-input stacking, with upper material lifted by $z \mapsto z + H + 1$ into $z \ge H + 1$, truncation at $z \ge H$ after one settlement, and no further stabilization. Record acyclic manufacturing trees using outputs only from earlier rounds. The sequence of sets is increasing, reaches a fixed point $\mathcal{S}^*$ in finitely many rounds, and satisfies $\mathcal{S}^* = \mathcal{R}(n, H)$.

**Proof.** Finiteness guarantees termination. Every step follows the single-pass semantics of Definition 1.3 and uses an acyclic manufacturing tree, giving $\mathcal{S}^* \subseteq \mathcal{R}(n, H)$ (soundness). Induction on subtree height shows that each legal finite manufacturing tree appears by the corresponding round, giving $\mathcal{R}(n, H) \subseteq \mathcal{S}^*$ (completeness). Q.E.D.

Theorem 2.3 gives decidability and a complete fallback benchmark. Subsequent papers address the Cartesian-product cost of two-input operations, higher layers at four quadrants, bounds for fixed-width cascade rounds, and lower bounds on the number of forced operations.

## 3. Universal Column Invariants and Inverse Position Constraints for Pin Push

Even without whole-shape stability or $\mathcal{K}$, induction on the history of surviving crystals within a column establishes two universal column invariants for all $(n, H)$, namely $\mathcal{Q}$ and $\mathcal{J}$.

### 3.1 Monotonicity and Order Preservation Within a Column

**Lemma 3.1 (Evolution within a column).** The basic operations in Definition 1.3 obey six local rules.

1. $\mathrm{Rotate}$ permutes columns as a whole. $\mathrm{Cut}$ retains or discards whole columns. $\mathrm{Swap}$ cuts and joins at the original columns, without interleaving layers from two inputs in the same column.
2. Gravity moves cells straight down their original columns. Two surviving cells in the same column cannot pass one another, and cells temporarily in the same bonded group preserve their relative vertical order.
3. Ordinary cells $N$ and pins $P$ survive falls and crystal shattering. If a higher crystal $C$ survives in a column, the lower $N/P$ cells in that column also survive height truncation ($z \ge H$).
4. Every crystal $C$ retained in the output stayed fixed under gravity. $\mathrm{Pin}$ increases its layer by exactly $1$. Other operations leave its layer unchanged.
5. $\mathrm{Crystal}$ fills all vacancies and pins up to the current top layer with $C$, so the output has no vacancies or pins below its highest crystal.
6. In $\mathrm{Stack}(D, U)$, crystals in upper material $U$ cannot survive. If they fall, they shatter. Otherwise, they lie at $z \ge H + 1$ and are removed by truncation at $z \ge H$. A retained crystal in lower material $D$ stays fixed, and upper cells falling from $z \ge H + 1$ cannot pass it to enter the same column below it.

### 3.2 The Grounded Pin Prefix Invariant $\mathcal{Q}$

**Definition 3.1 (Grounded pin prefix and property $\mathcal{Q}$).** The $r$ consecutive pins in column $q$ starting at $z = 0$, with $r \ge 0$, all layers $0 \le z < r$ occupied by $P$, and layer $z = r$ out of bounds or non-$P$, form its **grounded pin prefix**. A shape satisfies **column invariant $\mathcal{Q}$** if each pin below a crystal in its column belongs to that prefix. Equivalently, all pins below the highest crystal in a column form a continuous prefix from $z = 0$, without gaps or any $N$ or $C$ below them.

**Theorem 3.2 (Universal column invariant $\mathcal{Q}$).** For every even $n \ge 2$ and $H \ge 2$, all manufacturable shapes satisfy $\mathcal{Q}$, that is, $\mathcal{R}(n, H) \subseteq \mathcal{Q}$. This holds for full shapes and half-shapes, including unstable ones.

**Proof.** Induct on the manufacturing tree.

- **Base supply and crystallization.** A base layer contains no crystals, and a crystallization output contains no pins. Both satisfy $\mathcal{Q}$.
- **Rotation, painting, half-cut, and swap.** Rotation and painting preserve $\mathcal{Q}$. A retained column keeps its whole grounded pin prefix. The prefix has direct support up from $z = 0$, so it neither falls nor disappears during crystal shattering. Pins above retained crystals cannot fall past them, so the retained columns still satisfy $\mathcal{Q}$.
- **Stacking.** Retained crystals come from the lower material and remain fixed. By Lemma 3.1(6), neither new upper pins nor old lower-material pins above a retained crystal can pass it. Pins originally below it belong to a grounded prefix by induction and stay in place. Thus $\mathcal{Q}$ holds.
- **Pin push.** Lift the retained portion by one layer. If the original prefix is nonempty ($r \ge 1$), original $z = 0$ is occupied and the new ground pin extends the prefix to length $r + 1$. If the prefix is empty ($r = 0$) and original $z = 0$ is occupied, the new ground pin forms a prefix of length $1$. An empty original $z = 0$ gives no new pin. The only pins below a surviving crystal are old prefix pins and new ground pins, since other pins cannot pass it. Thus $\mathcal{Q}$ holds. Q.E.D.

**Counterexample 3.1 (A nonmanufacturable column satisfying $\mathcal{K}$ and violating $\mathcal{Q}$).** In the four-quadrant shape `cr------:P-------:cr------`, column $q_0$ reads `C P C` from bottom to top. It has continuous support to the ground, belongs to $\mathcal{G} \subseteq \mathcal{K}$, and is stable. Its middle pin has a crystal above and a crystal below, so it lies outside the grounded prefix and violates $\mathcal{Q}$. Together with the four-quadrant, five-layer inclusion $\mathcal{R}(4, 5) \subseteq \mathcal{K}$, this gives $\mathcal{R}(4, 5) \subsetneq \mathcal{K}$.

### 3.3 The Ordinary Cell Invariant for Gaps Below Crystals $\mathcal{J}$

**Definition 3.2 (Ordinary cell below a crystal gap $\mathcal{J}$).** A shape satisfies **column invariant $\mathcal{J}$** if for every crystal $C$ in column $q$ and layer $z \ge 1$ with a vacant cell immediately below ($(z - 1, q)$), the first occupied cell down column $q$ from $z - 1$ exists and is ordinary $N$. The possibilities of $P$, $C$, or a column empty down to $z = 0$ are excluded.

**Theorem 3.3 (Universal column invariant $\mathcal{J}$).** For every even $n \ge 2$ and $H \ge 2$, all manufacturable shapes satisfy $\mathcal{J}$, so $\mathcal{R}(n, H) \subseteq \mathcal{Q} \cap \mathcal{J}$.

**Proof.** Induct on the manufacturing tree again. Base layers and crystallization have no gap below crystals. Rotation, painting, and swap joining preserve the vertical order in each column. For a crystal surviving a half-cut, pin push, or stack, examine the cell originally just below it before gravity, or before lifting and pin insertion for $\mathrm{Pin}$.

1. **Crystal $C$ below.** The two crystals belong to the same bonded group and fusion group. A cut, top contact, or fall shatters both together. When the upper crystal survives, the lower one survives and stays adjacent.
2. **Ordinary cell $N$ below.** By Lemma 3.1(3) the ordinary cell survives. It cannot fall through lower retained cells, so it remains the nearest occupied cell below the retained crystal. The original gap of $0$ may increase, with $\mathcal{J}$ still satisfied.
3. **Pin $P$ below.** Theorem 3.2 (invariant $\mathcal{Q}$) places the pin at the top of a grounded prefix. Half-cut and stack leave the prefix fixed. Pin push lifts it one layer and inserts a pin at $z = 0$, keeping a pin immediately below the crystal.
4. **An existing gap below.** By induction the nearest occupied cell below the gap is an ordinary cell $N$. This $N$ survives and retains its relative order, while upper material cannot pass the crystal to enter the gap. It remains the nearest occupied cell below.
5. **Crystal originally at ground $z = 0$.** It stays at $z = 0$ under half-cut and stacking. Pin push raises it to $z = 1$ and inserts a ground pin at $(0, q)$, so there is no gap. Q.E.D.

**Corollary 3.4 (Lowest material in a nonempty column with an empty ground cell).** For $X \in \mathcal{R}(n, H)$, if column $q$ is nonempty and its ground cell $(0, q)$ is vacant, its lowest occupied cell is ordinary $N$.

**Proof.** A lowest occupied crystal $C$ at $z \ge 1$ would have nothing below it and violate Theorem 3.3 (invariant $\mathcal{J}$). A lowest occupied pin $P$ is a singleton group, so at the end of settlement it must have a blocking cell immediately below at $(z - 1, q)$. Truncation at $z \ge H$ keeps lower support of retained cells, rotation and joining preserve it, and crystallization eliminates all pins. Thus the lowest occupied cell cannot be $P$ and must be $N$. Q.E.D.

**Counterexample 3.2 (A half-shape satisfying $\mathcal{K} \cap \mathcal{Q}$ and violating $\mathcal{J}$).** In four-quadrant shape `crCu----:--Cu----:crCu----`, the continuous ordinary column $q_1$ gives support to the ground and hence $\mathcal{G} \subseteq \mathcal{K}$. There are no pins, so $\mathcal{Q}$ holds. The closest occupied cell below the top crystal in $q_0$ across the empty middle layer is crystal, whereas $\mathcal{J}$ requires $N$. The shape is nonmanufacturable.

### 3.4 Universal Inverse Position Constraints for Pin Push

**Proposition 3.5 (Predecessor positions and the ground-pin equality).** Let $D \in \mathcal{R}(n, H)$ be nonempty and $T = \mathrm{Pin}(D)$. The following two exact constraints hold even when $D$ is unstable or top contact shatters crystals.

1. **Unique predecessor of each surviving crystal.** Each crystal of $T$ at layer $z$, necessarily $z \ge 1$, comes from layer $z - 1$ of the same column of $D$. The ground layer $z = 0$ of $T$ contains no crystals.
2. **Ground pins record original ground occupancy exactly.** The ground-layer pin columns of $T$ are exactly the occupied ground-layer columns of $D$:

$$
\{q \in \mathbb{Z}_n \mid T(0, q) = P\} = \{q \in \mathbb{Z}_n \mid D(0, q) \neq \text{empty}\},
$$

and ordinary ground cells in $T$ can occur only in columns with $D(0, q) = \text{empty}$.

**Proof.** Part 1 follows from Lemma 3.1(4): a falling crystal shatters, so none can rise and fall back. In part 2, the inclusion $\supseteq$ follows from the insertion rule in Definition 1.3(5) and permanence of ground pins. For the converse, take a column of $D$ with $D(0, q) = \text{empty}$ and suppose an old pin of $D$ falls to ground $z = 0$ after $\mathrm{Pin}(D)$. It occupied layer $z \ge 1$ of $D$, so the column of $D$ has an empty ground cell and is nonempty. By Corollary 3.4, the lowest occupied cell of $D$ in the column is ordinary $N$ strictly below the old pin. If the old pin survives truncation (original $z < H - 1$), that lower $N$ survives as well and stays below it throughout the fall. The pin cannot reach $z = 0$. Q.E.D.

### 3.5 Gaps Between Crystals in One Column

**Lemma 3.6 (Intercrystal separators).** If there is a vacancy between successive surviving crystals in a column, their interval contains at least two ordinary cells $N$, and the cell immediately above the lower crystal is occupied.

**Proof.** Trace the crystals through the manufacturing tree. They share a column, and upper-material crystals do not survive stacks, so both trace back along the same input branch to their latest shared crystallization. The interval was full at that point. Ordinary cells cannot pass the lower crystal, be truncated, or be cut while retaining both endpoints. Upper material cannot pass the higher crystal. The first vacancy therefore requires deletion of an interior crystal. Before deletion, at least one $N$ separates the deleted crystal run from each endpoint. A continuous crystal connection to either endpoint would delete that endpoint by fusion deletion or falling, and $\mathcal{Q}$ excludes pins. These two ordinary cells stay between the endpoints. If $N$ lies just above the lower crystal, the lower crystal blocks it. If $C$ lies there, it survives with the lower crystal. Thus the cell is always occupied. Q.E.D.

## 4. Grounded Barrier Equivalence on the Quadrant Ring

To determine when a half-shape outside $\mathcal{K}$, such as $H_k$, still permits arbitrary later stacks to be rewritten safely as base-layer sequences, the fourth proof volume defines the safe addition class $\mathcal{K}_{\mathrm{add}}$ using ground support and potential bonding. Partition old groups into grounded groups $G_0$ and other groups $Q$. Let $h(q)$ be the column tops and $E = \{(z, q) \mid h(q) < z < H\}$ the allowed region for additions. The allowed cells with a same-layer ring neighbor of material $N/C$ in $G_0$ form the **ground-adjacent region $X \subseteq E$**. From the $E$ cells immediately above the column tops of $Q$, propagate upward and horizontally within $E$ to obtain the dangerous region $R$. This section proves that the refined test $\mathcal{K}_X$, using $X$ as a horizontal barrier, is equivalent to $\mathcal{K}_{\mathrm{add}}$.

### 4.1 The Ground-Adjacent Barrier and Refined Propagation $R_X$

**Definition 4.1 (Refined dangerous propagation $R_X$ and analysis grids $V, V_X$).** An ordinary cell $N$ in $X$ immediately bonds to adjacent $G_0$ in its layer and becomes grounded. A pin $P$ in $X$ allows vertical support upward without horizontal bonding. Define $R_X \subseteq R$ as follows.

1. **Seeds.** Use the cells of $E$ immediately above the column tops of groups in $Q$.
2. **Vertical propagation.** Always allow propagation upward from $(z, q)$ to $(z + 1, q) \in E$ in the same column, including through continuous pin support at $X$.
3. **Horizontal propagation.** Allow a step between adjacent cells in the same layer only when both belong to $E \setminus X$.

Construct two analysis grids. Grid $V$ retains old $Q$ and fills $R \setminus X$ with $N$. Grid $V_X$ retains old $Q$ and fills $R_X \setminus X$ with $N$. Let $\lambda$ and $\lambda_X$ be their respective partitions of the old $Q$ groups under bonding. Since $R_X \subseteq R$, $\lambda_X$ can only refine $\lambda$.

### 4.2 Interval Endpoint Restriction and Preservation of Reachable Columns

**Lemma 4.1 (Interval endpoints for ground-adjacent cells).** Fix layer $z$ and let $E_z = \{q \in \mathbb{Z}_n \mid h(q) < z\}$ be its allowed cross-section. On the ring $\mathbb{Z}_n$, $E_z$ either fills the ring or splits into pairwise nonadjacent consecutive intervals. The section $X_z = X \cap (\{z\} \times \mathbb{Z}_n)$ is empty in the full-ring case and otherwise lies only at the interval endpoints of $E_z$. Thus the $N$ filling an interval of $E_z$ with an endpoint in $X_z$ can touch at most one old group of $Q$.

**Proof.** If $q \in X_z$, some same-layer neighbor $r = q \pm 1 \bmod n$ contains an $N/C$ cell of old $G_0$ at layer $z$. Thus $h(r) \ge z$ and $r \notin E_z$, making $q$ an endpoint of its $E_z$ interval. In a non-full-ring interval $[a, b] \subseteq E_z$, filling with horizontal $N$ adds no vertical bond between $N$ and old $C$ above or below. The new $N$ can contact old cells only at the outside neighbors $a - 1$ and $b + 1$. If one endpoint is in $X_z$, say $a \in X_z$, the outside neighbor $(z, a - 1)$ belongs to $G_0$ and has been removed from the analysis grid. Then the new $N$ can reach at most one old $Q$ group, via the other outside neighbor $(z, b + 1)$. It cannot bridge different old $Q$ groups. Q.E.D.

**Lemma 4.2 (Representatives in $R_X$ for previously reachable intervals).** At each layer $z$, if original propagation $R$ reaches a consecutive interval $I$ of $E_z$, refined propagation $R_X$ reaches at least one column in $I$. If $I \cap X_z = \varnothing$, $R_X$ covers the entire interval $I$.

**Proof.** Induct on layer $z$. Since propagation $R$ allows all horizontal edges within each $E_z$ interval, $I$ is entirely reachable under $R$. The two ways for $I$ to become reachable at $z$ are (i) a seed at layer $z$ inside $I$, also belonging to $R_X$ by definition, and (ii) vertical arrival at some $q \in I$ from $(z - 1, q) \in R$ below. By $h(q) < z - 1 \implies h(q) < z$, the allowed region expands monotonically upwards. The $E_{z-1}$ interval $I'$ containing $(z - 1, q)$ is contained in $I$. By induction, some column $q' \in I' \subseteq I$ in $I'$ is in $R_X$ at layer $z - 1$. Since $R_X$ allows all upward steps in a column, including through $X$, we have $(z, q') \in R_X$. If $I \cap X_z = \varnothing$, no horizontal edge of $I$ is removed in $R_X$, so the representative column reaches all of $I$. Q.E.D.

### 4.3 Equivalence of the Old-Group Partitions Under Barrier Refinement

**Theorem 4.3 (Grounded barrier equivalence).** Analysis grids $V$ and $V_X$ induce the same bonded partition of the old nongrounded groups $Q$ ($\lambda_X = \lambda$). Therefore $\mathcal{K}_X = \mathcal{K}_{\mathrm{add}}$.

**Proof.** Consider a simple path in grid $V$ connecting two different old $Q$ groups. Each maximal run of new $N$ along the path lies in one consecutive $E_z$ interval $I$ in layer $z$.

1. If $I \cap X_z \neq \varnothing$, Lemma 4.1 allows the new $N$ run to touch at most one old $Q$ group. Such a run cannot connect distinct old $Q$ groups along the simple path.
2. If $I \cap X_z = \varnothing$, the run of $N$ in $V$ implies $I$ is reached by $R$. Lemma 4.2 gives full coverage of $I$ by $R_X$, hence $I \subseteq R_X \setminus X$, so the same connection remains in $V_X$.

Thus any old $Q$ groups connected in $V$ are connected in $V_X$. Inclusion $R_X \subseteq R$ gives the converse and hence $\lambda_X = \lambda$. The original support edges, protected cycles, and reverse reachability test from sinks stay the same, giving $\mathcal{K}_X = \mathcal{K}_{\mathrm{add}}$. Q.E.D.

## 5. Direct Support, Crystal Decrease on Resettlement, and a Linear Spine Tail Bound

For general manufacturable outputs $\mathcal{R}(n, H)$, without assuming $\mathcal{K}$ or stability, we establish direct group support and a strict crystal-decrease test on resettlement. This gives a linear upper bound on the spine tail for every crystal-bearing target.

### 5.1 Direct Support for Crystal-Free and Pure Crystal Groups

**Lemma 5.1 (Direct support property $B$ for crystal-free groups).** For any $X \in \mathcal{R}(n, H)$, partition the current cells of $X$ into maximal adhesive groups. Each group without $C$ is a single-layer horizontal $N$ component or singleton $P$. It lies at ground $z = 0$ or has a cell with a cell of another group immediately below it. Call this property $B$.

**Proof.** Base layers are at $z = 0$, and rotation and painting preserve $B$. Crystallization fills the effective height with $N/C$, so a crystal-free group is a full $N$ ring at $z = 0$ or supported by the full layer below. For $\mathrm{Cut}, \mathrm{Pin}, \mathrm{Stack}$, inspect the groups after gravity and before regrouping. (i) Moved groups have lost all $C$ and land on the ground or an immediate external blocker. (ii) Unmoved crystal-free groups were stationary initially and keep ground contact or a blocker from another unmoved group. (iii) Unmoved crystal-bearing groups of $\mathrm{Cut}/\mathrm{Pin}$ lie entirely at $z < H$. In $\mathrm{Stack}$, they belong entirely to lower material ($z < H$) or entirely to upper material at $z \ge H + 1$, in which case truncation at $z \ge H$ deletes the whole group. No crystal-free lower fragment remains. A one-layer block at height $< H$ retains its lower support under truncation. Regrouping can merge only same-layer $N$ blocks into a crystal-free group, so the lower support stays outside and property $B$ holds for $\mathrm{Cut}, \mathrm{Pin}, \mathrm{Stack}$. Finally, $\mathrm{Swap}$ joins two $\mathrm{Cut}$ outputs satisfying $B$. A joined group without $C$ merges same-layer $N$ blocks or is a single pin. Its original lower support stays external, so $\mathrm{Swap}$ preserves $B$. Induction gives $B$ for all $\mathcal{R}(n, H)$. Q.E.D.

**Lemma 5.2 (Direct support property $C$ for pure crystal groups).** For any $X \in \mathcal{R}(n, H)$, partition the current cells of $X$ into maximal adhesive groups. Each group containing only $C$ has a ground cell at $z = 0$ or has an external $N$ or $P$ immediately below some cell. Call this property $C$.

**Proof.** Crystals surviving $\mathrm{Cut}, \mathrm{Pin}, \mathrm{Stack}$ come from unmoved groups. If a regrouped maximal group $M$ contains only $C$, its original unmoved group contained no $N$. Such $N$ would survive crystal shattering, and an unmoved group with surviving $C$ lies fully at $z < H$, keeping its $N$ through truncation. Then $N$ would remain in $M$. Surviving crystals retain their positions, so formerly separate pure $C$ groups develop no new bonds. Hence $M$ is exactly an original unmoved pure $C$ group, keeping ground contact or its external blocker. Operation $\mathrm{Swap}$ can merge adjacent pure $C$ groups, but their $N/P$ blockers remain outside the pure $C$ group, preserving $C$. Base supply, rotation, painting, and crystallization also preserve $C$. In a crystallization output the lowest nonground cell has $N$ below, since any $C$ below would already have joined the group. Induction proves the claim. Q.E.D.

**Corollary 5.2a (Direct blockers for single-layer non-pin groups).** A maximal single-layer non-pin group in a manufacturable output touches ground or has an immediate external blocker, even if it contains both $N$ and $C$.

**Proof.** Lemma 5.1 handles the crystal-free case. In $\mathrm{Cut},\mathrm{Pin},\mathrm{Stack}$, retained crystals come from fixed groups. If the original group spanned more than one layer, all its layers would remain after truncation and writeback. The old fixed group was therefore single-layer, and its lower blocker survives merging with same-layer ordinary blocks. Operation $\mathrm{Swap}$ only joins existing groups from the two halves. A single-layer result came from single-layer groups whose blockers in the layer below remain. Base layers touch ground, crystallization leaves no vacancy within the effective height, and rotation and painting preserve the claim. Q.E.D.

By Lemmas 5.1 and 5.2 the first groups peeled during resettlement of a manufacturable output have no external blocker and must contain both $N$ and $C$. The raw output positions also identify certain unmoved cells.

**Proposition 5.3 (Direct recognition of unmoved crystal-bearing groups).** Let $M$ be a maximal crystal-bearing bonded group in a raw output of $\mathrm{Cut}, \mathrm{Pin}$ or $\mathrm{Stack}$. Suppose every ordinary cell $N$ of $M$ either (i) lies in a continuous solid run $c - m \sim c - 1$ immediately below a surviving crystal $C$ at layer $c$ in the same column, or (ii) lies at the top allowed layer $z = H - 1$ of a $\mathrm{Cut}$ or $\mathrm{Pin}$ output. Then every cell of $M$ stayed fixed during gravity, and the group touches ground or has an immediate external blocker.

**Proof.** In (ii), before $\mathrm{Cut}/\mathrm{Pin}$ gravity there are no cells at $z \ge H$, so $N$ at $H - 1$ did not fall. In (i), the surviving $C$ at $c$ stays fixed. The $m$ cells $N$ in $c - m \sim c - 1$ cannot pass $C$ from above $c$ and thus originally occupied $[c - m, c - 1]$ in the same order. The $m$ cells fill exactly $m$ layers, so each $N$ stayed fixed. All bonds of $M$ existed before gravity, and it retains ground contact or direct external support. Q.E.D.

**Theorem 5.4 (Ground occupancy in every nonempty manufacturable output).** Every nonempty $X \in \mathcal{R}(n, H)$ has an occupied cell on layer $z = 0$.

**Proof.** Suppose the lowest occupied layer of $X$ is $m > 0$. Layer $m$ contains no crystal $C$, since the empty column below would violate Theorem 3.3 (invariant $\mathcal{J}$). Layer $m$ also contains no pin $P$, by Corollary 3.4 and the necessary blocker beneath a pin. All occupied cells at $m$ are therefore ordinary $N$. Since $m$ has no crystal and $N$ forms no vertical bond, these $N$ form crystal-free maximal groups wholly in layer $m$. But $m$ is the lowest occupied layer, so $m - 1$ is empty, contradicting Lemma 5.1 (property $B$). Q.E.D.

### 5.2 Strict Crystal Decrease on Resettlement and a Stacking Potential

For any state $S$, let $b(S)$ count ordinary cells $N$ and pins $P$, and $c(S)$ count crystals $C$. Define the linear potential:

$$
\theta(S) = b(S) - c(S) \in [-n H,\, n H].
$$

**Theorem 5.5 (Strict crystal decrease characterizes nonidentity resettlement).** For every manufacturable state $D \in \mathcal{R}(n, H)$, one settlement changes the shape exactly when the number of crystals strictly decreases:

$$
F(D) \neq D \iff c(F(D)) < c(D).
$$

The operator $F$ itself is a legal physical operation. Crystallize an all-pin base layer into a full ring of pure $C$ and stack it onto $D$. The pure $C$ upper material is lifted by $z \mapsto z + H + 1$ to $z = H + 1$, separated from the lower material by empty layer $z = H$. It has no stationary group and shatters completely, giving exactly $F(D)$. Thus for $D \in \mathcal{R}(n, H)$, repeated application of $F$ reaches a stable manufacturable state after at most $c(D)$ nonidentity settlements.

**Proof.** The inequality $c(F(D)) < c(D)$ implies $F(D) \neq D$. Conversely, if $F(D) \neq D$, the reverse peeling queue of Proposition 1.2 first peels nongrounded groups with no external blocker. Lemma 5.1 (property $B$) gives every crystal-free group in a manufacturable output ground contact or an external blocker, so none is peeled in the first batch. Thus the first groups to fall contain crystal $C$, which shatters. Since $F$ adds no crystal, $c(F(D)) < c(D)$ follows. Q.E.D.

**Proposition 5.6 (Linear length bound for stack-only segments).** Given manufacturable lower material $D \in \mathcal{R}(n, H)$ and legal upper material $U$, let $a \ge 0$ be the number of upper $N/P$ cells actually retained in $\mathrm{Stack}(D, U)$, and $d \ge 0$ the number of lower crystals lost. Then:

$$
b(\mathrm{Stack}(D, U)) = b(D) + a, \qquad c(\mathrm{Stack}(D, U)) = c(D) - d, \qquad \theta(\mathrm{Stack}(D, U)) - \theta(D) = a + d \ge 0.
$$

If $\mathrm{Stack}(D, U)\neq D$, then $a+d\ge1$. In a stack-only segment from $D$ to $T$, possibly interspersed with rotations, the number of nonidentity $\mathrm{Stack}$ operations is at most $\theta(T)-\theta(D)\le n H-b(D)+c(D)\le 2 n H$. Count rotations separately.

**Proof.** The lower material contributes exactly $F(D)$ and loses no $N/P$. The upper material contributes only $a$ cells of type $N/P$, yielding the three equalities. If $a=d=0$, Theorem 5.5 gives $F(D)=D$. With no added cells the stack is the identity. Rotations preserve $\theta$, so summing over the segment proves the bound. Q.E.D.

**Lemma 5.7 (Lower bound on potential change under one pin push).** For nonempty manufacturable input $D \in \mathcal{R}(n, H)$:

$$
\theta(\mathrm{Pin}(D)) - \theta(D) \ge 1 - n.
$$

**Proof.** Let $g$ count the occupied original ground columns of $D$, $t$ count the $N/P$ cells in the original top layer $z = H - 1$ of $D$, and $d \ge 0$ count the crystals lost in $\mathrm{Pin}$. Theorem 5.4 gives $g \ge 1$. Since $H \ge 2$, truncation leaves the ground layer intact, and all other $N/P$ survive lifting and falling. Exactly $g$ new ground pins are inserted, and $t \le n$. Thus $b(\mathrm{Pin}(D)) = b(D) - t + g$ and $c(\mathrm{Pin}(D)) = c(D) - d$, so $\theta(\mathrm{Pin}(D)) - \theta(D) = g - t + d \ge 1 - n + 0 = 1 - n$. Q.E.D.

### 5.3 A Linear Spine Tail Bound for Any Crystal-Bearing Target

**Theorem 5.8 ($O(n H)$ bound for the spine tail of a crystal-bearing target).** Let $T \in \mathcal{R}(n, H)$ contain at least one crystal, and let $h \in \{0, \dots, H - 1\}$ be the 0-indexed layer of the lowest crystal in $T$. In any manufacturing tree for $T$, trace from the root along the lower inputs of $\mathrm{Stack}$ and the single inputs of $\mathrm{Pin}/\mathrm{Rotate}$, stopping at the most recent $\mathrm{Cut}, \mathrm{Swap}, \mathrm{Crystal}$ or base supply node $A$. Remove identity $\mathrm{Stack}$ and absorb rotations on the spine. The number $p$ of $\mathrm{Pin}$ operations, the number $s$ of effective $\mathrm{Stack}$ operations, and the total spine length $L = p + s$ satisfy:

$$
p \le h, \qquad s \le \theta(T) - \theta(A) + (n - 1) p \le \theta(T) + n H + (n - 1) h,
$$

$$
L = p + s \le \theta(T) - \theta(A) + n p \le \theta(T) + n H + n h \le n(3H - 1),
$$

All spine rotations can be combined at the end into one net orientation adjustment of at most $\lfloor n/2 \rfloor$ single-quadrant rotations.

**Proof.** The upper material of $\mathrm{Stack}$ contributes no surviving crystal, and $\mathrm{Pin}$ increases the layer of each retained crystal by $1$. Thus every crystal of $T$ occurred in $A$ and satisfies $z_T = z_A + p \ge p$. The lowest crystal in $T$ gives $p \le h$. After spine step $k$, with $i$ applications of $\mathrm{Pin}$ so far, define the augmented potential $\Omega = \theta(\text{current shape}) + n i$. An effective $\mathrm{Stack}$ increases $\theta$ by at least $1$ and keeps $i$ fixed, so $\Delta \Omega \ge 1$. An application of $\mathrm{Pin}$ increases $i$ by $1$ and Lemma 5.7 gives $\Delta \Omega = \Delta \theta + n \ge (1 - n) + n = 1$. Therefore $L \le \Omega(T) - \Omega(A) = \theta(T) - \theta(A) + n p$. From $|\theta|\le n H$ and $h\le H-1$ we obtain $L\le n(3H-1)$. Finally, $\mathrm{Rotate}$ commutes with $\mathrm{Pin}$, and $\mathrm{Rotate}(\mathrm{Stack}(X, Y)) = \mathrm{Stack}(\mathrm{Rotate}(X), \mathrm{Rotate}(Y))$, so rotations can all move to the end, with the cost transferred into the net orientation of the upper input subtrees. The final net rotation takes at most $\lfloor n/2 \rfloor$ steps. Q.E.D.

For `6q5l` ($n = 6, H = 5$) the general bound is $84$ $\mathrm{Stack}/\mathrm{Pin}$ operations on the spine. For `8q8l` the bound is $184$.

### 5.4 The Pin Prefix at the Lower Boundary and Zero-Tail-Pin Substitution

**Lemma 5.9 (Pin boundary prefix).** In a manufacturable tail using only $\mathrm{Pin},\mathrm{Stack}$ and rotations, all surviving crystals after $i\le H-1$ pin pushes occur at layer $i$ or higher. The prefix comprising only $N/P$ cells from layer $0$ through $i$ is independently stable.

**Proof.** The crystal layers follow from Theorem 5.8. For the prefix, induct from the base case of the ground layer. During a stack, the blockers of old blocks lie below layer $i$, contain no crystal, and are supported down to ground. Even if boundary-layer $N$ belongs to a crystal group, its lower blocker remains external. During the next pin push the old prefix avoids truncation, lifts together, and is supported by the new ground pins. Under either operation, any other $N/P$ entering the new prefix fell and stopped at the ground or on $N/P$ one layer below. Same-layer merging preserves the blocker. Rotation just permutes columns, completing the induction. Q.E.D.

**Theorem 5.10 (Eliminating tail pins when all surviving crystals were originally grounded).** If all target crystals in a tail with $p$ pin pushes come from the starting ground layer, the same target can be made from a legal swap start by base stacking alone. In particular, a target admitting a tail of at least $H-1$ pin pushes admits a zero-tail-pin recipe.

**Proof.** If there are crystals, each target crystal is at layer $p$ above exactly $p$ consecutive ground pins. Make each solid column separately by cutting out a ground crystal and applying $p$ pin pushes, then cut and join them into two true post-cut halves and swap. Each column is continuously grounded and loses no cells during the preliminary cuts. The remaining $N/P$ cells are independently supported at and below layer $p$ by Lemma 5.9. Above layer $p$, Lemma 5.1 gives a blocker one layer below. Stack by increasing target layer. Ordinary blocks and pins have ground contact or already placed blockers, and no addition inside a solid column is needed. In the crystal-bearing case $p\le H-1$, with equality implying the original ground condition. In the crystal-free case Lemma 5.1 gives support layer by layer, and a base layer can serve as the swap start for construction by layers. Q.E.D.

If the highest target crystal is at layer $h$, $p=h$ also implies that the original crystals were grounded. Every manufacturable crystal-bearing target therefore has a tail certificate with $p\le\max(0,h-1)$. Preparation may still use pin pushes.

## 6. Single-Pass Stabilization of Acyclic Support Graphs and a Swap Counterexample

The stabilization results below concern raw outputs after one gravity pass. For swaps, the support graphs of the full inputs and of the actual cut halves must be examined separately.

### 6.1 Single-Pass Stabilization of Acyclic Inputs and a Stacking Corollary

**Theorem 6.1 (Single-pass stabilization for an acyclic support graph).** Let shape $X$ lie within height cap $H$. If the directed support graph of $X$ is acyclic, after one settlement $F(X) \in \mathcal{G}$, so every maximal adhesive group can reach the ground along support edges. Hence:

$$
F(F(X)) = F(X).
$$

**Proof.** Call an original maximal adhesive group that never moves during gravity for $F(X)$ a **fixed group**. An unsupported nongrounded fixed group could acquire an immediate blocker from a falling group only if that cell passed through the fixed cell while falling. Thus every nongrounded fixed group had another fixed group immediately below before settlement. The support graph induced on these groups is also acyclic. Following support edges in it reaches a ground-touching fixed group in finitely many steps.

A falling group loses every crystal and becomes single-layer $N$ blocks or singleton pins. Each piece lands on the ground, a lower fixed group, or a lower already settled moving block. Following support between moving pieces strictly decreases layer height and reaches the ground or a fixed group in finitely many steps. Thus every group retained at the end of gravity already has a path to the ground before regrouping. New bonds after writeback only merge non-pin groups, contracting vertices in the support graph. Paths to the ground survive contraction after omitting edges now internal to groups. Hence $F(X) \in \mathcal{G}$ and no group falls on regrouping in the next pass. Q.E.D.

**Corollary 6.2 (Stacking stability for acyclic lower material).** If lower material $D$ within $H$ layers has an acyclic support graph, every legal upper material $U$ yields $\mathrm{Stack}(D, U) \in \mathcal{G}$, which is stable.

**Proof.** In that stack the lower material contributes exactly $F(D)$, independently of $U$, and Theorem 6.1 gives $F(D) \in \mathcal{G}$. Upper cells retained at $z < H$ fell, lost any crystals, and split into single-layer $N$ blocks and singleton pins. Every piece stops on the ground, $F(D)$, or a lower retained upper piece. Truncation at $z \ge H$ removed all fixed upper material at $z \ge H + 1$, which could not block a retained cell. Support paths of upper blocks strictly decrease layer height until they reach the ground or $F(D)$. Merging at new contacts preserves ground support, giving $\mathrm{Stack}(D, U) \in \mathcal{G}$. Q.E.D.

**Note 6.1 (Allowing cycles containing a pin).** We can relax Theorem 6.1 and Corollary 6.2 to assume that the support graph of $X$ or $D$ contains no **pin-free** directed cycle. Every fixed group then reaches ground or a retained pin-containing cycle along fixed-group edges. Vertex contraction at writeback preserves singleton pin vertices, so the output belongs to $\mathcal{K}$ and stability under one $F$ or stacking any upper material by $\mathrm{Stack}$ still holds.

### 6.2 Unstable Swap of Acyclic Full Inputs: A Six-Quadrant, Five-Layer Counterexample

**Theorem 6.3 (Failure of swap closure for acyclicity and stability).** Under $(n, H) = (6, 5)$, there exist two manufacturable, stable full inputs $X, Y \in \mathcal{R}(6, 5) \cap \mathcal{G}$ with acyclic support graphs whose half-shape swap output $Z = \mathrm{Swap}(X, Y)$ satisfies $F(Z) \neq Z$.

**Construction and Proof.** Take $n = 6, H = 5$. The 0-indexed matrix of input $X$ is below, and $Y = \mathrm{Rotate}(X, 3)$ is $X$ rotated by three columns.

```text
X:  z   q0 q1 q2 q3 q4 q5          Y:  z   q0 q1 q2 q3 q4 q5
    4    C  N  N  C  .  .              4    C  .  .  C  N  N
    3    C  .  N  C  .  .              3    C  .  .  C  .  N
    2    C  N  N  C  .  .              2    C  .  .  C  N  N
    1    .  .  .  C  .  .              1    C  .  .  .  .  .
    0    N  .  .  C  .  .              0    C  .  .  N  .  .
```

With ordinary shape `Su` and crystal `cr`, the full short codes for the two inputs and swap output $Z = \mathrm{Swap}(X, Y)$ are:

```text
X = Su----cr----:------cr----:crSuSucr----:cr--Sucr----:crSuSucr----
Y = cr----Su----:cr----------:cr----crSuSu:cr----cr--Su:cr----crSuSu
Z = Su----Su----:------------:crSuSucrSuSu:cr--Sucr--Su:crSuSucrSuSu
```

In $X$, $q_3$ is a continuous five-layer grounded crystal column. At layers $z = 2, 3, 4$ it bonds horizontally to every ordinary cell of $q_2$, merging the left frame and the central ordinary block $(3, q_2)$ into **one ground-touching maximal adhesive group**. The $N$ at $(0, q_0)$ touches ground separately. Thus $X$ and its rotated copy $Y$ have two ground-touching groups and no support edges between groups. They are stable and acyclic ($X, Y \in \mathcal{G}$). To manufacture them, use Theorem 2.2 with $k = 3$ to produce stable half-shape $H_3$ on $\{q_0, q_1, q_2\}$. Make the five-layer grounded crystal column in $q_3$ separately and combine the complementary halves by one $\mathrm{Swap}$ to obtain $X \in \mathcal{R}(6, 5)$.

Now apply $Z = \mathrm{Swap}(X, Y)$ to $X, Y$, keeping half $\{q_0, q_1, q_2\}$ of $X$ and half $\{q_3, q_4, q_5\}$ of $Y$.

1. In $X$, ordinary cells separate the discarded crystal column $q_3$ from retained crystal column $q_0$. **No $C$–$C$ fusion crosses the cut line**, so removing $q_3$ preserves the crystals in $q_0$. Without the bridge at $q_3$, the left frame and inner block $(3, q_2)$ split into two groups, giving precisely stable half-shape $H_3$ with a pin-free support cycle. It survives cut gravity intact. The second half of $Y$ likewise yields $\mathrm{Rotate}(H_3, 3)$.
2. Joining the halves without gravity gives exactly $V_3$ of Theorem 2.2. The cells at $z = 2, 3, 4$ bond across the cut lines into a single suspended group with lowest layer $z = 2$ and empty layer $z = 1$ below, so $F(Z) \neq Z$. Q.E.D.

### 6.3 Sufficient Conditions for Swap Stability and the Contrapositive

**Proposition 6.4 (Sufficient conditions for stable swap output).** For $\mathrm{Swap}(X, Y)$:

1. If both halves **after actual cut settlement** lie in $\mathcal{K}$, the joined output lies in $\mathcal{K}$ and is stable. In particular, stable cut halves with acyclic support graphs lie in $\mathcal{G} \subseteq \mathcal{K}$.
2. At the earlier stage after deleting fusion groups across the cut line and before cut gravity, suppose both retained cell grids have acyclic support graphs, or both have no pin-free cycles. Theorem 6.1 then puts the settled halves in $\mathcal{G}$ or $\mathcal{K}$ respectively, and their joined output is stable.

**Proposition 6.5 (Predecessor cycles of unstable settlement outputs and acyclic unstable intermediate states).** Let $X$ lie within height cap $H$. Since ground support implies stability, the contrapositive of Theorem 6.1 says that instability of $F(X)$ requires a directed support cycle in $X$ just before settlement. Singleton pins cannot merge with non-pin groups, so the contrapositive of Note 6.1 strengthens this to:

$$
F(X) \text{ is unstable} \implies X \text{ has a pin-free support cycle}
$$

All originally fixed groups along such a pin-free cycle in $X$ merge through new contacts after landing into one unsupported suspended group of $F(X)$; in contrast, the current support graph of $F(X)$ itself can be **acyclic while still unstable**.

**Proof.** Suppose $F(X)$ is unstable. In the current group graph of $F(X)$, take a group $M$ with neither ground contact nor an external blocker. By Lemma 5.1, crystal-free groups have blockers, so $M$ contains crystals from fixed groups of the pass computing $F(X)$. Take any original fixed group $G$ contained in $M$. Its final support in $X$ can come only from the ground or another original fixed group $G'$. Since $M$ has neither ground contact nor an external blocker, $G'$ must lie within $M$. Each vertex in the finite subgraph of original fixed groups in $M$ thus has an outgoing edge, giving a directed cycle. A singleton pin cannot merge into crystal-bearing $M$, so the cycle is pin-free. The interlocking support edges become internal to the merged group $M$, leaving $M$ without external support.

For an explicit acyclic unstable $F(X)$, take the eight-quadrant same-column cascade ($k = 2, H = 11$). Initial state $S$ has two stages. The upper stage is already connected and unstable, while the lower is still a pin-free cycle. The first settlement $F(S)$ shatters $7$ upper crystals. Falling ordinary cells merge the lower pin-free cycle so that the remaining $6$ crystals belong to one suspended group whose lowest layer is $z = 2$ with $z = 1$ empty. All other groups are ordinary and their support edges strictly decrease layer height, so $F(S)$ is acyclic with $F(F(S)) \neq F(S)$. By Theorem 6.1, a second settlement of acyclic $F(S)$ makes it stable. Q.E.D.

### 6.4 Single-Pass Settlement on Lines up to Four Columns Wide

**Theorem 6.6 (Single-pass stabilization on narrow lines).** Let $X$ occupy a linear interval of at most four columns with no wraparound adjacency between the ends. If truncation preserves every retained fixed group and its blockers in full, $F(F(X))=F(X)$. In particular, inputs of this form within $H$ layers stabilize in one pass.

**Proof.** With retained fixed groups and blockers intact, Proposition 6.5 reduces the claim to ruling out the fusion of an original pin-free support cycle into one group by new landings. Pad the interval to four columns numbered $0,1,2,3$. For a non-pin group $A$, write $[a(A),b(A)]$ for its height interval. Its internal paths do not skip layers, so it meets every layer in the interval.

**Adjacent layers.** At most two non-pin groups can meet a layer. If two do, each occupies a consecutive column interval separated by at least one column. A split group would have its horizontal closed neighborhood cover all four columns, leaving no room for a second group. If two groups each meet a pair of adjacent layers, each has a vertical crystal edge across the layers, at columns $u<v$, so their left-right order is the same. Vertical contact in another column $q$ would require both $q\ge u+2$ and $v\ge q+2$, needing at least five columns. Hence if a support edge $A\to B$ has $a(A)\le a(B)$, contact occurs between the top layer of $B$ and the layer above it, so $b(B)<b(A)$.

**Pin-free cycles.** In a simple cycle $G\to H_1\to\cdots\to H_t\to G$ choose $a(G)$ minimal. The first edge puts the interval of $H_1$ within that of $G$ with a lower top. If the interval of $H_i$ is within $G$, the next group $H_{i+1}$ distinct from $G$ cannot share a layer with $H_i$, since there would be three groups there. Its support edge forces $b(H_{i+1})=a(H_i)-1$. By minimality of $a(G)$, the new interval is still within $G$. The last edge gives $a(H_t)>a(G)$. The inner groups fill the consecutive inner interval $J=[a(H_t),b(H_1)]$ from top to bottom. Vertical crystal edges and vertical contacts between adjacent inner groups preserve left-right order. Take $G$ on the side of columns $0,1$ and the inner groups on the side of $2,3$. The horizontal closed neighborhoods of the two groups cover every layer of $J$.

**Falling material.** Each inner layer has no third old non-pin group, and new $N$ bonds only horizontally. To join an inner and the outer group requires a new $N$ to land within $J$ in column $1$ or $2$. Its source layer $t'$ lies outside $J$, or it would already be fixed. Set $b=b(H_1)$, so $t'>b$. The edge $G\to H_1$ makes $G$ connect by an internal path from the left in layer $b$ to the right in layer $b+1$. Consider the path after it last leaves layer $b$. If column $1$ has no fixed cell in the falling corridor up to source layer $t'$, the path can cross column $1$ only above $t'$. It then passes through column $0$ at layer $t'$, next to the original $N$, which means the original $N$ was already fixed. If the proposed landing is in column $2$, the clear corridor forces the path to end in column $3$ and last cross column $2$ above $t'$. It then passes through column $3$ at layer $t'$, giving the same contradiction. Thus new landings cannot merge the cycle. Q.E.D.

In the three-column case, inner and outer groups each occupy a boundary column in $J$. The connecting path above crosses the middle column above $J$, forming a fixed roof. Middle-column $N$ with a source inside the height interval of the outer group already bonds to it, and cells from higher sources cannot pass the roof. This more specific obstruction constrains ordinary landings in three-column tails.

The line bound uses retained cut width. Section 7 gives four-layer support closure and five-layer true half-cut stability at arbitrary widths.

## 7. Full-Shape and True Half-Cut Stability at Arbitrary Width and Height

This section treats the unwrapped linear column interval, with no extra adjacency between its endpoints, within $H$ layers. The retained width $w$ counts consecutive columns between the actual cut boundaries.

### 7.1 Single-Pass Stability on Four-Column Lines

**Theorem 7.1.** By Theorem 6.6, cells on a line of width at most four stabilize in one settlement provided truncation preserves the retained supports.

**Corollary 7.2 (Stable and idempotent true half-cuts at eight quadrants).** At eight quadrants ($n=8$) and any height $H$, each nonempty true half-cut output $Q$ is stable, and repeating the same oriented cut returns $Q$.

**Proof.** After deletion of any fusion group crossing the cut, the gravity input to the cut spans four consecutive columns and lies within $H$ layers. Apply Theorem 7.1. The repeated cut removes only empty columns and its settlement preserves the shape. Q.E.D.

### 7.2 Width and Height Boundaries for Full Shapes and True Half-Cuts

**Proposition 7.3.** At arbitrary width, all manufacturable states under $H\le4$ belong to $\mathcal{K}$. With at least three columns in each half, height five already admits unstable swap outputs. Every true half-cut under $H\le5$ is stable at any retained width. Instability after a true half-cut is possible exactly with at least five retained columns and a shared manufacturing height of at least six.

**Proof.** On the retained side of a half-cut, $\mathcal{J}$ and the fusion deletion rule ensure an occupied cell below each surviving layer-1 crystal. A pin-free cycle disconnected from ground can therefore occur only in layers 2 and 3. The overlap graph of non-pin intervals in two rows of a line is a forest: an interval with smallest right endpoint on a cycle would force both neighboring intervals in the other row to cover that endpoint. Contracting overlaps with vertical crystal edges leaves no cycle of support edges. A pin push supports surviving layer-1 cells by ground pins and preserves existing blockers of layer-2 crystals, ruling out a pin-free cycle in the two upper layers disconnected from ground. Together with support closure for fixed-group settlement, swaps, and stacks, induction on manufacturing trees proves the four-layer claim. At five layers, two halves with three-layer crystal spines can absorb each other's inner blocks across the cut lines and give an unstable full shape.

Suppose a five-layer true half-cut outputs a maximal adhesive group $M$ with no external blocker. The below-crystal invariants and direct blockers of single-layer groups place $M$ in layers 2 through 4. By Proposition 6.5 it contains a cycle of original fixed groups supporting one another when gravity began. Cells that move into $M$ can only be ordinary cells from layer 4 to layer 3. A landing at layer 2 would require an external landing cell in layer 1.

On every consecutive layer-3 run of $M$, mark columns with crystals and columns also occupied by $M$ in layer 4. The marked layer-3 cells were fixed. If new landings occur between adjacent marks $a,b$, some column in the open interval lacks $M$ in layer 2. Otherwise the fixed cells at the endpoints and below would enclose any crystals in layers 3 and 4, so no fusion could be deleted across the cut. The layer-4 non-pin run of a new landing cell in the true pre-cut input cannot touch the endpoints, or it would already have a fixed blocker. Layer 3 must be empty in that run's columns, or the fixed layer-2 cells would support it indirectly. The pre-cut input would have a single-layer maximal group without a blocker, contradicting direct support in a true output.

Form the cell graph of $M$ with horizontal bonds and all vertical contacts. Every interval between marks with new landings has a column with $M$ only at layer 3. The unique edge from that column across the boundary to the next is a bridge. The old support cycle expands to a simple cycle of the cell graph using bonds within old groups and vertical blockers between groups, so it uses no bridge. From each old group on that cycle choose a layer-2 or layer-4 cell or a layer-3 marked cell touching a layer-4 blocker. A bonding path between chosen cells in two groups need not cross a bridge. Its horizontal runs in layer 3 start and end at marks. Using a new landing would force the path through the bridge of the corresponding marked interval. Therefore the bonding path consists of original fixed cells and the two old groups were already bonded, a contradiction.

The first five columns below form a stable half-shape in which the outer group interlocks with $(3,q_2)$. Remove the original columns successively from the left and add full-height ordinary columns on the right. The right crystal spine and lower cap receive ground support through the outside column. The inner blocks stand on the lower cap and support the remaining upper cap together with the outside column. Reversing the process, swap the original columns with outward helpers back in reverse order and cut away the ordinary helpers at the two ends. Each step restores a verified stable grid. Vacancies in the left and right edge columns can first be filled by sacrificial crystals connected through outside columns, then removed by the final cut. The ordinary blockers and permanent helpers remain. See `06-19` at the end of the paper for the full-height helpers, cut positions, and manufacturing certificate.

```text
z    q0 q1 q2 q3 q4     q5
5     .  .  .  N  C      C
4     C  N  N  .  N      N
3     C  .  N  .  C      N
2     C  N  N  N  C      N
1     .  .  .  .  .      N
0     N  .  .  .  N      N
```

Join with the independent solid column $q_5$ and cut it away along the original cut line. Fusion across that line deletes only the retained-side crystal $(5,q_4)$. The $(5,q_3)$ cell falls to layer 3 and merges the inner and outer groups on writeback. Layer 1 is empty, leaving the new group suspended. Q.E.D.

At ten quadrants and eleven layers there is also a cascade in which the upper stage shatters and then connects the lower stage. Its successive crystal counts are $13,6,0$. The manufacturing trees and both instability mechanisms appear in [06-19](../../proofs/06-forced-words.md#s06-19).

For the fixed-position unequal-split model at odd width, the boundary is still in terms of retained width. Nine quadrants first allow five retained columns in the long half, and six layers suffice for the same instability. At five quadrants, two-column short halves are in $\mathcal{K}$, and three-column long halves remain stable even with pin-free cycles. Their swap outputs are stable as well. The five-layer proof also covers both outlets of an unequal split.


| Manufacturing conditions | Full shapes and swaps | True half-cut |
|---|---|---|
| $H\le4$, any quadrant count | All outputs in $\mathcal{K}$ | Stable |
| $H=5$, any retained width | Unstable swap possible with at least three columns per side | Stable |
| Any $H$, $w\le4$ | Swaps can create new bonds across cut lines | Stable |
| $H\ge6$, $w\ge5$ | Unstable full shapes possible | Instability possible |

### 7.3 Origin of Necessary First-Step Pin Pushes at Eight Quadrants

**Corollary 7.4 (Origin of necessary first-step pin pushes at eight quadrants).** At eight quadrants ($n=8$) and any height $H$, if all shortest tails of a target start with $P$, the first $P$ must have type $D$. In any shortest route beginning with $P$, both true halves in the last swap are nonempty and initially at least two ground columns are occupied ($|G(B)|\ge2$).

**Proof.** Write $L$ for a pin push whose input has no vertically adjacent crystals within its top two layers, and $D$ for any other pin push. If the first step is $L$, top contact shatters crystals only in the highest layer. Applying pin push to the two true halves separately deletes exactly the same top crystals. Truncation preserves lower blockers, and after lifting the new ground pins replace original ground support, keeping both halves stable. Move the pin push into preparation and swap the new halves. This gives the same gravity input as the original full-shape pin push. If another settlement is needed, stack a pure crystal layer to implement $F$. This alternative tail is no longer than the original and starts with a stack or proceeds directly to the original suffix. If the suffix starts with pin push and the triggering stack can be omitted, the route is shorter. Thus if all shortest routes start with $P$, the first pin push has type $D$.

If the swap has only one nonempty half $Q$, gravity for $P(Q)$ stays within four consecutive columns. Theorem 7.1 makes $P(Q)$ stable, so it can be prepared first and then swapped with an empty half, saving one tail operation. Both nonempty true halves have ground cells by Theorem 5.4 and occupy disjoint columns, so $|G(B)|\ge2$. Q.E.D.

### 7.4 Four-Quadrant Support Closure at Arbitrary Height

**Theorem 7.5 (Four-quadrant support closure).** For any shared height $H$, $\mathcal{R}(4,H)\subseteq\mathcal{K}$.

**Proof.** In a two-column half-cut, the height intervals of different non-pin groups are disjoint. Thus every fixed group reaches the ground or a pin-containing cycle. The half-cut and swap preserve such support. Base layers and crystallization have ground support, and stacking and rotation preserve $\mathcal{K}$. Along the spine of a manufacturing tree from the latest of these starts, it remains to rule out a first pin push leaving $\mathcal{K}$.

In a two-column start each crystal-bearing non-pin group contains one fusion component. Retaining one crystal retains the material of that group. The other non-pin groups on its original support path lie below its lowest layer, and the pins on the path lie at or below its highest crystal. Two surviving crystals in one row of the four-column ring have closed neighborhood covering the whole row, so earlier pin pushes cannot delete lower crystals through that row. If the group's lowest layer is at or below the barrier layer, the original support through its half survives.

Another barrier is a horizontal strip of three or four cells connected to a surviving crystal. If it has one vacancy, that vacancy must neighbor the surviving crystal. Since formation, the strip lifts with the crystal and blocks fusion deletion below it. If no higher layer had two crystals in one row at formation, the crystals in its group formed one continuous column tower. Other crystal-bearing groups then have height intervals disjoint from the tower, and a downward support path cannot go around it to a group above its top. At strip formation one can thus select a certificate with all other crystals below the tower and ordinary cells and pins no higher than the tower top. The strip blocks low deletion and tower survival protects the high noncrystal support from truncation. If there were already two crystals in one layer, use the original support certificate.

Suppose a pin push first leaves some fixed group without either kind of support. A terminal strongly connected component along its support edges must contain a pin-free cycle. The four-column ring geometry lemma guarantees one of the barriers above on some layer of this component: a row with a surviving crystal has at least three occupied cells and the only possible vacancy neighbors that crystal. The barrier's support history shows that the group still reaches the ground or a pin, a contradiction. The pin-free cycle lemma and the base-supply, half-cut, and crystallization starts appear in `01-05` and `01-06` at the end of the paper. Q.E.D.

## References and Proof Volume Index

| Section | Topic | Full proof volume references |
|---|---|---|
| 1.1–1.2 | Parametric physics, ordered grouping, reverse support peeling queue, and fixed-obstacle scan | [Volume 01 `s01-02`](../../proofs/01-foundations.md#s01-02), [`s01-09`](../../proofs/01-foundations.md#s01-09), [`s01-12`](../../proofs/01-foundations.md#s01-12) |
| 2.1–2.3 | Eight-quadrant, eight-layer counterexample, infinite wide families $H_k, V_k$, and exact finite closure | [Volume 01 `s01-03`](../../proofs/01-foundations.md#s01-03), [`s01-04`](../../proofs/01-foundations.md#s01-04), [Volume 03 `s03-01`](../../proofs/03-general-construction.md#s03-01) |
| 3 | Column invariants, inverse pin equalities, and intercrystal separators | [Volume 01 `s01-01`](../../proofs/01-foundations.md#s01-01), [Volume 09 `s09-02`](../../proofs/09-sources.md#s09-02-h1) |
| 4 | Ground-adjacent barrier and $\mathcal{K}_X = \mathcal{K}_{\mathrm{add}}$ | [Volume 01 `s01-05`](../../proofs/01-foundations.md#s01-05), [Volume 04 `s04-02`](../../proofs/04-stacking.md#s04-02), [`s04-03`](../../proofs/04-stacking.md#s04-03) |
| 5 | Direct support, crystal decrease on resettlement, tail length, and elimination of high counts | [Volume 01 `s01-07`](../../proofs/01-foundations.md#s01-07), [`s01-08`](../../proofs/01-foundations.md#s01-08), [Volume 06 `s06-21`](../../proofs/06-forced-words.md#s06-21) |
| 6 | Single-pass stabilization on acyclic inputs and narrow lines, and six-quadrant swap counterexample | [Volume 01 `s01-20`](../../proofs/01-foundations.md#s01-20), [Volume 05 `s05-04`](../../proofs/05-cascades.md#s05-04), [Volume 06 `s06-19`](../../proofs/06-forced-words.md#s06-19) |
| 7 | Width and height boundaries and first pin push origins | [06-19 Instability boundary at five columns and six layers](../../proofs/06-forced-words.md#s06-19-h6), [06-19 Five-layer half-cut stability at any width](../../proofs/06-forced-words.md#s06-19-h5-all-widths), [06-13 First pin push across halves](../../proofs/06-forced-words.md#s06-13-h2) |
| 7.4 | Four-quadrant support closure at arbitrary height | [01-05 Fusion barriers in the four-column ring](../../proofs/01-foundations.md#s01-05-h3), [01-06 Support history and induction on manufacturing trees](../../proofs/01-foundations.md#s01-06) |
