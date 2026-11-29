# TMAM Theory IV: Structural Reduction and Complete Decision for Six-Quadrant Five-Layer Shapes

**Abstract.** The true three-column post-cut halves outside the pin-cycle support class are exhausted by $192$ oriented skeletons. Stable lower inputs admit basic additions, while unstable lower inputs are exactly swaps of two skeletons with the same orientation. All $69\,744$ normalized halves that fail in both peeling directions are decided, with $40\,711$ manufacturable and $29\,033$ excluded. The worst-case minimum for stable full shapes is two tail pins, or at most one when layer 4 has no retained crystal.

**Keywords:** six quadrants and five layers, pin-free cycles, stack reduction, three-column projections, tail pins

## 1. Complete Classification of Halves Outside $\mathcal{K}$

Use the physics of Paper I and column condition $A$ and three-column peeling from Paper III. Layers range from ground layer 0 to layer 4. Reflected orientations are counted separately.

**Theorem 1.1 (Halves with pin-free cycles).** A true post-cut half at six quadrants and five layers outside $\mathcal K$ has exactly the structure in the table, up to reflection. Each column still satisfies [column condition A](../../proofs/03-general-construction.md#s03-03). Conversely every table satisfying the conditions has a true cut certificate.

| Layer | Left column | Middle column | Right column |
|---|---|---|---|
| 4 | $C$ | $N$ or $C$ | $N$ or $C$ |
| 3 | $C$ | Empty | $N$ or $C$ |
| 2 | $C$ | $N$ or $C$ | $N$ or $C$ |
| 1 | Empty | Empty | Empty |
| 0 | $N$ | Constrained by $A$ | Constrained by $A$ |

If the right column has $C$ at layer 3, both layers 2 and 4 there are $N$. Crystal and ordinary labels are arbitrary.

**Lowest available layer.** The true post-cut output is stable by Paper I, Theorem 6.6. Take the groups without a directed path to ground or to a pin in its support graph. This set is closed under outgoing edges and each group has an outgoing edge, so it contains a pin-free directed cycle. Grounded groups are already excluded. For any layer-1 crystal, $\mathcal J$ gives an occupied ground cell immediately below. A group with an ordinary cell at layer 1 and no crystal of the same group at that layer occupies only one layer, and stability requires direct ground support. Thus the selected groups occupy only layers 2 through 4.

**Unique cycle skeleton.** If two distinct non-pin groups in three columns both cross the same adjacent layers, each has a vertical crystal edge and there is at least one intervening column. They cannot also make support contact across those layers, since a contact column would have to be at least two columns away from both vertical edges. On the cycle choose the group $G$ with lowest base. It is supported by the top of the next group $B$. The height interval of $B$ is contained in that of $G$ and its top is lower. If more inner groups follow, no two can share a layer, as that would put three distinct non-pin groups at one height with $G$. The inner groups lie in successive intervals from top to bottom, and the last group's base must be higher than the base of $G$ to be supported by $G$. Only three layers are available, so $G$ spans layers 2 through 4 and $B$ occupies only layer 3.

At layer 3 the two groups occupy opposite ends, so both vertical crystal edges of $G$ lie in one column. Upper and lower support contacts are at the other end, making $G$ cover both layers 2 and 4 from end to end. If the right cell of $B$ is crystal, the cells of $G$ above and below it must be ordinary to avoid fusion. A middle pin at layer 3 would give a pin cycle between the two rows of $G$, so this cell is empty. An occupied layer-1 cell would connect the full layer 2 to ground. Thus layer 1 is empty throughout. At layer 0, the spine column is $N$ by $\mathcal J$.

**Construction.** Under the table constraints and $A$, $G$ and $B$ support each other and their upper structure is separated from ground. Peel first from the spine side and add a full-height ordinary pillar at the opposite end. The retained layers 2 and 4 consist of adjacent non-pin cells attached to the helper, and the right cell at layer 3 also touches it. After the middle column is peeled away, the remaining cells still touch the helper. Use [column-by-column scaffolding](../../proofs/03-general-construction.md#s03-04) to assemble in reverse order and cut out the half along its outer edges. The construction also supplies the individual labels of the skeleton. Q.E.D.

With the spine on the left, the middle column has $8$ structures. If layers 2 and 4 are both ordinary, the ground has four choices. If layer 2 is crystal, the ground is ordinary and layer 4 cannot be crystal. If layer 4 is crystal and layer 2 ordinary, the ground can be empty, a pin, or ordinary. When the right column has $N$ at layer 3, there are $9$ structures. For layers 2 and 4 equal to $NN,NC,CN,CC$ there are respectively $4,3,1,1$ choices at ground. If layer 3 is $C$ there are three further structures. This gives $2\cdot 8\cdot 12=192$ oriented halves outside $\mathcal K$.

## 2. Swap Instability and Complete Stack Reduction

### 2.1 An Unstable Swap with the Same Orientation

Paper I, Theorem 2.2 with $k=3,H=5$ gives the stable half $H_3$. To specify its cut orientation at six quadrants, first combine the continuous pillars `C N C C C`, `C`, and `N P N N N` into a preparation occupying $q_0,q_1,q_5$. Cut to retain $q_4,q_5,q_0$, letting the low $N$ in $q_0$ fall to ground while the three consecutive crystals remain supported by $q_5$. Swap with ordinary scaffolding on $q_1,q_2,q_3$ to obtain $U\in\mathcal{K}$ with two paths to ground. Finally cut away the scaffolding to retain $H_3$.

```text
 z   q0 q1 q2
 4    C  N  N
 3    C  .  N
 2    C  N  N
 1    .  .  .
 0    N  .  .
```

The caps and three-crystal spine of $H_3$ form the outer group, and the layer-3 cell $(3,q_2)$ is the inner group. The interlocking cycle neither touches ground nor contains a pin, so $H_3$ is stable and outside $\mathcal{K}$. Rotate and swap two copies of $H_3$ to make $V_3$. Cross-seam connections merge the inner and outer groups at layers $2,3,4$ into one suspended group. That group remains after the swap and falls on resettling. Paper I, Theorem 6.3 gives the same unstable output from two acyclic full inputs. Six-quadrant synthesis must therefore keep the raw unstable output.

### 2.2 Treatment of Stable and Unstable Lower Inputs

**Theorem 2.1 (Complete stack reduction).** At six quadrants and five layers, stable lower inputs allow direct layerwise additions. Unstable lower inputs are precisely swaps of two pin-free skeletons of the same orientation. A pure crystal feed triggers one settling pass, after which layerwise additions suffice.

**Proof.** In a cycle within two layers of a six-column ring, every group needs a vertical crystal edge. These edges are pairwise nonadjacent, so at most three groups occur. Two edges leave at most one column for support contacts, which cannot give both directed support edges. Three groups use all available positions. Thus every fixed group during Pin can reach ground or a pin. Layer 1 has new ground pins beneath it. Crystals at layer 2 retain their old ground support. Only layers 3 and 4 can be suspended, and they cannot form a pin-free cycle.

By Theorem 1.1, columns occupied by the pin-free cycle of a true post-cut half reach layer 4. When a swap destroys a cycle, either a support path from the other half holds the group or two cycles of the same orientation merge into one unsupported group. In the second case, one settling pass destroys all high crystals and the remaining cells reach ground. In a stable lower input, every group that cannot reach ground or pins occupies only full-height columns. Added material cannot land on top of supports in those columns, so it reaches ground or a pin. New adhesion preserves old support, and groups still lacking a path remain in full-height columns. Layerwise additions preserve this condition, and induction over the manufacturing tree covers every legal lower input. Q.E.D.

**Proposition 2.2 (Lower inputs that stay supported under addition).** In the safe addition class $\mathcal{K}_{\mathrm{add}}$ of Paper I, any one stack can be reconstructed from its surviving horizontal ordinary blocks and individual pins in order from low to high. The same reconstruction works from $D$ if one settling pass $F(D)$ of the original lower input $D$ is nonempty and enters this class.

**Proof.** A harmful new connection can only merge groups that originally lack ground support. Assign the same label to old groups that additions could connect. If each ungrounded group can reach a support cycle crossing different labels, then after each addition it still reaches ground or a cycle. The old cells remain fixed, and direct support for each added block is already in place at a lower layer. In the second case, first add a pure crystal layer to trigger a legal settling pass and obtain $F(D)$. In the landing decomposition of the stack input, the old lower input and new feed are processed in order of source height in the same pass. Settling the old lower input first and then placing the surviving blocks gives the same landings. Q.E.D.

**Proposition 2.3 (Completeness at six quadrants and five layers).** For every nonempty target, a finite closure that records actual operation outputs by cell accepts exactly the manufacturable targets and returns their manufacturing trees.

**Proof.** Apply Paper I, Theorem 2.3 with $(n,H)=(6,5)$ to obtain the closure with at most $4^{30}-1$ structural encodings. Include compact shapes manufacturable column by column among the seeds. The closure stores each operation's raw cell positions and parent recipe. This catalog closure is an existence baseline. Sections 3 and 4 give a full-shape algorithm that generates halves on demand. Q.E.D.

## 3. Local Decision of Halves Failing Both Peeling Directions

**Theorem 3.1 (Catalog-free half decision).** At six quadrants and five layers, the bidirectional peeling failure domain has $69\,744$ stable candidates normalized under reflection. The local constructions in this section produce $40\,711$ of them, and $29\,033$ are not manufacturable. The constructions check column prefixes and bounded final-cut preimages within one half, so they need no half catalog.

### 3.1 Domain of Bidirectional Peeling Failure

Cut outputs are stable and every column satisfies $A$. Success in either peeling direction gives a manufacturing tree directly, including all $192$ half structures outside $\mathcal K$. Upon failure in both directions, the [peeling criterion](../../proofs/03-general-construction.md#s03-11) requires two different suspended non-pin groups in the middle column, each contacting one outer column. Each group has an empty cell immediately below it. At five layers at most two such groups occur, and their possible base-layer pairs are $(1,3),(1,4),(2,4)$. Taking the side supporting the lower group as the left uniquely fixes reflection.

The finite count uses only column rules and the stationary test. Enumerate $4^5$ material columns and keep the $476$ columns, including the empty one, that satisfy $A$. Try each as middle column $M$. List the middle-column non-pin groups $I_1,I_2$ in ascending layer order, with no ground contact or support beneath their lowest cell. A column $L$ can contact $I_j$ exactly when $L$ has a non-pin cell at a layer of that group. Enumerate combinations in which $L$ contacts only $I_1$ and $R$ contacts only $I_2$. Count only those in which all cells of the three-column shape are stationary. There are $69\,744$ candidate keys with the low group on the left, and $139\,488$ counting both orientations.

### 3.2 Initial Constructions and Exclusions

Let $a,b$ be the base layers of the two suspended groups in the middle column. Use the four-layer preparation orientation. First manufacture a half consisting of an outer pillar, a modified $L$, and a modified $M$. Then swap in $R$ with its outward helper. The first half must satisfy column condition $A$, be stationary, and pass one-sided peeling. Finally cut along the target outer edge and check the actual cell positions. Retained cells must match the target exactly, apart from missing pins above column tops that can be supplied by layer. Generate preimages using the following changes.

1. If $M_b,R_b$ are both ordinary and neither column has retained crystal from $b$ upward, first try removing both suffixes starting at $b$. If the prefix is stable, passes peeling, and $R_{b-1}$ is occupied, add the pair and other high feed in layer order.
2. If $M_b$ is ordinary, fill $L_b$ and a segment of empty or pin positions below it with auxiliary crystal. Put the corresponding crystal segment at the same levels of the outer pillar and ordinary cells elsewhere. The auxiliary segment is separated from all low retained crystal. The cut triggers deletion through the outer pillar and leaves the target upper ordinary group.
3. If $L_a,M_a$ are both ordinary, lift the pair to the gap before the next middle-column group. It passes only empty positions or pins in the left column so that the left column still satisfies $A$. The outer pillar is full-height ordinary. If $(a,b)=(1,4)$ and layer 2 of the middle column has an ordinary cell or a pin, lift it too. An ordinary cell or pin at layer 2 in the left column can rise with it. Pins with no retained material above can also be added last.

**Forbidden patterns in which the low ordinary cell cannot come from layer 2.** Normalize the three columns with the low group on the left and the high group on the right. In the middle column $M_0$ is empty and $M_1$ is ordinary. Suppose $R$ is continuous below the specified retained crystal and $R_1=P$. The extra conditions in any row below exclude the structure. An asterisk permits any material at its layer. The last column applies to the entire corresponding row.

| Middle column from ground up | Specified retained crystal in the right column | Additional conditions |
|---|---|---|
| `· N · C *` | $R_3=C$ or $M_4=R_4=C$ | At least one of $L_1=C$, $L_2=C$, or non-pin $R_2$ |
| `· N N · C` | $R_4=C$ | $R_3$ is non-pin, and at least one of $L_1=C$, $L_2=C$, or non-pin $R_2$ |
| `· N · · C` | $R_4=C$ | Both $R_2,R_3$ are non-pin, and at least one of $L_1,L_2$ is crystal |

**Proof.** All cells of the continuous prefix below the crystal in the right column must be in place before settling. Otherwise the fixed crystal and within-column order leave too few cells to fill the prefix. For Pin, account for one new ground pin, after which the remaining cells are all stationary at their lifted positions. In the first two rows a moving $M_1$ can only come from layer 2. It cannot pass a higher retained crystal or ordinary cell of its column. If $L_2=C$ holds or $R_2$ is non-pin, the source ordinary cell adheres to a fixed cell. Otherwise $L_1=C$ and $R_2=P$, and the layer-2 ordinary block must reach layer 1 through the left column, but $L_1$ occupies that position. In the second row $M_2$ cannot come from layer 3 either, since $R_3$ is fixed and non-pin. In the third row $M_1$ may come from layer 2 or 3, both with fixed non-pin cells on the right preventing descent. Therefore $M_1$ must stay in place. A Pin lifting a ground ordinary cell into $M_1$ would leave a pin at $M_0$, a contradiction.

Before Cut, $M_1$ can only be supported by the same-layer $L_1$, because $R_1$ is a pin and $M_0$ is empty. Thus $L_1$ is stationary. An extra ground crystal at $M_0$ is enclosed by retained cells on both sides and an ordinary cell above, and cannot be removed by fusion deletion. Any crystal filling a gap immediately below the high crystal would fuse with it. An additional ordinary cell or pin cannot disappear. An extra crystal at $M_2$ in the third row is supported by $M_1$ below. Any crystal on its right is retained. Any crystal on its left is the retained $L_2$ or fuses with $L_1=C$, and any crystal above it would fuse with the retained $M_4$. There is therefore no fusion deletion path for it either. Any non-pin cell to the left of the high crystal segment would survive with it, so the high group can only receive support from the right before the cut as well.

If Swap splits the three columns internally, its middle-column output loses all support for $M_1$ or the high crystal group, contradicting half-cut stability. If the three columns are in one outlet, the Cut argument applies. The lower input to Stack already contains the retained crystals and feed cannot enter below them. The low group is stationary, and old cells already attached beside the high crystal survive, leaving the pattern in the lower input. Crystallization cannot leave an empty ground cell and an isolated high crystal segment in the middle column. Basic feed has only one layer. Induction on the manufacturing tree excludes all three rows. Q.E.D.

### 3.3 Initial Screening Counts

At a fixed reflection, check each of the $69\,744$ keys. The rows below are disjoint, counting the first successful construction in table order. For 128 successful structures, Python additionally expanded the corners, scaffolding, swaps, final cut, and additions from basic feed and checked every output cell.

| Screening result | Structures |
|---|---:|
| High ordinary additions | 26,694 |
| Half cut triggered by a top crystal | 6,039 |
| Reverse lift of an ordinary pair | 1,776 |
| Reverse lift including next-layer material | 84 |
| Forbidden patterns | 4,576 |
| Passed to three-column projection closure | 30,575 |

### 3.4 Extended Final Cuts and Three-Column Projection Closure

#### 3.4.1 Search Space for Local Constructions

**Final cut across the assembly orientation.** Let $Q$ be the intended post-cut half. Each retained crystal occupies the same position in the preimage. Preserve $N/P$ order, labels, and the position above or below every retained crystal within each column, while allowing ordinary cells and pins to be raised. Other cells are empty or auxiliary crystals. Check $A$ in all columns and forbid fusion edges between auxiliary and retained crystals. If the lower or higher side alone can support all suspended middle-column groups, assemble across the seam separating that side from the other side. The halves contain an outer pillar, the side column, and the middle column, and the other side column, an outer pillar, and an empty column. Each outer pillar is full height. It contains a crystal at a layer with an auxiliary crystal on its side, and ordinary cells elsewhere. Both prepared halves are stable and pass peeling in one direction. Swap and cut the outer edge of $Q$, checking the actual result. The outer pillars trigger deletion of all auxiliary components connected to the outside. An auxiliary crystal disconnected from the outside can disappear only by shattering during descent. This covers both orientations and reverse lifts of multiple cells.

**Crystal-preserving prefixes and additions with outer pillars.** Truncate each column to a prefix preserving all crystals, then try one-sided peeling or the final cut above. Alternatively add an ordinary pillar of height $0$ through $5$ at each side of the projected prefix, and obtain the prefix and pillars along the cross-assembly cut orientation. Add new ordinary blocks and pins with internal supports in ascending order of layer. If a horizontal ordinary block lacks an internal support but reaches an end column, raise the adjacent outer pillar to just below that layer, then feed the block together with a new cell on the pillar. Pins can use only support in their own column. Try two initial outer-pillar heights and verify every step. A final cut removes the all-ordinary pillars. The target is stable, so removal preserves its cells and labels.

**Preparation with one pin operation.** In the `· · N · C` class with $(2,4)$, the candidate has ground pins at both sides. Shift everything above the target ground down by one layer to form the preimage, manufacture it by the cross-assembly final cut, then Pin and cut the target side. In the `· N · · C` class with $(1,4)$, also try keeping the middle ordinary cell at layer 1 of the preimage. Use a sacrificial ground crystal with two target ordinary cells above it in the left column, and place a full-height crystal tower outside it. Shift the right column's non-ground material down one layer as well. Pin deletes the ground crystal and outer tower, letting the left-middle ordinary pair land on the new ground pin. Check the exact Pin positions and post-cut output. This branch provides $14$ certificates among the remaining candidates, with $12$ for the first preimage and $2$ for ground-crystal release.

#### 3.4.2 Necessary Closure of Manufacturable Projections

Project onto any three consecutive columns, allowing cells outside the window. Exterior cells can support the edge columns, so enumeration includes unstable bare three-column projections. A suspended middle-column group with no lateral non-pin contact would remain an independent pure crystal group or single-layer ordinary group in the full shape. It would have no support, violating the [group support condition for true outputs](../../proofs/01-foundations.md#s01-07). Actual bidirectional failures can therefore be normalized by reflection according to the side supporting the low group.

Build a reverse graph. Each vertex is a normalized three-column projection with material classes $·,N,P,C$. A projection passing the middle-column support check in either direction may serve as a search terminal, as may a projection with no crystal above ground or no crystal at all. The reverse edges below may include extra candidates. The requirement is that each true manufacturing step has a projected edge or has already reached a terminal. Skip identity projections.

1. **Half cuts and swaps.** If Swap splits the window internally, the true output missing one side contains a suspended middle-column group without support, contradicting half-cut stability. Otherwise all three columns occur in one true post-cut half and must form a stable half there. Enumerate retained-side preimages by the order-preserving rules in 3.4.1. An auxiliary crystal component reaching outside the window must first touch an edge column. Each such component may be deleted before settling. In the actual source, any auxiliary crystal at the edge that is spared by fusion deletion must shatter when its mobile group falls. By the [mobile-crystal erasure lemma](../../proofs/02-four-quadrants.md#s02-13-h12), removing these crystals early preserves the stationary set and the ordinary landing heights. Interior crystals not touching the edge are settled normally. Filter by the exact Cut output and add the full three-column preimage with its original auxiliary crystals to the reverse graph.

2. **Stacking.** Old cells of a stable lower input survive, so reverse edges only enumerate column prefixes keeping all crystals. Each new pin needs a blocker immediately beneath it. A new ordinary block that does not touch ground, has no direct support inside the window, and has no cell at either window edge cannot use outside support and is excluded. Include all other cases. If the lower input is an unstable swap of aligned skeletons, the first triggered settling pass shatters every high crystal and the output is in the terminal class whose crystals are all at ground level.

3. **Pin operations.** Use the [order-preserving source relation](../../proofs/01-foundations.md#s01-13-h4) to enumerate column preimages. Retained crystals are one layer lower, ground pins determine old ground occupancy, and the old top layer may contain any material. Lift the old cells at the candidate source positions and temporarily erase auxiliary crystals. Mark as fixed or mobile according to whether lifted source and target height agree. Fixed cells must support one another within the window or receive exterior support through non-pin edge cells. Adjacent mobile ordinary cells at the same layer must fall together. They cannot adhere to fixed non-pin cells or be directly blocked by fixed cells. At their landings, mobile pins and ordinary blocks not reaching a window edge require ground or direct support inside the window. Search the auxiliary-crystal fusion edges from the old top layer and the two edge columns. Auxiliary crystals outside that reach cannot be deleted by top-contact fusion. If they adhere to fixed non-pin cells or have direct fixed support, they cannot shatter by falling and the preimage is excluded. Add every preimage passing these necessary conditions to the reverse graph.

Basic feed and crystallization do not produce a middle column failing both peeling directions. Rotation changes only the selected window and coloring leaves the material classes unchanged. Every actual recipe traced backward along its manufacturing tree therefore reaches a graph terminal. Compute the set of projections that reach a terminal. Those outside the set have no true manufacturing tree. This calculation allows extra outside support and uses only some necessary conditions on Pin for exclusion. For each key within the set, obtain an actual recipe using 3.4.1.

#### 3.4.3 Clusters and Completeness Check

The remaining candidates form $22$ clusters by $(a,b,M)$. Extended crystal-preserving prefix additions give $315$ certificates and cross-assembly final cuts add $3\,051$. For the remaining keys, projection closure visits $35\,477$ normalized projections. It excludes $24\,457$ target keys outside the closure. All $2\,752$ targets in the closure obtain certificates: $2\,651$ use a final cut to a stable prefix followed by additions, $87$ use prefix additions with outer pillars, and $14$ use a one-Pin preparation. The complete counts after the initial screening are below.

| Base-layer pair $(a,b)$ | After screening | Newly certified | Newly excluded | Unresolved |
|---|---:|---:|---:|---:|
| $(1,3)$ | 13,088 | 2,214 | 10,874 | 0 |
| $(1,4)$ | 10,308 | 3,348 | 6,960 | 0 |
| $(2,4)$ | 7,179 | 556 | 6,623 | 0 |
| Total | 30,575 | 6,118 | 24,457 | 0 |

Among the keys with $M_b=N,R_b=C$, $6\,755$ remain after screening. Obtain $1\,636$ certificates and exclude $5\,119$. For example, take the three columns `N N N C ·`, `· · N · N`, and `P P P N C` from ground upward. Solid prefixes under retained crystals on both sides fix all low cells. The layer-2 ordinary cell in the middle would adhere to the fixed left crystal if it came from layer 3. The layer-4 ordinary cell is already at the top. Neither gap can be connected outward to trigger fusion deletion, and stacking cannot insert either middle ordinary cell beside preset crystal. A Pin preimage would need to fit three ordinary cells below the left crystal lowered by a layer, which leaves too little room. Cut can only preserve the previous projection, and an internal swap loses support for one group. The structure is excluded.

Combining these counts with the initial screening gives $40\,711$ manufacturable and $29\,033$ non-manufacturable, with zero unresolved keys. At runtime enumerate only the local preimages of 3.4.1 and execute each actual cut, addition, or one-pin step. All three initial constructions lie in this range. The finite check certifies coverage. Runtime needs neither the projection closure nor a catalog of recipe keys.

## 4. Full-Shape Reverse Search and the Tight Two-Tail-Pin Bound

### 4.1 Exact Reverse Search in Three Cut Orientations

**Theorem 4.1 (Complete decision for stable and unstable targets).** Every unstable manufacturable target is a swap of two skeletons of the same orientation. Stable targets are decided by crystal-preserving prefixes, at most two pin inverse images, and true post-cut halves.

**Proof.** Identify unstable swaps of aligned skeletons directly. Make stable crystal-free targets by layers. For other stable targets, search backward with $0,1,2$ tail pins, using at most one when layer 4 has no retained crystal. The [tight tail-pin bound](../../proofs/07-reductions.md#s07-14-five) supplies a target requiring two. In every reverse run enumerate crystal-preserving column prefixes. First force in any added block without direct support and then enumerate optional column tops. Stack adds to a stable prefix and preserves its crystals. If the original swap starting state is an unstable variant of $V_3$, a stable finished target has a [zero-tail-pin replacement with a stable starting state](../../proofs/04-stacking.md#s04-21). Hence only stable swap starting states need checking. Pin outputs always lie in $\mathcal K$. Enumerate inverse images by columnwise order-preserving sources and exact settling.

At a starting state, check the true halves for each of three orientations using column condition $A$, stability, one-sided peeling, and the constructions of Section 3.4.1. Halves containing pin-free cycles serve directly in stable starting states using the safe addition result. A successful search expands the two halves and each tail segment, retaining target labels. For pin inverse images use the [maximal upper-layer crystal and contact-set criterion](../../proofs/02-four-quadrants.md#s02-06). For fixed lower four layers, first check the largest permitted crystal mask at the top, then recover smaller masks that pass the contact condition, with their empty cells, ordinary cells, and pins. If crystals restored by a smaller mask have no direct support from or adhesion to stationary cells, they still shatter by the [pin support result for six columns and five layers](../../proofs/04-stacking.md#s04-21), with the same landings for surviving blocks. Each recovered state still needs a manufacturing tree. Q.E.D.

### 4.2 Tail-Pin Upper Bound and a Target Attaining Two

**Theorem 4.2 (Tight tail-pin bound).** The worst-case minimum is exactly two tail pins. At most one is needed when layer 4 contains no retained crystal.

**Proof.** The prefix lemma of Paper I replaces four or more tail pins by zero. With exactly three pins the retained crystals originate only at layers 0 and 1. Low crystals adjacent to retained ones cannot be deleted separately, so at most two top-contact events delete low crystal. Use independent towers timed to the original top contacts to replay low deletion, and move one lift into the starting preparation. Preset each earlier first landing in the low part or supply one additional ground pin. Feed entering the low prefix is stacked at the same landing heights. The two preparation halves have only one possibly suspended middle-column ordinary cell, so at least one peeling direction constructs them.

If target layer 4 contains no crystal, a route with at most two pins likewise needs to replay retained crystals only from layers 0 and 1. With a time slot free of low deletion, apply the preceding rewrite. Otherwise let $q_0$ hold a layer-1 retained crystal and reflect so that $q_2$ is deleted first and $q_4$ later. The standard form $X_1$ after the first pin has within-column support in layers 0 and 1. The only layer-2 anchors are crystals at $q_0,q_4$. Divide along $(q_5,q_0,q_1)/(q_2,q_3,q_4)$ to keep each anchor in its own half. The late tower at $q_4$ is one layer taller than in the four-layer case and has the same support below. Manufacture both halves, continue with the feed and final pin after $X_1$, and add the high ordinary cells and pins last. Example 4.3 supplies the lower bound of two. Q.E.D.

**Example 4.3 (Two-pin lower bound for six quadrants).** Three-column halves let the four-quadrant construction retain one more low crystal column and one more high ordinary column. Take the starting state $D$ below. Two consecutive Pin operations produce $T$.

```text
D = --CuCuCu----:Cucrcr------:cr----crCuCu:------crP---:------crCu--
T = --P-P-P-----:--P-P-P-----:--CuCuCu----:Cucrcr------:cr------CuCu
```

**Proof.** Use the cut orientation $(q_0,q_1,q_2)/(q_3,q_4,q_5)$ for $D$. The first half remains supported by the ground cells of $q_1,q_2$ after the cut. In the second half a layer-4 ordinary cell, a layer-3 pin, and the crystal pillar suspended at layer 2 form a support cycle. Each half admits one-sided peeling. The first pin removes the crystal pillar, and the high ordinary cells of $q_4,q_5$ rise to layer 3 and attach across the ring edge to the retained crystal at $q_0$. The second pin truncates the old high pin and preserves within-column support at the two low layers, giving $T$.

By Theorem 2.1, an unstable swap starting state loses every high crystal on the first operation. A single pin could then never produce crystals at layers 3 and 4 of $T$. It remains to exclude stable starting states. With zero pins, the ordinary cell in $q_0$ below its crystal and the high ordinary block in $q_4,q_5$ lacking direct support must be preset. The low cell needs the crystal in $q_1$ and the high block needs the crystal in $q_0$. The four columns cannot fit within one three-column half.

Let $W$ be the sole Pin input. The low ordinary cell in $q_0$ must come from layer 2 and the high ordinary cells in $q_4,q_5$ from layer 3. They stay fixed after lifting. In $W$, no ordinary cells or pins lie below them, since they would survive as excess cells. Crystals there would violate the gap invariant below crystals. Layer 3 of $q_1,q_2$ cannot contain crystal, as it would fuse with a retained crystal, or an ordinary cell or pin, which would remain in an empty target site. Layer 2 of $q_3$ cannot contain crystal or ordinary material, because it would be kept by fusion or ordinary adhesion, respectively. A layer-3 ordinary cell would likewise adhere to the fixed ordinary cell in $q_4$ and survive. If an auxiliary crystal occupies that layer, it cannot be supported by a layer-2 pin, since the continuous bottom pin prefix plus the new ground pin exceeds the two pins in the target.

These conditions force the low ordinary cell of $q_0$ and the high ordinary cells of $q_4,q_5$ to be preset in the swap output. If the last two columns and $q_0$ lie in one half, they fill its three columns and the low ordinary cell lacks support from $q_1$. Every other orientation leaves at least one high ordinary cell in the other half. It can only be supported there by an auxiliary crystal at layer 3 of $q_3$. The cell immediately below that crystal is empty, and attached cells above have no independent supports. This half fails to remain stationary during the cut. All orientations are excluded. Q.E.D.

### 4.3 Cell-by-Cell Verification

Python checked the production constructor on each of the $69\,744$ normalized keys. All $6\,118$ additional positive cases have actual recipes. From basic feed, it replayed $192$ oriented halves outside $\mathcal{K}$ and the corresponding $192$ unstable full shapes made with the same orientation. It also checked $86$ reflection and alternate-label examples among the newly certified keys, including all $14$ one-pin preparation cases. The complete solver entry point checked $50$ stable examples and $5$ non-manufacturable ones.

For the two-pin lower bound in Example 4.3, reverse search exhausted $4$ crystal-preserving stacking prefixes and $1\,536$ physical one-pin preimages. The two-pin manufacturing tree has $181$ steps. The low-origin reduction replayed $600$ six-quadrant recipes rewritten from two pins to one, covering both low-crystal deletion orders.

## References and Proof Volume Index

| Scope in this paper | Full proofs |
|---|---|
| Skeletons and unstable swaps | [03-13 Skeletons with pin-free cycles](../../proofs/03-general-construction.md#s03-13), [03-02 Raw unstable swap outputs](../../proofs/03-general-construction.md#s03-02) |
| Stacking and complete coverage | [04-21 Five-layer stack reduction](../../proofs/04-stacking.md#s04-21), [04-02 Safe additions](../../proofs/04-stacking.md#s04-02), [04-04 Additions after settling](../../proofs/04-stacking.md#s04-04), [03-01 Closure coverage](../../proofs/03-general-construction.md#s03-01) |
| Half and full-shape decision | [03-14 Three-column halves and full shapes](../../proofs/03-general-construction.md#s03-14), [03-14 Final cuts and projection closure](../../proofs/03-general-construction.md#s03-14-closure), [07-14 Tight five-layer tail-pin bound](../../proofs/07-reductions.md#s07-14-five) |
