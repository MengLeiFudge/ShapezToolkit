# TMAM Theory II: Four-Quadrant Synthesis at Four Layers, Five Layers, and Arbitrary Height

**Abstract.** At four layers, column conditions and stability suffice to decide two-column halves. The worst-case minimum for a full shape is one tail pin. At five layers, halves also admit local constructions. The tight tail-pin bound is two, or at most one when layer 4 has no retained crystal. At arbitrary shared height, a criterion for columns with support pillars and at most one reverse lift of an ordinary pair give a complete reverse search without a catalog.

**Keywords:** four quadrants, half shapes, column invariants, stack reduction, tail pins

## 1. Minimal Criterion for Four Quadrants and Four Layers

This paper uses the materials, cell positions, and settling rules of Paper I. Preparation and the finished shape share the height cap $H$. The tail begins at the final swap output. For an empty side, use an input whose corresponding cut output is empty. Ordinary shapes, pins, and crystals are denoted by $N,P,C$, respectively.

**Definition 1.1 (Column condition $A$).** A pin touches ground or has direct support beneath it. Every pin below the highest crystal lies in the grounded pin prefix. When the base of a crystal segment has a gap beneath it, the nearest occupied cell below is ordinary. A gap between consecutive crystals requires at least two ordinary cells between them and an occupied cell immediately above the lower crystal.

**Theorem 1.2 (Two-column halves at four layers).** Two adjacent columns can be obtained by a true cut if and only if each satisfies $A$ and the half is stable.

**Proof.** Necessity follows from the column invariants and narrow-strip stability in Paper I. For sufficiency, manufacture the two target columns independently, each with an outward ordinary support pillar. A crystal base with a gap at layer 3 cannot start a run of three crystals within the height cap. When there is neither a bottom pin nor room for two empty cells below the lowest crystal, an ordinary cell at layer 0 gives an endpoint for restoration. A gap between two crystals in one column requires at least two further ordinary cells, which cannot fit at four layers. Thus every gap can be restored within its own column with a pillar. A joint reverse lift would require a fixed group at layer 2 or higher whose suspended pin cycle spans at least three layers, again exceeding the cap. Swap the two columns with their pillars and cut away the non-crystal helpers along the outer edges. The two target columns are internally supported and retain their positions. See `02-11` in the index for the specific lifting and cutting steps. Q.E.D.

**Theorem 1.3 (Full shapes and tail pins at four layers).** Exhausting the inverse images with zero or one tail pin in both cut orientations decides manufacturability and returns a recipe. One tail pin is the tight bound.

**Proof.** The four-layer support closure in Paper I permits layer-by-layer addition of ordinary blocks and pins to a stable lower input. In reverse, enumerate the column prefixes retaining every crystal. Generate pre-pin states by lowering retained crystals by one layer and preserving the within-column order of ordinary cells and pins. Verify every step against the actual physical output and apply Theorem 1.2 at each starting state. If all retained crystals originate at the ground of the starting state, Theorem 5.10 of Paper I gives a zero-tail-pin replacement. In a two-pin route the surviving crystals can come only from original layers 0 and 1. If layer 1 contains a retained crystal, only its opposite column can contain a separate crystal that will be deleted. Low crystals can therefore be deleted in at most one time slot. Move a lift without low crystal deletion into half preparation. Raise the low part by one layer, add bottom pins according to original occupancy, preset cells whose first landing has already taken place on the ground, and select temporary tower heights for the remaining time slots. Each column is continuous below its crystals, low support from neighboring cells is retained, and both new halves are manufacturable. Replay the remaining landings to obtain a one-tail-pin route.

The example uses a temporary crystal tower filling all four layers of $q_2$. After the pin operation the ordinary cells in $q_1,q_3$ are supported by the crystal in $q_0$. A zero-pin starting state must preset both upper ordinary cells, because each lacks a direct support and later feed cannot attach them above an old crystal. Either cut orientation can retain only one of them. Q.E.D.

```text
D = Cu--cr--:crCucrCu:----cr--:----cr--
T = P---P---:Cu------:crCu--Cu
```

## 2. Local Halves and Full-Shape Reverse Search at Five Layers

### 2.1 Lower-Input Support, Stacking Runs, and Pin Inverse Images

The four-quadrant support closure of Paper I puts every node of the manufacturing tree in $\mathcal{K}$, so all lower inputs are stable. Layers below are numbered $0,\ldots,4$ and the set of legal outputs is $\mathcal{R}(4,5)$.

#### 2.1.1 Exact Landing Heights of Basic Blocks

Let the lower input satisfy $D \in \mathcal{K}$. Write $h_D(q)$ for the column top and use $-1$ for an empty column. A horizontal ordinary block or a single pin stacked on the column set $J$ lands at

$$
z=1+\max_{q\in J}h_D(q).
$$

If $z\ge5$, truncation removes the entire block. At a fixed orientation let $S(D,T)$ mean that a finite sequence of basic stacking operations manufactures $T$ from $D$, including the empty sequence.

**Theorem 2.1 (Stacking run criterion).** $S(D,T)$ holds if and only if all old positions and labels are preserved, every added cell is ordinary or a pin and lies above its original column top, and each horizontal ordinary block or single pin formed from added cells alone either touches ground or has at least one cell with direct support in the target.

**Proof.** Since $D \in \mathcal{K}$, old cells remain stationary. Upper-feed crystals shatter when they first move, and the others remain above the height cap. Thus even a complex stack adds only ordinary blocks and pins falling from above the original column tops. Their supports lie one layer lower and survive truncation. Conversely, feed the basic blocks in increasing order of target height. Each intended support is already in place, so the landing formula gives the specified height. Distinct blocks at one layer share no columns. Induction over the layers yields $T$ in at most twenty effective additions. Q.E.D.

**Corollary 2.2 (Reverse truncation).** The old cells of each column form a prefix of that target column. Five layers and the empty prefix give at most six truncation positions, so there are at most $6^4=1296$ old shapes to check. Retention of crystals, manufacturability of the old shape, and Theorem 2.1 reduce this set further.

#### 2.1.2 Three Sources of Deletion in a Pin Operation

Let $\Pi(D)$ denote the result of an actual pin operation. The old top layer is truncated first, and lower crystals fused to top-layer crystals are also deleted. The remaining cells are raised, pins are added according to the old ground occupancy, and settling is performed. Crystals in initially mobile groups can also shatter on their first descent. Reverse reconstruction must therefore account for top truncation, fusion deletion, and shattering during descent.

**Proposition 2.3 (Finite generation of manufacturable pre-pin states).** The target ground pins occupy exactly the columns occupied at the input ground. Each target crystal requires a source crystal one layer lower in its column. After removing new pins, the retained ordinary cells and pins in each column correspond, in order, to ordinary cells and pins in its original layers 0 through 3.

**Proof.** Retained crystals never descend and rise exactly one layer per pin operation. Old ordinary cells and pins within the cap survive shattering and can only descend in their own column. Assign their source heights $r$ in within-column order, requiring their targets to lie no higher than $r+1$. Fill each remaining low cell with either an empty site or a sacrificial crystal, and try all four materials at each old top-layer position. Filter by the original ground mask and the exact equality $\Pi(D)=T$. This generates every true preimage. The forward equality and a manufacturing certificate for the preimage give sufficiency. There are at most 32 choices for the low part of each column and four choices at its top, giving at most $32^4\,4^4=2^{28}$ in total. Q.E.D.

#### 2.1.3 Two Kinds of Crystal Loss in a Single Pin Operation

Top-contact fusion deletion and shattering during gravitational descent can remove separate crystal components in one pin operation. With 0-indexed layers $z \in \{0, \dots, 4\}$ and columns $q_0 \sim q_3$, consider the following compact manufacturable preimage $D$.

```text
 z   q0 q1 q2 q3
 4    C  N  N  N
 3    C  N  C  N
 2    C  N  N  N
 1    C  C  C  C
 0    C  N  N  N
```

In $D$, the five-layer crystal tower at $q_0$ and the full crystal row at $z = 1$ form the fusion group $E$, which is deleted because it touches the highest layer $z = 4$. The isolated crystal at $(3, q_2)$ is separated by the surrounding ordinary cells $N$ and lies outside $E$. The other three $N$ cells of the original top layer $z = 4$ are truncated directly.

The surviving cells all rise one layer, and new pins $P$ fill all four columns at $z = 0$. The four new pins at $z = 0$ and the ordinary cells of $q_1 \sim q_3$ at $z = 1$ form the grounded stationary set $F$. The horizontal ordinary triple raised to $z = 3$ and the mixed `N-C-N` group raised to $z = 4$ both lie outside $F$ because $z = 2$ is empty. The ordinary triple falls together to $z = 2$. When the mixed group starts to descend, the crystal at $(4, q_2)$ shatters. Its ordinary cells at $q_1, q_3$ each fall to $z = 3$. The resulting $\Pi(D)$ is shown below.

```text
 z   q0 q1 q2 q3
 3    .  N  .  N
 2    .  N  N  N
 1    .  N  N  N
 0    P  P  P  P
```

This example includes top-layer truncation, fusion deletion across layers, shattering outside that fusion group, and movement of ordinary cells. Reverse enumeration that restores only the top-contact fusion group $E$ and ignores shattering outside the stationary set $F$ misses the legal preimage $D$.

### 2.2 Local Decision for Two-Column Halves

**Theorem 2.4 (True post-cut halves through five layers).** Two adjacent columns can be obtained by a half cut if and only if both satisfy $A$ and the combined target is stable.

**Proof.** The local conditions on pins and crystals follow from the column invariants of Paper I. True two-column cut outputs are stable. For the converse, manufacture the two given columns and their outward non-crystal support pillars independently. Gaps beneath crystals can be filled with sacrificial crystals and cleared by cutting away an outer trigger pillar. If an ordinary cell must descend to a suspended position, only one gap may need restoration at five layers. A full-height crystal tower on the opposite side triggers top-contact deletion and transfers support. The endpoints of the gap determine the two corner constructions. Swap the corners together and remove the two outer pillars. The target already has internal support, so settling preserves it. When only one column is needed, cut away its helper directly. See `02-03` in the reference index for the column-by-column construction. Q.E.D.

An earlier existence proof repeatedly registered true post-cut halves over a domain of $4^{10}$ material encodings. The local criterion constructs only the halves needed during reverse search.

### 2.3 Full-Shape Reverse Search and the Two-Tail-Pin Bound

**Theorem 2.5 (Complete synthesis for four quadrants and five layers).** For a nonempty target $T$ with legal material labels, a finite algorithm returns a manufacturing tree producing $T$ cell for cell exactly when $T$ is manufacturable.

**Proof.** Follow the main branch of the manufacturing tree back to the last half cut, swap, basic feed, or crystallization, and use it to obtain a swap starting state. The halves of a basic layer or compact crystallized shape can be prepared separately. Theorem 2.1 reduces each later stacking run. Work backward from the target using crystal-preserving column prefixes, then enumerate exact pin inverse images by Proposition 2.3. At a starting state, check the actual halves for both cut orientations. Theorem 2.4 gives manufacturing certificates. The prefixes and inverse images are finite and the origins of retained crystals bound the depth. Each successful branch executes forward from the basic halves and retains the labels. A crystal-free target is checked for support and constructed layer by layer. Q.E.D.

**Theorem 2.6 (Tight tail-pin bound at five layers).** For four quadrants and five layers the worst-case minimum is two tail pins. At most one is needed when layer 4 contains no retained crystal.

**Proof.** Theorem 5.10 of Paper I gives a zero-pin replacement for four or more tail pins or when all retained crystals originate at the starting ground. With exactly three pins, all retained crystals originate at layers 0 and 1. A retained layer-1 crystal cannot have a crystal to be deleted on either side, so low crystal deletion occupies at most one time slot. Move the old low part and a lift without low crystal deletion into half preparation. Preset earlier landings and set the deletion tower to the height required by the new time slot. Within-column supports and surviving same-layer neighbors keep both halves stable, so Theorem 2.4 applies. When target layer 4 has no crystal and the original tail uses two pins, retained crystals again originate at layers 0 and 1. Remove one time slot by the same argument and add the upper ordinary cells and pins last. The construction in Section 2.5 with a gap and pin cycle attains the lower bound. See `07-14` in the index for the full rewrite. Q.E.D.

**Corollary 2.7 (Tail-pin search depth for full shapes).** Check both cut orientations for direct addition to the starting state. If both fail, try one pin and then two. The second pin only needs to be checked when layer 4 contains crystal.

### 2.4 Necessity of One Tail Pin

**Example 2.8 (Two ordinary cells that no cut orientation can retain together).** The five-layer preparation and the target after one pin operation are given below. Shape codes list layers from ground upward.

```text
D = Cu--cr--:crCucrCu:----cr--:----cr--:----cr--
T = P---P---:Cu------:crCu--Cu
```

| 0-indexed layer $z$ | $q_0$ | $q_1$ | $q_2$ | $q_3$ |
|---|---|---|---|---|
| $2$ | $C$ | $N$ | Empty | $N$ |
| $1$ | $N$ | Empty | Empty | Empty |
| $0$ | $P$ | Empty | $P$ | Empty |

In the preparation $D$, a ground ordinary cell supports the $q_0, q_1$ half, and a continuous grounded five-layer crystal tower supports the $q_2, q_3$ half. Both halves can be manufactured independently. A pin operation removes the tower in $q_2$. An ordinary cell separates the crystal at $(1, q_0)$ from the deleted tower. The original ground occupancy adds one pin in each of $q_0, q_2$, and the remaining material rises to give $T$ exactly.

**Proof.** Suppose that a swap of two post-cut halves followed only by basic stacking gives $T$. The layer-$2$ crystal at $(2, q_0)$ must already be in the swap output, as must the material below it in its column, since subsequent feed cannot pass through the crystal. The ordinary cells at $(2, q_1)$ and $(2, q_3)$ each have an empty cell immediately below them. As added cells they would be nonadjacent and lack direct support, violating Theorem 2.1. Both must therefore be preset. Either cut orientation places the crystal at $(2, q_0)$ in the same half as only one of these cells, and the ordinary cell on the other side would fall alone during the cut. This contradiction shows that $T$ requires at least one tail pin. Q.E.D.

### 2.5 Lower Bound of Two Tail Pins

**Example 2.9 (Deleting a tower supported by a pin cycle first).** The starting state and target are given below.

```text
D = --CuCu--:Cucr----:cr--crCu:----crP-:----crCu
T = --P-P---:--P-P---:--CuCu--:Cucr----:cr----Cu
```

**Proof.** Obtain $D$ by swapping the halves $q_0,q_1$ and $q_2,q_3$. The ground cell and layer-1 crystal in $q_1$ support the left half. The crystal tower in the right half has an empty cell beneath it and is held by a cycle involving two ordinary cells and a pin in $q_3$. Both halves pass Theorem 2.4. The first pin operation deletes the crystal tower. The ordinary cell in layer 2 of $q_3$ rises and attaches to the retained crystal in $q_0$. The second operation truncates the original pin, raises the remaining cells, and adds another ground pin in each of $q_1,q_2$, giving $T$.

With zero pins, the ordinary cell below the crystal in $q_0$ is already in the starting state. The top ordinary cell in $q_3$ has no direct support and also has to be preset. Together they require $q_0$ to be in the same half as $q_1$ and $q_3$, exceeding the half width.

Let $W$ be the input to a single pin operation. Both target crystals are one layer lower there. The ordinary cell in $q_0$ must come from layer 2 and the one in $q_3$ from layer 3. Both remain fixed after the lift. In $W$ the ground of these columns is empty. An ordinary cell or pin lower than either source would survive as an extra cell, while a crystal would violate the invariant for gaps below crystals. At layer 3 of $q_1$, a crystal would fuse with the retained crystal and survive. An ordinary cell or pin could not pass through the retained crystal and would also survive outside the target. This cell must be empty.

A crystal at layer 2 of $q_2$ would fuse with the crystal in $q_1$. An ordinary cell there would adhere and remain in an empty target site. An ordinary cell at layer 3 of $q_2$ would likewise attach to the fixed ordinary cell in $q_3$. An auxiliary crystal there cannot have a pin directly below it, since the old pin prefix and the new ground pin would total at least four. Thus neither target ordinary cell in $W$ can come from upper feed, and both are preset in the swap output. If $q_0,q_3$ are in one half, the layer-2 ordinary cell in $q_0$ lacks support from $q_1$. If $q_0,q_1$ are in one half, the layer-3 ordinary cell in $q_3$ can only use an auxiliary crystal in $q_2$. The cell beneath it is empty and any attached layer-4 cell has no independent support. Neither orientation can be obtained by a true cut. Q.E.D.

Complete reverse search in Python exhausted zero and one pin and found a two-pin manufacturing tree with $105$ steps. It also replayed $300$ low-origin recipes rewritten from two pins to one.

## 3. Four Quadrants at Arbitrary Height

### 3.1 Columns with Ordinary Pillars and the Two Half Preimages

A half cut at $n\ge6$ can retain three columns, namely the main column with an inner and an outer helper. Four quadrants ($n=4$) can retain only two and lack room for the outer trigger pillar, but all legal outputs still belong to the pin-cycle support class $\mathcal{K}$ of Paper I. The output of a column construction is the target column next to an all-ordinary pillar. Condition $D$ is the presence of at least one of three bottom resources: a crystal-free column, a ground pin, or at least two empty cells below the lowest crystal. Condition $E$ gives an endpoint for each crystal segment. If the cell directly beneath the segment is empty, then either the segment begins with three or more consecutive crystals or a vertically adjacent ordinary pair lies strictly between its base and the nearest crystal below. If no lower crystal exists, a ground ordinary cell may also serve as the endpoint.

**Theorem 3.1 (Column-and-pillar and half criteria).** A column can be manufactured with an ordinary support pillar in four quadrants if and only if it satisfies $A$ and at least one of $D, E$. For a specified half of two adjacent columns, there are exactly two kinds of candidate preimages to check.

1. If both columns pass the column-and-pillar criterion independently and the target half stays stable after removing the outer pillars, use the two target columns directly.
2. If both columns contain crystals and their highest crystals lie at different heights, take the maximal adhesive group containing the lower of those two crystals. Let its bottom layer be $m$. Find the highest occupied layer $r$ below it. Require a horizontal ordinary pair in that layer, $r+1<m$, and two empty cells at layer $m-1$. Raise the pair to $m-1$ and check that both columns can be made independently and that a single joint descent restores the target exactly.

**Proof outline.** With a bottom resource, one pin operation restores the raised ordinary cells together. Preliminary descents and final steps all fit within the same cap. Without a bottom resource, a weak descent must encounter a support, or a cycle formed by three crystals and pins must set the stopping height. Condition $E$ gives a recursive endpoint for each segment. In the assembly of two columns, an ordinary cell falling alone after a cut leaves a support in its own column. Thus only a horizontal ordinary pair can remove an original endpoint of a column. The fixed group above it is suspended by an internal pin cycle. The groups in two columns have disjoint height intervals, so every lost endpoint corresponds to the bottom of the same group. This determines the unique reverse lift in the second candidate. If either candidate passes, manufacture the columns with outward pillars, swap them together, and cut away both pillars to let the retained columns settle jointly. Apply the criterion at both possible orientations to check swap origins for a divisible full shape. The reference index gives the full induction on manufacturing trees and temporary-crystal elimination (`02-11` through `02-14`). Q.E.D.

### 3.2 Crystal-Preserving Prefixes and Bounded Tail-Pin Search

**Theorem 3.2.** In four quadrants at arbitrary shared height cap $H\ge2$, reversing from the target to manufacturable swap starting states gives a complete decision. Let $h_{\min},h_{\max}$ be the lowest and highest crystal layers of a crystal-bearing target. In crystal-bearing column $q$, let $c_q$ be its lowest crystal layer, let $m_q$ be the number of ordinary cells below it, and set $\delta_q=1$ if a gap also occurs there, or zero otherwise. The required tail-pin search depth is at most

$$
\min(h_{\min},\max(0,h_{\max}-1),\min_q(c_q-m_q-\delta_q)).
$$

**Proof.** The four-quadrant support closure of Paper I extends Theorem 2.1 to arbitrary height, so each reverse stacking run tries at most $(H+1)^4$ column-prefix combinations. The reverse pin step still uses Proposition 2.3 to restore ordinary cells and pins in column order and insert candidate auxiliary crystals. Any auxiliary crystal adjacent to a required retained crystal would survive with it, so exclude such positions. Check every inverse image by exact forward equality. At depth zero, use the arbitrary-height zero-tail-pin closure and Theorem 3.1 to validate both true post-cut halves.

The main branch of any manufacturing tree can be expressed from a legal swap starting state obtained from basic feed, crystallization, a half cut, or a swap. Crystals then preserve their positions or rise one layer per pin operation. Column counts give the bound $c_q-m_q-\delta_q$. If the pin count equals the highest crystal layer, all retained crystals originally touched ground, and Theorem 5.10 of Paper I gives a zero-tail-pin replacement. Enumeration therefore covers the required depths. A successful branch executes step by step from true post-cut halves and supplies the manufacturing tree. Q.E.D.

## References and Proof Volume Index

| Scope in this paper | Full proofs |
|---|---|
| Four-layer criterion and tight bound | [07-14 Four-layer tail pins and low-region rewrite](../../proofs/07-reductions.md#s07-14-four), [02-08 One-tail-pin witness](../../proofs/02-four-quadrants.md#s02-08) |
| Stacking and pin inverse images | [01-11 Stack reduction](../../proofs/01-foundations.md#s01-11), [01-12 Four-quadrant support closure](../../proofs/01-foundations.md#s01-12), [01-13 Pin inverse images](../../proofs/01-foundations.md#s01-13) |
| Five-layer halves, coverage, and the two-pin bound | [02-03 Local construction of five-layer halves](../../proofs/02-four-quadrants.md#s02-03), [02-01 Complete coverage](../../proofs/02-four-quadrants.md#s02-01), [07-14 Tight five-layer bound and two-pin witnesses](../../proofs/07-reductions.md#s07-14-five) |
| Columns and full shapes at arbitrary height | [02-11 Columns with pillars](../../proofs/02-four-quadrants.md#s02-11), [02-12 Necessary half candidates](../../proofs/02-four-quadrants.md#s02-12), [02-13 Two-column preimages](../../proofs/02-four-quadrants.md#s02-13), [02-14 Zero-tail-pin starting states](../../proofs/02-four-quadrants.md#s02-14), [02-16 Full-shape reverse search](../../proofs/02-four-quadrants.md#s02-16) |
