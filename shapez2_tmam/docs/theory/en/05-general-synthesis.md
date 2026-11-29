# TMAM Theory V: Synthesis by Stability Regime at Arbitrary Width and Height

**Abstract.** One, two, three, and five quadrants give small-width boundaries. At odd widths the halves are unequal and merge in their original coordinates. A necessary and sufficient criterion decides four-layer mixed strips with two continuous rows, and stable seams decompose halves into narrow pieces. At fixed height, cross-column relations support bounded four-layer tail inversion. Five-layer Pin always produces stable outputs, with pin-free cycles that wind around the ring possible from twelve quadrants onward at even widths. One pure settlement stabilizes every legal five-layer shape at even widths, and basic additions, two-layer feeds, and pure-crystal triggers reproduce stacking tails. At general heights, joint closure of true halves and exact upper-feed summaries gives a finite decision procedure, while surviving crystals give exact equivalence classes of pre-cut inputs.

**Keywords:** arbitrary quadrant count, mixed strips, finite state, pure settlement, joint closure, pre-cut equivalence

## 1. Direct Constructions at Small Widths

**Proposition 1.1 (One quadrant).** Applying the same integer split at $n=1$ gives an empty short outlet and a one-column long outlet. A nonempty state is manufacturable exactly when it is a continuous grounded pillar and all pins below its highest crystal are in the bottom pin prefix. Necessity follows from single-column gravity and $\mathcal{Q}$. For sufficiency, build the compact $N/C$ core through the highest crystal layer, add the pin prefix with successive Pin operations, and stack the $N/P$ cells above the crystals one at a time. Each crystallization converts only the newly added pin to crystal. Stack crystal-free pillars directly.

**Theorem 1.2 (Direct synthesis at two quadrants).** At $n=2$ and $H\ge2$, manufacturability is equivalent to stability together with two additional conditions for crystal-bearing targets. They satisfy $\mathcal{Q}$, and after truncating above the highest crystal anywhere in the shape, every nonempty column is a continuous grounded prefix.

**Proof outline.** Distinct non-pin groups in two columns have disjoint height intervals, so there is no pin-free cycle and true outputs belong to $\mathcal{K}$. In a pin operation, all sites at the layer of a retained crystal are in its column or adjacent to it. This blocks any auxiliary-crystal deletion path from below that layer to the top. The highest retained crystal also blocks falling feed spanning the two columns. Induction on operations thus preserves or extends each grounded prefix at and below the highest crystal layer. In reverse, build the two pillars independently using the prefix condition and $\mathcal{Q}$, swap them together, and add the ordinary cells and pins above the highest crystal in layer order. Build crystal-free targets directly by layers. This uses $O(H)$ steps. The complete induction is given under `03-05` in the reference index. Q.E.D.

**Corollary 1.3 (Single-layer boundary).** At $H=1$ every legal nonempty one-layer target is manufacturable. For even widths use equal cuts and swaps. For odd widths use the intersection of long halves from Section 2. Supply ordinary cells and pins directly. To obtain a single crystal, crystallize a layer with one pin and ordinary feed elsewhere, then extract the crystal by cutting. Each column touches ground. Cut and swap in target column order, with one layer throughout preparation and in the product and zero pin operations.

## 2. Unequal Halves in Original Coordinates at Odd Widths

Let $n=2k+1\ge3$, allow integer column rotations, and keep the adhesion, settling, pin, and feed rules of Paper I. One side of the cut retains $q_0\dots q_{k-1}$ and the other retains $q_k\dots q_{2k}$. Both outlets use the original $n$ column coordinates. Swap takes the two complementary true post-cut outputs and merges them in place. In Shapez 2 `1.2.0-rc3`, this corresponds to the calculation `PartCount / 2` in `ShapeOperationCut.ExecuteInternal` and the merge of the two sets of original coordinate references in `ShapeOperationSwapHalves.MergeHalves`.

### 2.1 In-Place Assembly and Manufacturing

Cutting deletes cells and the remaining cells can only move downward. This preserves the order, crystal fusion, and direct support properties used for the column invariants. Swap retains each side's columns in place, so the proofs of the column invariants still apply. The formulas for one settling pass, Pin, and Stack depend only on cyclic adjacency and positions within columns and still apply.

To extract a specified column, take two long halves of width $k+1$ extending in opposite directions from that column as an endpoint. Their intersection contains just that column. Ordinary helper pillars do not participate in crystal fusion, so a compact pillar can be made as in the even case and extracted by two half cuts. A consecutive segment can be joined to an added pillar along the seam between them, placing the segment on the side wide enough to contain it. Preparing the two complementary pieces and swapping in place completes the ring. This gives same-height recipes for any single compact pillar, compact crystallized seeds, and every legal single-layer target.

At three quadrants every pair of columns is adjacent in the ring. All non-pin cells of one layer lie in one group, and distinct non-pin groups have disjoint height intervals, so a support cycle must include a pin. Cut and Pin settle using the maximal stationary groups and output shapes in $\mathcal{K}$. Swap preserves ground support or pin cycles from either half, and Stack preserves $\mathcal{K}$. Thus every manufacturable output at three quadrants is stable at any height. Basic blocks can replace complex stacks on these lower inputs.

### 2.2 The Five-Quadrant Boundary and Extension to Greater Widths

At odd widths with $n\le7$, both halves have at most four columns, and every true cut output is stable. A side of width at least five accommodates the [six-layer instability construction](../../proofs/06-forced-words.md#s06-19-h6), so nine is the smallest odd quadrant count that permits an unstable true post-cut half.

At $n\ge7$, both outlets have room for three columns. In three-column release with helpers, the first cut retains the three required pillars next to the trigger side, discarding the outer trigger pillar. The next cut retains the main column and permanent helper. Rotations align the seams. The four preparation pillars can first be made in two adjacent pairs, then swapped along the seam between the pairs. When peeling a half of width $w$, keep the next piece of scaffolding on the side of width $w$ and place the column being restored and its outward helper on the complementary side. Finally cut back to the target half of width $w$. Local support and crystal deletion at each step follow the even-width construction. This manufactures the five-column long half in the six-layer counterexample. It also manufactures interlocking three-layer crystal spines of widths $k$ and $k+1$, which can be swapped into the [unstable five-layer full shape](../../proofs/06-forced-words.md#s06-19-h6).

**Five-quadrant boundary.** Every swap output at five quadrants is stable at any height. The short side has only two columns, so distinct non-pin groups have disjoint height intervals and the stable short half lies in $\mathcal K$. The long side has only three columns and is stable after a true cut. If a pin-free cycle in the long half is joined through the short half, the combined group inherits its ground or pin support. Long-half groups without such a path keep their original cycles.

The long five-quadrant half can already leave $\mathcal K$ at $H=5$. Place compact pillars `C N C C C`, `C`, and `N P N N N` in $q_0,q_1,q_4$. Retain the short side $\{q_4,q_0\}$, deleting the ground crystal of $q_0$ across the seam. The low ordinary cell in $q_0$ lands at ground, while its high crystal segment remains supported through $q_4$. Swap this short half with the crystal-free long half on $\{q_1,q_2,q_3\}$. Column $q_3$ is a continuous ordinary pillar of full height. Place ordinary cells in $q_1,q_2$ at layers 2 and 4, and in $q_2$ at layer 3. Cut back to the long side $\{q_0,q_1,q_2\}$, removing the two outer ordinary helpers. This gives the [interlocking skeleton with a three-layer crystal spine](../../proofs/03-general-construction.md#s03-13). Each preparation step has no cell above layer 4. Python replayed both true cuts for the unequal split at height caps five and six.

Five-quadrant full shapes at five layers are always stable as well. After a pin, groups that cannot reach ground or a pin can occur only in layers 3 and 4. Any pin-free cycle needs at least two nonadjacent vertical crystal edges. In a five-column ring no two such edges have a contact column sufficiently far from both. Thus a pin-free cycle cannot occur in two layers. The other operations follow the [stacking argument for full-height columns](../../proofs/04-stacking.md#s04-21). All columns of the three-column skeleton that lack a path to ground or pins reach the top layer. Swap and layer-by-layer additions both preserve this property.

## 3. Synthesis by Stability Regime

Section 7 of Paper I gives the boundaries in width and height. For a given cut orientation the retained width $w$ determines whether the half-cut output has a universal stability guarantee. Synthesis can use the following relations in the corresponding regimes.

| Range | Manufacturing states | Relations used in synthesis |
|---|---|---|
| $H\le4$, or the $n\le4$ model | All manufacturable outputs lie in $\mathcal{K}$ | Crystal-preserving column prefixes, layerwise addition, and exact pin inverse images |
| $H=5$, or $w\le4$ at the orientation under study | True halves are stable, while swaps can be unstable under the width condition | Check manufacture of the halves and the raw swap output. Use support certificates for additions |
| $H\ge6$ and $w\ge5$ at the orientation under study | True post-cut halves can also be unstable | Keep pre-cut inputs and exact upper feeds to reproduce each physical output |

Papers II through IV give catalog-free algorithms for four quadrants at arbitrary height and six quadrants at four and five layers. At five quadrants the short side can support the long side. All swap outputs are stable, and so are all five-layer full shapes. For wider or taller shapes whose lower input enters the safe addition class, apply Paper IV, Proposition 2.2. For the general case, use the joint closure of Section 5. Here the stability of a true post-cut half $Q$ is the property $F(Q)=Q$, while manufacturability of a candidate half is decided separately by local criteria or the joint closure.

## 4. Four-Layer Strips of Arbitrary Span

### 4.1 Construction and Exclusion of Homogeneous Strips

**Theorem 4.1 (Homogeneous strips of arbitrary span).** In Paper III, Theorem 3.1, replace the middle column by a contiguous strip of length $k\ge1$, identical `· N · Y` in every column, with $Y\in\{N,C\}$. The endpoint conditions persist. The cell $L_1$ is non-pin, $L_0$ is occupied, $L_3$ is empty or a pin, $R$ is continuous and full, $R_1=P$, and $R_3$ is non-pin. A whole half satisfying column condition $A$ and stability is manufacturable exactly when one of the three branches below holds. Taking $k=2$ gives the four-column family at eight quadrants and four layers.

1. $Y=R_3=N$。
2. $Y=N$ and $L_2=N$, or $Y=N$, $L_1=N$, and $L_2\ne C$.
3. $Y=C$, $L_1=N$, $L_2\ne C$, and $R_2=P$.

**Construction.** In the first branch stack the entire high ordinary block directly onto $R_2$. In the second, make the outer crystal-topped pillar, $L$ with its auxiliary top crystal, and the entire interior strip. Both ordinary strips adhere to $L$. Peeling from the far end shortens them while preserving support at the left. Swap in $R$ from the complementary half, then cut away the outer pillar and temporary crystals along the outer edge to transfer support of the high strip to $R$. In the third branch raise all the low ordinary cells together with $L_1$ to layer 2. One end adheres to a full-height outer ordinary pillar and the entire layer-3 crystal row rests on it. Peel the preparation from the far end of the strip. After swapping in $R$, remove the outer pillar. The pin at $R_2$ lets the low ordinary strip fall exactly onto $L_0$, and $R$ supports the high crystals. Add back any omitted pins or ordinary suffix in the left column.

**Exclusion.** If all three branches fail, each interior layer-1 ordinary cell can originate no higher than layer 2. Its column still has a retained layer-3 cell, and ordinary cells cannot pass one another vertically. A mobile block landing in layer 1 must meet ground support in some column. Interior ground sites are empty and $R_1$ is a pin, so only $L_1$ in the same block could land on $L_0$. If $L_1$ or $L_2$ is a retained crystal, it occupies the necessary landing or source site, respectively, and prevents this route. The remaining failure case has $Y=C$ and non-pin $R_2$. A layer-2 source adheres to the fixed $R_2$, so the rightmost interior layer-1 ordinary cell is stationary. Before settling it must use the same-layer ordinary strip to reach $L$ for support. Any gap would let its segment fall to the ground. Thus the entire low strip is stationary. Presetting a layer-1 ordinary cell by Pin requires occupied old ground and would leave an extra bottom pin in the interior, so Pin cannot produce the forbidden pattern.

For Cut, any interior ground crystals are enclosed by the preset layer-1 ordinary cells and the ground cells at the ends. A potential layer-2 crystal either fuses with the retained upper group when $Y=C$, or in the failure case $Y=N$ is enclosed by ordinary cells above and below and non-removable end cells. Extra ordinary cells and pins also cannot disappear because they are blocked by the low strip. Any non-pin cell in layer 3 of the left end either attaches to the retained upper group or requires a layer-2 ordinary cell above the retained low crystal in order to be deleted, violating the failure conditions. Thus the same strip already occurs before Cut. If Swap splits the span internally, one half loses the left source of support for the low strip or the right source of support for the high strip. Empty layer 2 prevents the two supports from replacing one another. If the span is on one side, retrace the Cut. For Stack the lower input is in $\mathcal K$. Original crystals and cells beneath them remain fixed. The low strip lacks support on which feed could land, so the forbidden pattern is already in the lower input. Basic feed and crystallization cannot produce these ground gaps and high crystals. Induction on the manufacturing tree completes the exclusion. Q.E.D.

### 4.2 Limits of Fixed Windows and Mixed Strips

**Corollary 4.2 (Fixed window width is insufficient).** Take an interior strip of arbitrary length with columns `· N · C` and endpoints `N C · ·` and `P P P C`. The complete half is not manufacturable, but every proper subinterval occurs in a manufacturable half of the same width. If the subinterval omits the left endpoint, replace the left end by `N N · ·` and use branch 3. If it omits the right endpoint, replace the right end by `N N N C`. When peeling from the left, both high and low strips then reach the same full-height outer pillar through the new right endpoint and can be shortened successively. Thus a local forbidden-pattern table with any fixed maximum window width misses sufficiently long forbidden shapes, even with column condition $A$ and stability.

Allowing material in interior layer 2 can create new supports. If layer 2 of the leftmost interior column directly supports the high strip, for example, right peeling can keep this support until the end. Python replayed 15 cell-by-cell certificates for the three constructions at widths from six to sixteen quadrants.

**Open Problem 4.3 (Mixed strips).** A complete criterion for four-layer mixed strips remains open when the upper row has gaps, the lower row has multiple segments, or the endpoint columns fall outside the conditions of Theorem 4.4.

### 4.3 Mixed Strips with Two Continuous Rows and Stable Seams

**Theorem 4.4 (Necessary and sufficient criterion for mixed strips with two continuous rows).** Let $H=4$ and $n=2w\ge6$. Consider consecutive columns $L,M_1,\dots,M_k,R$, with $1\le k\le w-2$, each satisfying column condition $A$. The cell $L_0$ is occupied, $L_1$ is non-pin, and $L_3$ is empty or a pin. The column $R$ is continuous and full, with $R_1=P$ and $R_3$ non-pin. Each $M_i$ contains, from bottom to top, an empty cell, $N$, $X_i$, and $Y_i$, with $X_i\in\{\cdot,N,P,C\}$ and $Y_i\in\{N,C\}$, where $\cdot$ denotes an empty cell. The strip is manufacturable as a true half, with the remaining columns allowed to be empty, exactly when at least one row of the table applies. If all four conditions fail, the strip cannot occur even as a consecutive projection of a manufacturable full shape.

| Branch | Condition |
|---|---|
| Interior support | At least one $X_i$ is occupied |
| Ordinary strip addition | All $Y_i$ and $R_3$ are $N$ |
| Cut away auxiliary top crystal | $Y_1=N$, and either $L_2=N$ or both $L_1=N$ and $L_2\ne C$ |
| Release the lower strip | $L_1=N$, $L_2\ne C$, and $R_2=P$ |

**Proof.** Interior support lets us manufacture the prefix through the last interior column and then swap in the compact pillar $R$. The other branches use, respectively, ordinary feed for the entire upper row, temporary top crystals isolated by the first ordinary cell, or a raised lower strip released by a pin. When all four branches fail, interior layer 2 is empty. Auxiliary crystals in the lower part have no deletion path across the seam, and the lower strip is already in place before cutting. Pin would leave extra bottom pins in interior columns if the lower strip came from old ground cells. A swap that splits the strip internally deprives one half of necessary support for its lower or upper row. Stack cannot place the lower strip without a downward stop at its landing level. Every possible predecessor therefore contains a projection in the same failure class, so induction on the manufacturing tree excludes the strip. A finite-state scan stores the left endpoint cells, $Y_1$, whether every cell in the upper row is ordinary, and whether an interior support exists, then reads the right endpoint cells. Q.E.D.

**Proposition 4.5 (Stable seam decomposition).** In the four-layer even-width model, let the half-width be $w\ge3$. Suppose a half satisfying column condition $A$ admits a partition into stable consecutive bare projections of at most three columns each. For this partition, the half is manufacturable exactly when each piece passes the half criteria for widths up to three. In particular, a four-column half at eight quadrants can be tested in two pieces whenever an internal seam leaves both bare projections stable.

**Proof.** Construct pieces of width one or two using compact pillars or angles with helper pillars, respectively. For width three, use one-sided peeling when possible. If peeling fails in both directions, apply Theorem 4.4 at $k=1$. Manufacture each short piece and swap along their seams. The pre-cuts preserve their cells, and merging preserves their support. Conversely, a nonmanufacturable piece belongs to the failure class of Theorem 4.4, whose projection exclusion also applies to a full half containing the piece. To find a partition, use dynamic programming that checks pieces of one to three columns ending at each position. Q.E.D.

## 5. Joint Closure of True Halves and Upper-Feed Summaries

**Theorem 5.1.** For any even quadrant count and shared height cap, the joint closure of true post-cut halves and exact upper-feed summaries decides manufacturability. The result extends to odd quadrants under the in-place unequal split. Let the outlets have widths $a=\lfloor n/2\rfloor$ and $b=\lceil n/2\rceil$. The two catalogs together have at most $4^{aH}+4^{bH}+3^{nH}$ keys.

**Proof.** At odd widths the rule retains the first $a$ columns and the last $b$ columns in the original coordinates. Swap merges the two complementary true post-cut outputs in place. Compact shapes can be assembled from independently extracted pillars. At odd widths extract a single pillar by intersecting two long halves. Use compact crystallized shapes and crystal-free shapes constructible by layer as seeds. In each round, start from a seed, a known true post-cut half, or the combination of two known halves, then append a bounded tail as in Paper I, Theorem 5.8. Use the halves' recorded pre-cut inputs for Swap so each half is settled only once. Use the recorded physical representative for each upper-feed summary. Every new endpoint supplies its true post-cut halves and ordered upper-feed blocks. By induction on the manufacturing tree the necessary pre-cut inputs and upper feeds enter the catalogs first, after which the entire main branch is generated. Closure is complete when a round adds no catalog entry.

A half records four cell types directly. An upper-feed summary stores only retained horizontal ordinary blocks and individual pins in their source layers. Adjacent ordinary cells in one layer come from the same horizontal block, so each position needs only ordinary, pin, or empty. The bound counts catalog keys and excludes full shapes visited during expansion. Q.E.D.

**Proposition 5.2 (Cross-column relations at fixed height and bounded four-layer tails).** Fix the shared height cap and the material labels. Stability and the cell relations for one Cut or one Pin are recognizable by finite automata on column words, with the legal interval retained by Cut marked in the input. The input-output relation for a legal four-layer Stack segment is also recognizable by a finite automaton.

**Proof.** Encode the input, output, and intermediate markers in parallel column words. Local edges encode adhesion, crystal fusion, and direct support. Sets closed under these edges express connectivity. Quantify over sets to specify the maximal stationary set, then use source-layer order to assign each mobile block its landing height as determined by direct support. These conditions are monadic second-order formulas on finite words. For four-layer Stack segments, use crystal-preserving column prefixes and the direct support condition on each added block. The Büchi–Elgot–Trakhtenbrot theorem gives finite-state relations. Projecting out the intermediate cells composes a fixed number of operations. Q.E.D.

Given a regular language of manufacturable halves, the four-layer even-width model can read complementary halves side by side for a fixed cut orientation and combine their constraints with inverse relations for zero, one, or two tail pins. With the automaton fixed, the scan for each orientation is linear in the width and recovers the intermediate cells and a manufacturing certificate. Regularity of the full language of manufacturable four-layer halves is open.

## 6. Five-Layer Tails at Arbitrary Even Widths

### 6.1 Pin Stability and the Threshold for Winding Cycles

**Theorem 6.1 (Exact width threshold for five-layer Pin).** At even $n\ge4$, every nonempty output of a legal five-layer Pin is stable. Such an output can lie outside $\mathcal K$ exactly when $n\ge12$. At $n\le10$, every nonempty Pin output lies in $\mathcal G$.

**Proof.** After the lift, new bottom pins and retained low support anchor the low cells. Any stationary group without a ground path before settling relies on a pin-free support cycle in layers 3 and 4. The cycle covers every column, so falling cells cannot create new bonds in those two layers. The cycle has at least two support arcs of length four or greater. Trace the eight-column equality case and the ten-column allocations of spare columns back through the stack lower inputs to the last swap. At ten columns, each true five-column half needs a temporary upper crystal spine. The arcs must both have length five to fit two such spines, and both five-column windows lack independent support. From twelve columns onward, construct a temporary upper crystal spine in each half. Pin deletes them through the top layer and leaves the upper and lower arms supporting each other. Q.E.D.

### 6.2 Pure Settlement and Stacking Reduction

**Theorem 6.2 (One pure settlement at five layers).** For every even $n\ge4$ and legal input $Z\in\mathcal R(n,5)$,

$$
F(F(Z))=F(Z).
$$

**Proof.** In a legal five-layer shape, every group has a support path to a group touching ground or occupying layer 4. Induction on the manufacturing tree uses the fact that a two-layer cycle in layers 2 and 3 covers every column and blocks vertical crystal bonds of mobile groups between those layers. If $F(Z)$ is unstable, an unstable group contains an old support cycle. A bond path connecting two groups of the cycle passes through an ordinary strip that fell from layer 4. At the column of an original support of that strip, only one edge crosses the column boundary. The old support cycle provides a path bypassing that edge, so a simple cycle through the edge winds around the ring. Following support edges from the original support below this winding curve gives a closed set of groups confined to layers 2 and 3, contradicting the invariant. Q.E.D.

**Corollary 6.3 (Five-layer Stack and Pin tail reduction).** A five-layer tail at any even width can be reproduced exactly using basic single-layer additions, two-layer feed determined by the added cells, pure-crystal triggers, and Pin. A continuous Stack segment with stable lower inputs takes at most four Stack operations: one each for layers 0, 1, and 2, and one for layers 3 and 4 together. Its final output can be unstable.

**Proof.** Put the cells added at layer 3 in the bottom layer of the two-layer feed and those added at layer 4 in its top layer. In a column receiving only a layer-4 cell, fill the bottom feed position with a breakable crystal. When the feed is raised, its crystals break and its two layers of ordinary cells and pins land in order in one settlement. Thus any crystal-preserving segment before the first Pin admits the four-step construction. When the original route stacks onto an unstable lower input, use a pure-crystal trigger to obtain the stable $F(Z)$, then merge the subsequent crystal-preserving segment. A Stack segment immediately after Pin admits a shorter form consisting of at most one top-layer addition, one pure-crystal trigger when needed, and crystal-preserving basic additions. Reproducing each endpoint preserves the original inputs for subsequent Pin operations. Q.E.D.

## 7. Pre-Cut Equivalence and Outer-Pillar Construction

### 7.1 Exact Equivalence Classes of Pre-Cut Inputs

**Theorem 7.1 (Surviving-crystal equivalence classes).** Fix a cut orientation. Let $B$ be the labeled ordinary cells and pins on the retained side before cutting, and $S_C$ the labeled crystals in the maximal stationary set after cross-seam fusion deletion. For fixed $B$, cut outputs agree exactly when $S_C$ agrees, so $(B,S_C)$ keys the equivalence classes. This includes potentially unstable cuts at $w\ge5$ and $H\ge6$. The true cut output is

$$
F(B\cup S_C).
$$

**Proof.** A fusion component within the original retained projection is deleted across the seam exactly when it directly touches a crystal outside a seam. For a fixed projection, only the crystal masks of the two neighboring exterior columns determine the deletion. Mobile crystals break on first falling. Erasing them in advance preserves the stationary groups and the landing positions of ordinary blocks and pins, giving the formula. Conversely, the positions and labels of crystals in the output recover $S_C$. Q.E.D.

Copy the exterior masks to one full-height pillar per seam and fill the other sites with ordinary cells. This preserves the stationary cells in the retained projection and the cut output. A seam can directly hit at most $\lceil H/2\rceil$ retained fusion components, since their boundary crystal runs must be separated. The next subsection gives manufacturing certificates for projections satisfying its conditions.

### 7.2 Two-Seam Outer-Pillar Certificates and Lower Bound

**Proposition 7.2 (Peeling two pieces).** Let $n=2w$ with $w\ge4$. Suppose every column of the retained projection satisfies $A$ and an internal seam divides it into two pieces. Give each piece a full-height ordinary pillar on its exterior side, then peel columns from the internal seam towards its pillar. If every remaining piece is grounded at each step, any pair of exterior crystal masks admits a legal pre-cut manufacturing certificate.

**Proof.** Replacing ordinary cells of an outer pillar with crystals adds only vertical bonds, and group contraction preserves ground paths. Each piece with its outer pillar fits within the half-width, so construct the pieces separately with column-by-column scaffolding and swap them along the internal seam. Choosing a contacting crystal site for each seam-adjacent fusion component makes any specified subset of these components directly hittable. Q.E.D.

**Proposition 7.3 (Exact outer width for a three-layer interlock).** Let $w\ge4$ and $H\ge5$. The retained projection has ordinary strips in layers 2 and 4, each starting with a crystal on the left. Layer 3 has a crystal at each end, and layer 1 has one ordinary cell at the left end. All other sites are empty. The two equivalence classes retain either all four crystals or zero. Both classes require exactly one exterior column per seam.

**Proof.** Each piece peels toward its pillar with ground support, so Proposition 7.2 applies. With neither component hit, the high groups remain interlocked and the low cell drops to the ground. Hitting either component removes stationary support for the other. The low cell needs a same-layer bond across the left seam. If the right exterior neighbor is empty, the layer-2 strip is fixed under backward Stack steps because feed has no landing support. At the first non-Stack source, Cut cannot fit the strip and left pillar, and Pin would leave a ground pin at the left endpoint. In a Swap, the true half containing the right endpoint loses either exterior support for the low cell or direct support for the layer-2 strip. The cell pattern also excludes basic feed and crystallization. Thus the right exterior neighbor must be occupied. Q.E.D.

At $w\ge5$ and $H\ge6$, a second family uses the left pillar to support a low ordinary cell and the right pillar to delete a top crystal. A cut drops the low cell and joins the high groups into an unstable group. This class also requires exactly one exterior column per seam.

For a fixed retained projection and any realizable $S_C$, it remains open whether a legal representative can always confine its discarded side to within $b(H)$ columns of each seam.

## References and Proof Volume Index

| Scope in this paper | Full proofs |
|---|---|
| Small widths, odd halves, and same-height construction | [03-05 Two quadrants and one layer](../../proofs/03-general-construction.md#s03-05), [03-09 Odd widths and one quadrant](../../proofs/03-general-construction.md#s03-09) |
| Width-height boundary | [06-19 Instability boundary for true cuts](../../proofs/06-forced-words.md#s06-19-h6), [06-19 Universal stability of five-layer true cuts](../../proofs/06-forced-words.md#s06-19-h5-all-widths) |
| Four-layer strips | [03-12 Homogeneous strips and the fixed-window limitation](../../proofs/03-general-construction.md#s03-12-strips) |
| General finite closure | [03-10 Joint closure](../../proofs/03-general-construction.md#s03-10), [04-06 Exact upper-feed summary](../../proofs/04-stacking.md#s04-06) |
| Two-row mixed strips and stable seams | [03-15 Two-row strips](../../proofs/03-general-construction.md#s03-15-strip), [03-15 Stable seams](../../proofs/03-general-construction.md#s03-15-seams) |
| Fixed height and bounded four-layer tails | [03-15 Cross-column relations](../../proofs/03-general-construction.md#s03-15-frontier) |
| Five-layer Pin stability and exact threshold | [03-16 Stability](../../proofs/03-general-construction.md#s03-16-pin), [03-17 Minimum width](../../proofs/03-general-construction.md#s03-17-pin) |
| Five-layer settlement and tail reduction | [03-18 Settlement](../../proofs/03-general-construction.md#s03-18-settle), [03-17 Four-step Stack](../../proofs/03-general-construction.md#s03-17-stack), [03-16 After Pin](../../proofs/03-general-construction.md#s03-16-stack), [03-18 Tail operators](../../proofs/03-general-construction.md#s03-18-tail) |
| Pre-cut equivalence and outer pillars | [03-15 Masks](../../proofs/03-general-construction.md#s03-15-cut), [03-16 Equivalence](../../proofs/03-general-construction.md#s03-16-cut), [03-17 Static pillars and instability](../../proofs/03-general-construction.md#s03-17-cut), [03-18 Certificates and lower bound](../../proofs/03-general-construction.md#s03-18-collars) |
