# TMAM Theory VIII: Landing Records and Spatial Capacity Lower Bounds

**Abstract.** A landing record uses ground pins and the lowest ordinary cell of a target to infer the source and release round below a surviving crystal. A set of $m$ distinct records with the shallowest sources requires at least $4m$ quadrants. The surviving crystals further constrain auxiliary components through independent sets at each layer and exits between layers. The lowest old ordinary cell falls directly to ground on its first descent. Higher sources can be released by stacking, while a solid ordinary prefix can still force genuine top-contact shattering. Ground-pin constraints filter cut directions and give width bounds for staggered sources, capacity bounds in sealed gaps, and single-column preplacement lower bounds.

**Keywords:** landing record boundaries, independent-set capacity, staggered support towers, sealed gaps, preplacement capacity

## 1. Top-Contact Shattering Records for the Shallowest Crystal Sources and the $4m$ Width Bound

Fix even $n\ge4$, shared height $H$, and any tail after the last swap with $p\ge1$ actual pin pushes. If a target column has lowest surviving crystal at layer $c$ above $r$ consecutive pins and one $N$ ($r<p$), the [first-landing count](../../proofs/01-foundations.md#s01-08-h11) shows that the source ground cell is empty, the lowest $N$ was already present, and its first landing occurs after $j=p-r$ pin pushes. At the shallowest source height $c-p=2$, we show that the pin push itself triggers the release and derive a width bound for multiple record columns.

### 1.1 Low Source Crystals Stay Fixed Until Top-Contact Deletion

**Lemma 1.1 (Ground support for low crystals persists until top-contact deletion).** A crystal $C$ at layers $0, 1$ of the last swap start $B$, if lost in the tail, is lost to top-contact fusion deletion during pin push. It never falls and shatters during stack or pin gravity.

**Proof.** A source crystal at layer $0$ touches ground directly. After lifting, a new ground pin supports it. A source crystal at layer $1$ has an occupied cell immediately below by $\mathcal{J}$. If that cell is $C$, they belong to the same ground-touching fusion component. If $N$ or pin, it touches ground directly. Every push lifts the support and inserts new ground pins, while merging non-pin groups preserves ground contact or support by a singleton pin. The $N$ cells and pins along the support chain survive. Thus these crystals are fixed until top-contact fusion deletion. Q.E.D.

### 1.2 Layer-$2$ Source Columns Directly Record Top-Contact Shattering Events

**Theorem 1.2 (Layer-$2$ source columns directly record top-contact shattering).** Suppose a tail has $p$ actual pin pushes and a target column has lowest surviving crystal at layer $c=p+2$ above $P^r N$ ($0\le r<p$). Then:

1. In start $B$ the column has vacancy, $N$, and surviving $C$ at layers $0, 1, 2$ in that order.
2. The first descent of this $N$ lands directly on the ground during gravity of pin push $j=p-r$. Preceding or internal stacks cannot replace this release.
3. Pin push $j$ deletes by top contact at least one auxiliary fusion component containing a source layer-$1$ crystal. The component in $B$ has highest layer exactly $H-j$ and passes through source layer $2$, so pin push $j$ has type $D$.

**Proof.** The first-landing count and invariants $\mathcal{Q}, \mathcal{J}$ give part 1. After $t$ pin pushes and before its first fall, the $N$ lies at layer $t+1$. The old $N/P$ in layers $0\dots t$ have [independent stable support in the lower prefix](../../proofs/01-foundations.md#s01-08-h1) and survive truncation. If the maximal non-pin group containing $N$ were crystal-free, it would be a pure horizontal $N$ block with a lower blocker: $N$, a pin, or a grounded source-layer-$0$ crystal that leaves a new ground pin if deleted. At least one column beneath the block would stay occupied permanently, so the whole block could never land on the ground. Thus before the fall the $N$ connects by a same-layer $N$ chain to a source-layer-$1$ crystal. Lemma 1.1 prevents a stack from removing a source-layer-$1$ crystal. The first descent therefore occurs when a pin push deletes that source-layer-$1$ contact. A stop at any positive height would again introduce a permanent lower-prefix blocker, so it lands directly on ground. The number of ground pins fixes $j=p-r$. The deleted auxiliary component from layer $1$ never fell before deletion. Its source top was exactly $H-j \ge p+3-j \ge 3$, so it passes continuously through source layer $2$ and forms a same-column $CC$ at the top. This is a $D$ event. Q.E.D.

### 1.3 The $4m$ Width Bound for Distinct Rounds, Attainment, and a Zero-Tail-Pin Alternative

**Theorem 1.3 ($m$ shallowest-source records require at least $4m$ quadrants).** Suppose the target of one route with $p$ pin pushes has $m$ columns satisfying Theorem 1.2 with pairwise distinct ground-pin counts $r$. The route contains at least $m$ distinct $D$ events, and the start has at least $m$ different auxiliary fusion components. Moreover,

$$
n \ge 4m.
$$

**Proof.** The respective release rounds $j=p-r$ are all distinct, so the source auxiliary fusion components removed in them are distinct. Mark the $m$ surviving crystal columns in layer $2$ of start $B$. They are not adjacent, since neighboring $N_1$ cells would bond horizontally and could not land in different rounds. Choose one layer-$2$ crystal from each of the $m$ components to be deleted. No two are adjacent, and none neighbors a marked surviving crystal, since fusion would remove the surviving crystal as well. The resulting $2m$ columns form an independent set on an $n$-column ring. Hence $n \ge 4m$. Q.E.D.

**Proposition 1.4 (Attaining the $4m$ width bound and a zero-tail-pin source).** For $m\ge2, p\ge m, H\ge p+3$ and distinct rounds $j_0,\dots,j_{m-1}\in\{1,\dots,p\}$, define start $B$ at $n=4m$ quadrants in modules of four columns, with indices modulo $n$:

| Column in module $i$ | Ordinary cells $N$ | Pins $P$ | Crystals $C$ |
|---|---|---|---|
| $q_{4i}$ | $1$ | None | Surviving $2$ |
| $q_{4i+1}$ | $0$ | None | Auxiliary $1$ |
| $q_{4i+2}$ | $0$ | None | Auxiliary $1\dots H-j_i$ |
| $q_{4i+3}$ | $2$ | $0,\,1$ | None |

The columns of the two standard half-shapes satisfy $A$ and every step of left peeling is stable. Theory III, Theorem 2.2, makes them within height cap $H$, and their swap gives $B$. From $B$ perform $p$ consecutive pin pushes (word $P^p$). Push $j_i$ deletes auxiliary component $A_i$ of module $i$ and releases $(1, q_{4i})=N$ to the ground. The output target $T$ is:

| Column | Pins $P$ | Ordinary cells $N$ | Surviving crystals $C$ |
|---|---|---|---|
| $q_{4i}$ | $0\dots p-j_i-1$ | $p-j_i$ | $p+2$ |
| $q_{4i+1}, q_{4i+2}$ | $0\dots p-1$ | $p$ | None |
| $q_{4i+3}$ | $0\dots p+1$ | $p+2$ | None |

This attains $n=4m$. If the swap orientation can change, cut at columns $1$ and $1+2m$ so each surviving crystal shares a half with its blocker in the last column of the preceding module and the crystals do not fuse. A same-oriented swap of two prepared copies of $T$ gives $T$ with zero tail pins. An example with twelve quadrants and six layers uses $m=p=3, H=6, (j_0,j_1,j_2)=(1,2,3)$, with columns `a, b` denoting $q_{10}, q_{11}$, $K$ denoting surviving crystals, and $A,B,C$ denoting the three auxiliary components:

```text
 z   0 1 2 3 4 5 6 7 8 9 a b          z   0 1 2 3 4 5 6 7 8 9 a b
 5   . . A . . . . . . . . .          5   K . . N K . . N K . . N
 4   . . A . . . B . . . . .          4   . . . P . . . P . . . P
 3   . . A . . . B . . . C .   ===>   3   . N N P . N N P . N N P
 2   K . A N K . B N K . C N   P^3    2   N P P P . P P P . P P P
 1   N A A P N B B P N C C P          1   P P P P N P P P . P P P
 0   . N N P . N N P . N N P          0   P P P P P P P P N P P P
```

### 1.4 Source-Independent Exclusion of Candidate Pin Counts

For a target and candidate integer $p\ge1$, look at columns whose lowest crystal is at layer $p+2$ above $P^r N$ ($r<p$). Let $m_p$ count distinct $r$ values. Theorem 1.3 gives a source-independent exclusion test:

$$
m_p > \lfloor n/4 \rfloor \implies \text{no legal tail has exactly } p \text{ pin pushes}.
$$

Proposition 1.4 shows that fixing every shattering round for a specified source leaves a further obligation for a globally forced word: exclude a change of swap orientation that permits zero tail pins.

## 2. Per-Layer Independent-Set Capacity Bound Induced by Surviving Crystals

For general even $n$ and shared height $H$ fix a tail with $p$ pin pushes. The surviving crystals of target $T$ occupy the same columns in last swap start $B$, with layer numbers reduced by $p$. For each source layer $h\in\{0,\dots,H-1\}$ define the surviving crystal columns and the allowed auxiliary crystal columns, with indices modulo $n$ and $R_h=\varnothing$ outside the height range:

$$
R_h = \{q \in \mathbb{Z}_n \mid T(h+p, q) = C\}, \qquad A_h = \{q \in \mathbb{Z}_n \mid q \notin R_{h-1} \cup R_h \cup R_{h+1},\ q \pm 1 \notin R_h\}.
$$

**Theorem 2.1 (Per-layer auxiliary-component capacity bound).** If a route needs $d_h$ distinct source fusion components passing through source layer $h$ and deleted by top contact in the tail, then

$$
d_h \le \alpha(A_h),
$$

where $\alpha(A_h)$ is the maximum size of an independent set in the induced subgraph $A_h$ of the $n$-column ring. In particular, if $A_h$ is a nonempty proper subset of the ring with maximal consecutive runs of lengths $\ell_1,\dots,\ell_s$, then

$$
\alpha(A_h) = \sum_{i=1}^s \lceil \ell_i / 2 \rceil
$$

with value $0$ if $A_h=\varnothing$ and $\lfloor n/2 \rfloor$ if $A_h=\mathbb{Z}_n$.

**Proof.** At layer $h$, an auxiliary component slated for deletion cannot share a cell with a surviving crystal or be its horizontal or vertical neighbor, since fusion deletion would also remove the survivor. It can occupy only $A_h$. Choose one layer-$h$ crystal from each of the $d_h$ distinct components. They cannot share a cell or be horizontal neighbors, since they would form a single fusion component. Thus they form an independent set in $A_h$. A path of length $\ell$ in columns has maximum independent set size $\lceil\ell/2\rceil$. The forbidden columns separate the runs, so add their capacities. For the full ring the value is $\lfloor n/2\rfloor$. Q.E.D.

Combining Theorem 1.2 for the shallowest layer-$2$ records with the count $m_p$ of distinct ground-pin counts under candidate $p$ gives a stronger direct target test than the width bound alone:

$$
m_p > \min\!\big(\lfloor n/4 \rfloor,\ \alpha(A_2)\big) \implies \text{no legal tail has exactly } p \text{ pin pushes}.
$$

For example take $n=8$ and candidate $p=3$. If all columns $q_3\sim q_7$ at target layer $5$ are crystals with no crystals directly above or below, then $R_2=\{3,4,5,6,7\}$, $A_2=\{1\}$, and $\alpha(A_2)=1$. If $q_3, q_7$ have bottom prefixes $PN$ and $N$ respectively ($m_3=2$), the old bound $n\ge 4m_3$ yields $8\ge8$ and does not exclude this case. The new bound $m_3=2 > 1=\alpha(A_2)$ excludes every three-pin route.

## 3. Direct Ground Landings at Any Height, Shallow-Source Capacity, and Solid Ordinary Prefix Records

Fix even $n\ge4$, shared height $H$, and a tail with $p\ge1$ pin pushes. A target column whose lowest surviving crystal is at $c=p+3$ above $P^r N$ ($0\le r<p$), with extra ordinary cells allowed below the crystal, is a **layer-$3$ source record**. Raising the source by one layer still forces a direct ground landing on first descent, but a single-layer stack can trigger the release.

### 3.1 Direct Blockers for Single-Layer Mixed Groups and Ground Landings Without Intermediate Stops

**Lemma 3.1.** By Theory I, Corollary 5.2a, a maximal single-layer non-pin group in a true output touches ground or has an immediate external blocker, even if it contains both $N$ and $C$.

**Theorem 3.2 (No positive-height stop for a landing record).** Suppose a target column has a surviving crystal above $P^r N$ and a legal tail with $p>r$ pin pushes. The corresponding lowest old $N$ lands directly on the ground on its first actual descent, after a total of $j=p-r$ pin pushes. This holds at any source height of the crystal and for any number of ordinary cells below it. A push or a stack can trigger the descent.

**Proof.** The [first-landing count](../../proofs/01-foundations.md#s01-08-h11) shows that the $N$ already existed, stays below a surviving crystal and so avoids truncation, and eventually lands on the ground. Let $B$ be its moving horizontal ordinary block at the first descent. Its internal $N$–$N$ bonds persist, keeping the block at one height. Suppose $B$ stops at a positive height. Some cell of $B$ has a retained cell $x$ immediately below. If $x$ is $N$ or a pin, or has $N$ or a pin below in the same column, there is a permanent impenetrable blocker. If there are only crystals at and below $x$, invariant $\mathcal{J}$ forces a continuous grounded crystal column. It does not shatter under stacks, and a pin push that deletes it also inserts a ground pin, keeping that column occupied below $B$ permanently. In both cases $B$ can never land as a whole on the ground, a contradiction. The first descent thus lands directly on the ground and the ground-pin count gives $j=p-r$. Q.E.D.

### 3.2 Crystal-Loss Witnesses for Layer-$3$ Sources and Excluding Mixed Shallow Sources

**Theorem 3.3 (Cell positions of layer-$3$ sources and layer-$3$ crystal-loss witnesses).** For a layer-$3$ source record as above:

1. In the last swap start, the lowest retained crystal lies at layer $3$, the lowest $N$ has source layer $s\in\{1,2\}$, and the remaining cells at layers $0\dots2$ are vacant except for a possible $N_2$ when $s=1$.
2. The lowest $N$ lands directly on the ground on its first descent after $j=p-r$ pin pushes, either in push $j$ or a later stack.
3. The operation triggering the first descent of that lowest $N$ deletes at least one auxiliary crystal from source layer $3$, by top contact or falling.

**Proof.** **(1)** The first-landing count and $\mathcal{Q}, \mathcal{J}$ give an empty source ground cell. Layer $1$ cannot contain $C$, placing $C$ at layer $2$ would fuse it with retained $C_3$, and no nongrounded pin is allowed. Thus layers $0\dots2$ contain just $N_1$ (possibly with $N_2$) or just $N_2$. **(2)** Apply Theorem 3.2. **(3)** Suppose no source-layer-$3$ crystal disappears in the triggering step. Since target $C_{p+3}$ exists, $H\ge p+4$. If this is pin push $j$, a top-contact fusion path from source layers $0\dots2$ must reach $H-j\ge4$ and pass through layer $3$, so no crystals from layers $0\dots2$ are removed by top contact. Lemma 1.1 keeps source crystals in layers $0, 1$ grounded and fixed, and after $j$ pin pushes all old $N/P$ at layers $0\dots j$ are fixed. Therefore the old $N/P$ at layer $j+1$ before gravity are also fixed: groups containing source $C_0, C_1$ or spanning layers are grounded, while single-layer crystal-free groups stand on the fixed lower layers. For $s=1$, record $N$ remains fixed. For $s=2$, its group is grounded if it contains source $C_0, C_1$, fixed if it contains source $C_3$, or supported by a fixed blocker at layer $j+1$ by Lemma 3.1 if confined to layer $j+2$. Again it stays fixed, a contradiction. Thus the same step must consume a source-layer-$3$ auxiliary crystal. Q.E.D.

**Corollary 3.4 (Width bound for distinct layer-$3$ source records).** If the target contains $m$ columns with layer-$3$ source records and pairwise distinct counts $r$, then

$$
m \le \alpha(A_3), \qquad n \ge 3m + \lceil m/2 \rceil.
$$

**Proof.** Different $r$ give different first-landings. Theorem 3.3 assigns a different disappearing fusion component with source $C_3$ to each step, because top contact or falling removes an entire component at once. The independent-set argument gives $m\le\alpha(A_3)$. Mark the $m$ record columns. In two neighboring columns, the lowest $N$ cannot share a layer, or they would bond and act together. The lowest $N_2$ cannot bond to the neighbor's $N_2$ above a lower $N_1$, or it could never land as a whole. If three record columns were consecutive, the lowest $N$ in the middle column would have empty same-layer neighbors on both sides and an empty cell below, contradicting Lemma 3.1. Each maximal consecutive record run thus has length at most $2$, with $k\ge\lceil m/2\rceil$ runs. Let $g_1,\dots,g_k\ge1$ be the lengths of the unmarked gaps between runs. Within each gap the cells adjacent to the marked surviving $C_3$ at each end are forbidden, so it contributes at most $\lfloor(g_i-1)/2\rfloor$ independent sites. Hence

$$
m \le \sum_{i=1}^k \lfloor (g_i - 1) / 2 \rfloor \le \frac{\sum_{i=1}^k g_i - k}{2} \implies n = m + \sum_{i=1}^k g_i \ge 3m + k \ge 3m + \lceil m/2 \rceil.
$$

Q.E.D.

**Theorem 3.5 (Eight quadrants cannot hold three mixed layer-$2, 3$ landing records).** For even $4\le n\le8$, no legal route with $p$ pin pushes has three target columns with lowest surviving crystal originating at layer $2$ or $3$ and bottom $P^r N$ with pairwise distinct $r<p$.

**Proof.** The layer-$2$ and layer-$3$ records consume distinct auxiliary components through source layer $3$, for a total of $3$. With at least two layer-$3$ records and $n\le8$, the independent capacity outside the closed neighborhoods of the two marked $C_3$ is at most $\lfloor(8-2-1)/2\rfloor \le 2 < 3$, and an exact gap count can only reduce it. If all three records come from layer $2$, Theorem 1.3 requires $n\ge12$. The only remaining case is $n=8$ with two layer-$2$ records and one layer-$3$ record. The layer-$2$ survivors and two auxiliaries form a four-point independent set and occupy alternate columns. Up to rotation and reflection there are two cases. (i) Surviving $C_2$ at $0, 4$ and auxiliary $C_2$ at $2, 6$ force the auxiliary paths to rise at $(3, q_2), (3, q_6)$. At layer $3$ only $0, 4$ can hold a new retained $C_3$, but $0, 4$ already has a lower surviving $C_2$. (ii) Surviving $C_2$ at $0, 2$ and auxiliary $C_2$ at $4, 6$ leave only $q_1$ for the third surviving $C_3$ at layer $3$. Its lowest $N$ would bond to the $N_1$ on both sides at layer $1$, or to the surviving $C_2$ on both sides at layer $2$. Both are impossible. Q.E.D.

### 3.3 Stack Release, Layer-$4$ Consumption Bounds, and Solid Ordinary Prefix Records

**Proposition 3.6 (Eighteen-quadrant, seven-layer example of stack release from a layer-$3$ source).** Take $(n, H)=(18, 7)$ and use only half $\{q_0,\dots,q_8\}$. By Theory III, Theorem 2.2, make stable preparation $D$ by right peeling with helper $q_{17}$, then swap it with an empty half to obtain $B=D$. Apply $P \to S(q_7\text{ with a singleton } N) \to S_C(\text{pure crystal trigger layer})$ to produce target $T$:

```text
D: z  q0 q1 q2 q3 q4 q5 q6 q7 q8      T: z  q0 q1 q2 q3 q4 q5 q6 q7 q8
   6   .  .  .  .  .  .  .  .  .         6   C  N  N  .  .  .  .  .  .
   5   C  N  N  .  .  .  .  .  .         5   C  .  N  .  .  .  .  .  .
   4   C  .  N  .  C  N  N  .  C  ===>   4   C  N  N  .  .  .  .  .  .
   3   C  N  N  .  C  .  N  .  C         3   .  .  .  .  .  .  .  .  .
   2   N  N  N  N  C  N  N  N  C         2   .  .  .  .  .  N  N  .  .
   1   .  .  .  .  .  .  .  .  .         1   .  .  .  .  N  .  N  N  N
   0   .  .  .  .  N  .  .  .  N         0   N  N  N  N  P  N  N  N  P
```

The short codes follow. Join the lines for each code. The code for $D$ omits the empty layer $6$.

```text
D = --------Su------Su------------------:
    ------------------------------------:
    SuSuSuSucrSuSuSucr------------------:
    crSuSu--cr--Su--cr------------------:
    cr--Su--crSuSu--cr------------------:
    crSuSu------------------------------
T = SuSuSuSuP-SuSuSuP-------------------:
    --------Su--SuSuSu------------------:
    ----------SuSu----------------------:
    ------------------------------------:
    crSuSu------------------------------:
    cr--Su------------------------------:
    crSuSu------------------------------
```

In column $q_0$, $p=1, r=0, c=4=p+3$. Its lowest $N$ lands after one pin push, with release triggered by the subsequent pure stack $S_C$. This verifies the crystal loss by stacking in Theorem 3.3.

**Corollary 3.7 (Common consumption bound when the lowest crystal is sourced at or below layer $4$).** Fix the actual pin count $p$. Choose $m$ columns with distinct $r$ from target columns satisfying $2\le c_q-p\le4$ and bottom prefix $P^r N$ ($r<p$). Each release consumes a distinct auxiliary component in source layer $3$, hence

$$
m \le \alpha(A_3).
$$

**Proof.** The cases $c_q-p\in\{2,3\}$ were proved above. For $c_q-p=4$ ($H\ge p+5$), suppose the triggering step loses no source $C_3$. As in Theorem 3.3, no top-contact deletion reaches source layers $0\dots2$. Lemma 3.1 fixes old cells at layers $j+1$ and $j+2$ and source $C_2$. Therefore none of the record $N$ originating at layers $1, 2, 3$ can move, a contradiction. Q.E.D.

**Theorem 3.8 (Pin-only landing records with a solid ordinary prefix).** Fix the actual pin count $p$. Suppose a column has lowest surviving crystal at target layer $c$, with $k$ ordinary cells below it and bottom $P^r N$ ($r<p$). If the **solid ordinary prefix condition** holds,

$$
h = c - p \ge 2, \qquad k = h - 1,
$$

then source layers $1$ through $h-1$ are all $N$. The lowest $N$ makes its first descent directly to the ground during pin push $j=p-r$. That push deletes at least one auxiliary component passing through source layer $1$ by top contact. Stacking cannot replace the release. Choosing $m$ such columns with distinct $r$ gives a joint capacity bound across layers:

$$
m \le \min_{1 \le t \le H - p} \alpha(A_t),
$$

If the $m$ columns share the same $h$, $n \ge 4m$ still holds.

**Proof.** The source ground cell is empty and the survivor is at layer $h$, with the $h-1$ intervening slots filled by $k$ old $N$. The lowest $N$ starts at layer $1$. As in Theorem 1.2, without source $C_1$ its group before the first fall would be a pure $N$ block with a permanent lower blocker that prevents a ground landing. Thus a same-layer $N$ chain reaches source $C_1$. By Lemma 1.1 the block can be released only by top-contact deletion of that source $C_1$ component at pin push $j=p-r$. The path goes from source layer $1$ through $H-j \ge H-p \ge 3$. The $m$ components deleted at distinct rounds all cross every layer $1\dots H-p$. Applying Theorem 2.1 layer by layer gives the capacity inequality. Q.E.D.

## 4. Ground-Pin Restrictions on Cut Directions, Staggered Support-Tower Width Bounds, and Preplacement Lower Bounds

At even $n\ge4$ and shared height $H$, consider a tail after the last swap for crystal-bearing target $T$, with actual pin count $p\ge1$ so $p\le H-1$. The source exclusions below also apply to wide shapes outside $\mathcal{K}$ or to unstable shapes. Let $r_q$ count consecutive ground pins of column $q$, taking $H$ for a full column of pins. Write $K$ for the set of columns containing any crystal, and define the columns allowed by the ground-pin count:

$$
B_p = \{q \in \mathbb{Z}_n \mid r_q \ge p\},
$$

Continue to use the per-layer allowed sets $A_t$ from Section 2.

### 4.1 Global Pin Bound and Swap Orientation Constraints from Ground-Pin Prefixes

**Theorem 4.1 (An original half with a surviving crystal meets the ground-pin allowed set).** Suppose the last swap uses true post-cut halves on complementary halves $I, J$. Then

$$
G(B) \subseteq B_p, \qquad K \cap I \neq \varnothing \implies I \cap B_p \neq \varnothing, \qquad K \cap J \neq \varnothing \implies J \cap B_p \neq \varnothing,
$$

In particular, all legal routes satisfy $p \le \max_{q \in \mathbb{Z}_n} r_q$.

**Proof.** For $q \in G(B)$ every pin push inserts a ground pin there, even if the original ground crystal is deleted. No stack inserts cells into the existing ground-pin prefix, and neither falling nor truncation removes it ($p\le H-1$). Thus $r_q\ge p$. If $K \cap I \neq \varnothing$, the surviving crystal comes from nonempty original half $I$. Since [every nonempty true output has a ground cell](../../proofs/01-foundations.md#s01-07-h4), $I \cap G(B) \neq \varnothing$, so $I \cap B_p \neq \varnothing$. The same holds for $J$. Q.E.D.

For each cut direction $d$, with complementary halves $I_d, J_d$, the upper bound is a function of the target alone:

$$
U_g(T) = \max_d \min_{L \in \{I_d, J_d\},\ L \cap K \neq \varnothing} \max_{q \in L} r_q, \qquad p \le U_g(T) \le \max_{q \in \mathbb{Z}_n} r_q
$$

If $K$ does not fit in one half, $U_g(T)$ is exactly the second-largest $r_q$. For example, with $n=8, K=\{0,1,2,3,4\}$ and only $q_0, q_1$ having ground-pin count $3$ or higher (the rest $\le2$), candidate $p=3$ permits only direction `1234/5670`, and all $p\ge4$ are excluded.

### 4.2 Bound from Below-Crystal Cell Counts and Exact Inversion of Source Ground Pins

**Theorem 4.2 (Below-crystal count bound and inversion of source ground pins).** Suppose a target column has lowest surviving crystal at layer $c$ above $k$ ordinary cells. Set $\delta=1$ if there is a vacancy in layers $0\dots c-1$ and $\delta=0$ otherwise. Every legal tail satisfies

$$
p \le c - k - \delta;
$$

Write $a_q$ for the count of consecutive ground pins in that column at the start. For every column with retained crystals the exact inverse equality is

$$
a_q = \max(r_q - p, 0) \qquad (q \in K).
$$

**Proof.** The lowest surviving crystal starts at layer $h=c-p$. The $k$ old $N$ below it survive and cannot be supplied by stacks, so $h\ge k$ and $p\le c-k$. If equality holds, layers $0\dots k-1$ are consecutive grounded $N$, with a ground $C$ if $k=0$. After $p$ pin pushes the space below $C$ is full of $p$ pins and $k$ cells of type $N$ with no vacancy, excluding equality for $\delta=1$. By $\mathcal{Q}$ the source pins below the surviving crystal form a grounded prefix of length $a_q$. For $a_q>0$, each pin push adds $1$ and the crystal above prevents truncation, giving $r_q=a_q+p$. For $a_q=0$ at most $p$ new pins can appear, giving $r_q\le p$. Together these give the inverse formula. Q.E.D.

Additionally, if $q\in K$ satisfies $r_q<p$ and $k=1$, then $a_q=0$ and the empty source ground cell apply. By $\mathcal{J}$ an auxiliary crystal segment needs an $N$ separator above and below, but only one $N$ is available. In source layers $0\dots h-1$ only that single $N$ is occupied, and no auxiliary crystal can pass through the segment.

### 4.3 Low-Tower Capacity After Excluding Old Pins and the Staggered Width Bound

Consider record columns with the solid ordinary prefix condition $r_q<p,\ h_q=c_q-p\ge2,\ k_q=h_q-1$. By Theorem 3.8 each must lose an auxiliary component containing source $C_1$ at pin push $j_q=p-r_q$. Choose $m$ columns with distinct $r_q$.

**Theorem 4.3 (Ground-pin positions bound low-tower capacity).** Define the allowed set for source layer $1$ after accounting for occupied old pin cells:

$$
E_p = A_1 \cap B_p \cap \{q \in \mathbb{Z}_n \mid q \notin K \text{ or } r_q \le p + 1\},
$$

Then the $m$ distinct release events satisfy

$$
m \le \alpha(E_p) \le \alpha(A_1 \cap B_p).
$$

**Proof.** Source $C_1$ has ground support so its column belongs to $G(B)\subseteq B_p$ by Theorem 4.1. Its deletion requires membership in $A_1$. If it also belongs to $K$, Theorem 4.2 gives source ground-pin count $\max(r_q-p,0)\le1$, since otherwise a pin occupies source layer $1$. Thus the column belongs to $E_p$. Selecting a source layer-$1$ cell from each of the $m$ components deleted at different rounds gives an independent set. Q.E.D.

**Theorem 4.4 (Width lower bound for staggered source records).** Let $m\ge2$. Write the $m$ record columns as $q_1,\dots,q_m$ in cyclic order, with lowest surviving source crystal heights $h_1,\dots,h_m$. Let $e$ count gaps whose neighboring record heights satisfy $|h_i-h_{i+1}|\le1$, using indices modulo $m$. Then

$$
n \ge 3m + e
$$

In particular, when all $h_i$ lie in the same two consecutive integer heights, $e=m$, and $n\ge4m$ is still required.

**Proof.** The lowest $N_1$ of the record columns share a layer and have distinct release rounds, so the columns are pairwise nonadjacent. Let the unmarked gap widths be $g_i\ge1$, with $n=m+\sum_{i=1}^m g_i$. Assign each of the $m$ components to the gap containing its representative source $C_1$. Let gap $i$ contain $d_i$ of them, with $\sum_{i=1}^m d_i=m$. Set $t_i=\min(h_i, h_{i+1})$. The record columns at its ends are empty at layer $0$, have $N$ at layers $1\dots t_i-1$, and have retained $C$ or $N$ at layer $t_i$. An auxiliary crystal path cannot leave the gap before reaching $t_i$. A surviving $C$ on at least one side excludes the adjacent column, giving $d_i\le\lfloor g_i/2\rfloor$. If $|h_i-h_{i+1}|=0$, both ends have the same height and exclude both neighboring columns, giving $d_i\le\lfloor(g_i-1)/2\rfloor$. If $|h_i-h_{i+1}|=1$, take left height $t_i$ and right height $t_i+1$. The left endpoint also excludes auxiliary $C$ from layer $t_i+1$ to prevent vertical fusion. Each path crosses a vertical $CC$ edge from $t_i \to t_i+1$ in the same gap. Its lower endpoint cannot be in column $1$ because of the left surviving $C$, and its upper endpoint cannot be in column $g_i$ because of the right surviving $C$. The same inequality follows:

$$
d_i \le \begin{cases} \lfloor g_i / 2 \rfloor, & |h_i - h_{i+1}| \ge 2, \\ \lfloor (g_i - 1) / 2 \rfloor, & |h_i - h_{i+1}| \le 1. \end{cases}
$$

Put $\varepsilon_i = \mathbf{1}_{|h_i-h_{i+1}|\le1}$. Then $2d_i \le g_i - \varepsilon_i$. Summing over $i=1,\dots,m$ gives $\sum_{i=1}^m g_i \ge 2m + e$ and hence $n \ge 3m + e$. Q.E.D.

### 4.4 Endpoint Matching for Lower Ordinary Blocks, Fusion Path Graphs, and Exact Exclusion Examples

For $r<p$, set $L_r = \{q \in \mathbb{Z}_n \mid T \text{ has only pins in column } q \text{ at layers } 0\dots r-1 \text{ and layer } r \text{ has } N\}$. For record $i$ let $R_i$ be the maximal consecutive run in $L_{r_i}$ on the ring containing $q_i$, with outside neighbors $\partial R_i$ (take $\varnothing$ for the full ring). For candidate direction $d$ let $I$ be the half containing $q_i$ and $R_i^d$ the consecutive run in $L_{r_i}\cap I$ containing $q_i$. Define respectively:

$$
\Gamma_i = \partial R_i \cap E_p, \qquad \Gamma_i^d = \partial R_i^d \cap I \cap E_p.
$$

**Theorem 4.5 (Endpoint matching of final release towers and a necessary contact in the original half).** On release of record $i$ at push $p-r_i$, source $C_1$ of a deleted directly supporting component is in $\Gamma_i$. Thus one can choose one column from each $\Gamma_i$, each having at most two columns, with all chosen columns different and mutually nonadjacent. For any subset $J$, $|J|\le\alpha(\bigcup_{i\in J}\Gamma_i)$. In the original half one must also have $\Gamma_i^d \neq \varnothing$.

**Proof.** Before push $j_i=p-r_i$, all cells of the same-layer $N$ chain containing record $N$ later land together and generate exactly $r_i$ ground pins. Thus the chain is contained in $L_{r_i}$. Its supporting source $C_1$ belongs to $B_p$, disjoint from $L_{r_i}$, so it contacts at the outside boundary $\partial R_i \cap E_p = \Gamma_i$. Different rounds give different fusion components, making selected representatives mutually nonadjacent. If $\Gamma_i^d=\varnothing$ in the original half, record $N_1$ is in a pure $N$ block with a permanent blocker and cannot subsequently land as a whole. Q.E.D.

**Theorem 4.6 (Auxiliary fusion path graph determined by the top-contact round).** For each source $C_1$ contact deleted at pin push $j$, start $B$ contains a horizontal and vertical crystal path from layer $1$ in its column to layer $H-j$ with no higher cell. Each cell lies in its layer's $A_t$ and avoids fixed source $N$, original ground-pin prefixes, vacant cells, and columns outside $B_p$ at layers $0, 1$.

**Proof.** The component deleted only at push $j$ never fell before deletion. Its highest source layer is $H-j$, and the $CC$ path crosses layers continuously. Touching the closed neighborhood of a surviving crystal would delete that crystal, and occupying a fixed noncrystal or vacant cell would violate a source constraint. Q.E.D.

**Proposition 4.7 (Exact pin-prefix exclusion example at eight quadrants and eight layers).** Take $(n, H)=(8, 8)$. Consider zero-tail-pin target $T$, made by swapping two stable two-column corner halves, using `cr` for $C$ and `Su` for $N$:

```text
 z   q0 q1 q2 q3 q4 q5 q6 q7
 7    C  N  .  .  C  N  .  .
 6    .  N  .  .  .  N  .  .
 5    N  C  .  .  N  C  .  .
 4    P  .  .  .  P  .  .  .
 3    P  .  .  .  P  .  .  .
 2    P  .  .  .  P  .  .  .
 1    P  .  .  .  P  N  .  .
 0    P  N  .  .  P  P  .  .
```

```text
P-Su----P-P-----:P-------P-Su----:P-------P-------:P-------P-------:
P-------P-------:Sucr----Sucr----:--Su------Su----:crSu----crSu----
```

**Proof.** The columns of both halves `0123/4567` satisfy condition $A$ and are stable. Apply the [two-column corner construction](../../proofs/03-general-construction.md#s03-03-h11) and swap them once to make $T$. Suppose $T$ also has a tail with exactly $p=3$ pin pushes. Then $q_1, q_5$ are layer-$2$ source records ($m=2$, requiring shattering at pushes $3, 2$ respectively). The old bound $n\ge 4m=8$, the per-layer capacity $\min_{1\le t\le5}\alpha(A_t)=2$, and the bound before excluding old pins,

$$
B_3 = \{0, 4\}, \qquad A_1 = \{0, 2, 3, 4, 6, 7\}, \qquad \alpha(A_1 \cap B_3) = 2 = m
$$

all allow the candidate. But $q_0, q_4 \in K$ and $r_0=r_4=5$, so Theorem 4.2 inverts the old ground-pin counts to $a_0=a_4=5-3=2$. Old pins occupy source layer $1$ there. Theorem 4.3 gives $E_3=\varnothing$ and the contradiction $m=2 \le \alpha(E_3)=0$, ruling out all three-pin sources. Q.E.D.

### 4.5 Capacity Formula for Staggered Auxiliary Towers in Sealed Gaps

**Theorem 4.8 (Auxiliary-tower capacity in gaps sealed by the absence of high ordinary cells).** For the $m$ solid ordinary prefix records of Theorem 4.4, suppose every record column has no ordinary cell $N$ above its lowest surviving target crystal, with other target $C$ or pins allowed. Set $M=H-p$. In gap $i$, write $g_i$ for its width, $\Delta_i=|h_i-h_{i+1}|$ for the difference in lowest surviving source crystal heights at its ends, and $d_i$ for the number of assigned release towers. Then

$$
d_i \le \mathrm{cap}(g_i, \Delta_i) = \begin{cases} \lfloor g_i / 2 \rfloor, & g_i \text{ is odd}, \\ s - 1, & g_i = 2s \text{ and } \Delta_i \le s, \\ s, & g_i = 2s \text{ and } \Delta_i \ge s + 1. \end{cases}
$$

In particular, an even gap of width $2d$ needs a difference of at least $d+1$ between endpoint heights to accommodate the full $d$ towers. For example, a gap of four columns and difference $2$ still fits at most $1$ tower.

**Proof.** Each record column forbids auxiliary crystals at layers $0\dots M$. Empty ground and the solid ordinary prefix already occupy layers $0\dots h-1$. Suppose there is an auxiliary crystal above the surviving crystal at a layer $\le M$, and take the lowest such cell. Invariants $\mathcal{Q}, \mathcal{J}$ require an old $N$ at source layer $\le M-1$ between it and the lower survivor. This $N$ survives $p$ lifts and remains above the lowest surviving crystal, contrary to the added hypothesis. Each release tower is therefore confined to its original gap until first reaching layer $M$.

Let $\ell \le u$ be the endpoint heights ($\Delta = u-\ell$). At least one end has a surviving crystal in layer $\ell$, forbidding its neighboring column. Thus the basic bound is $d \le \lfloor g/2 \rfloor$, proving the odd case. For $g=2s$, suppose $d=s$ is attained with $\Delta \le s$. If $\Delta=0$ both ends exclude the neighboring columns, already giving $s-1$. Thus assume $\ell<u$ with left height $\ell$. Layer $\ell$ forbids column $1$, and layer $u$ forbids column $2s$, forcing the only possible arrangement of $s$ mutually unfused towers:

$$
\text{layer } \ell\colon 2, 4, \dots, 2s; \qquad \text{layer } u\colon 1, 3, \dots, 2s - 1.
$$

Truncate each tower path to the part after last leaving layer $\ell$ and before first reaching layer $u$, strictly inside the $\Delta-1$ intermediate layers. Its endpoints are in even and odd columns respectively, so each needs a horizontal $CC$ edge. If two towers use horizontal edges in the same intermediate layer, the $s$ towers need at least $s+2$ cells and $s-1$ separating vacancies, for a total of $2s+1 > 2s$ columns, a contradiction. Each intermediate layer allows at most one shift, so $s$ towers need at least $s$ intermediate layers:

$$
u - \ell - 1 \ge s \implies \Delta \ge s + 1,
$$

This is a contradiction. Q.E.D.

The local path bound is attained with sealed boundaries. For instance with $g=4, d=2, \Delta=3$, shift the towers left by one column in successive layers, with `×` indicating a forbidden boundary site:

```text
Layer     Left | 1 2 3 4 | Right
 ℓ+3       × | A . B . | C
 ℓ+2       × | A . B B | N
 ℓ+1       × | A A . B | N
 ℓ         C | . A . B | N
```

### 4.6 Obstruction by a Continuous Crystal Run, Preplacement Capacity, and Supply Lower Bounds

**Theorem 4.9 (Single-column supply bound after preplacement).** In any route using $p$ actual pin pushes, consider column $q$. Suppose an auxiliary source fusion component is deleted at push $j$ and fills every source layer from $b$ through $t$ in the column ($0\le b\le t\le H-j$). Let $\beta$ be the count of $N/P$ in the column of start $B$ below layer $b$, $v$ the target count of $N/P$ there, and $r$ the target count of consecutive ground pins there. Define the **preplacement capacity**

$$
a = \max(0, H - j - t - 1),
$$

Then the total number of single-layer stacks after push $j$ is at least

$$
\max\!\big(0,\ v - \beta - \min(p, r) - a\big).
$$

Moreover, suppose $v_0$ target cells of type $N/P$ in that column must already exist before push $k$ ($j<k\le p$). Between pushes $j$ and $k$ the number of single-layer stacks is at least

$$
\max\!\big(0,\ v_0 - \beta - \min(k - 1, r) - a\big).
$$

**Proof.** The crystal run retained until push $j$ never falls before deletion, so old cells above it and preceding upper material cannot enter below it. Before push $j$, the original layer-$t$ crystal has risen to layer $t+j-1$, and the top layer $H-1$ is truncated first. The preplaced $N/P$ above the run can survive only at input layers $t+j$ through $H-2$, at most $a$ cells. The retained $N/P$ come only from the lower start ($\le\beta$ cells), inserted pins (at most $\min(p,r)$, and at most $\min(k-1,r)$ before push $k$), preplacement above the run ($\le a$ cells), and single-layer stacks after push $j$ (at most $1$ per stack). Subtraction gives both inequalities. With $t\ge H-j-1$, $a=0$, as in the full tower in $q_0$ of $W_k$ in Theory VI. Q.E.D.

**Proposition 4.10 (The lower-branch family attains the preplacement and supply bound).** Take six quadrants ($n=6$), integers $j\ge1, H\ge j+2$ and $1\le t\le H-j,\ 1\le\ell\le H-j-1$, and a string $w$ of $N/P$ cells of length $\ell$, read from bottom to top. Let the start consist of identical three-column halves `012` and `345`. Their lower sections are fixed as $N_0, C_{1\dots t}$ in the first column, $N_0, C_{1\dots H-j}$ in the second, and $C_0$ in the third. Fix the tail pin count at $j$ and allow arbitrary preplacement of $N/P$ above the first-column crystal run and arbitrary preceding stacks. The target columns in each half must be $P^j N w$, $P^j N$, and $P^j C$ respectively. Then the minimum number of single-layer stacks after push $j$ is exactly

$$
a = \max(0, H - j - t - 1), \qquad s_{\min} = \max(0, \ell - a).
$$

**Construction and Proof.** **(Upper bound.)** Set $s=\min(\ell, a)$. Place the first $s$ cells of $w$ in layers $t+1\dots t+s$ in both first columns, giving $D_s$. Each column is continuously grounded with no crystals above pins. Prepare both halves and swap under the same cap $H$. The first two columns of each half fuse at layers $1\dots t$ into auxiliary component $R$. The third column's $C_0$ survives, separated by $N_0$. The first $j-1$ pushes lift the whole shape. The highest preplaced layer $t+s\le H-j-1$ survives truncation at push $j$. Push $j$ deletes $R$, and the $s$ preplaced cells fall in order onto $P^j N$. Then $\ell-s = \max(0, \ell-a)$ single-layer stacks supply the remaining suffix of $w$ and finish the target. **(Minimality.)** In the first column $\beta=1, v=j+1+\ell, r=j$. Substituting into Theorem 4.9 gives the lower bound $\max(0, \ell-a)$ directly. Q.E.D.

For example, take $j=2, t=4, H=10$ and string $w$ equal to `PPN`, so $a=s=3, s_{\min}=\max(0, 3-3)=0$. Source $D_3$ preplaces all three cells and yields the target after two pin pushes with no later stacks:

```text
D_3 = SuSucrSuSucr:crcr--crcr--:crcr--crcr--:crcr--crcr--:crcr--crcr--:
      P-cr--P-cr--:P-cr--P-cr--:Sucr--Sucr--:--cr----cr--
T   = P-P-P-P-P-P-:P-P-P-P-P-P-:SuSucrSuSucr:P-----P-----:P-----P-----:Su----Su----
```

```text
 z   q0 q1 q2 q3 q4 q5
 5    N  .  .  N  .  .
 4    P  .  .  P  .  .
 3    P  .  .  P  .  .
 2    N  N  C  N  N  C
 1    P  P  P  P  P  P
 0    P  P  P  P  P  P
```

This example shows that an unavoidable internal feed window must bound both the preplacement capacity $a$ above the auxiliary crystal run and the supply deadline.

## 5. Shared Exits for Candidate Sources Across Multiple Rounds

Fix the candidate pin count and cut direction. Let $G$ be the four-neighbor graph of allowed auxiliary source crystal cells. Write $g_i$ for the $i$-th required top-contact round and $B_i$ for its possible low contacts. A path can reach only source layer $H-g_i$. Any higher crystal would delete the whole fusion component earlier.

**Proposition 5.1 (Cross-layer cut-set capacity).** Within the allowed height for each round, choose a vertex set $X_i$ separating $B_i$ from its corresponding top-contact layer. For any subset $I$ of the rounds,

$$
|I|\le\alpha(G[\bigcup_{i\in I}X_i]).
$$

**Proof.** Each auxiliary crystal is at its source position from the last swap start onward. Different deletion rounds correspond to different fusion components whose cells neither coincide nor touch. Select one cell from each top-contact path in its cut set. The selection is an independent set. Q.E.D.

For a fixed candidate pin count and cut direction requiring $d$ distinct top-contact rounds, assign each candidate cell capacity $1$ and give the low contacts of each round an independent entrance; a maximum flow strictly less than $d$ rules out the candidate. Because flow paths may end at another round's top-contact layer, reaching flow $d$ is not sufficient; a manufacturing certificate must still verify adjacent fusions, pre-cut inputs, and the actual landings at each round.

## References and Proof Volume Index

| Section | Full reference proof |
|---|---|
| 1. Top-contact rounds from the shallowest crystal sources and the $4m$ width bound | [06-18 Landing constraints for the lowest source crystals and quadrant lower bound](../../proofs/06-forced-words.md#s06-18) |
| 2. Per-layer independent-set capacity bound from surviving crystals | [06-20 Per-layer capacity constraints from surviving crystals on distinct top-contact events](../../proofs/06-forced-words.md#s06-20) |
| 3. Ground landings without intermediate stops, shallow-source capacity, and solid ordinary prefixes | [06-21 Lowest ordinary cell landings and shallow-source capacity bounds](../../proofs/06-forced-words.md#s06-21) |
| 4. Ground-pin cut constraints, staggered width bounds, and preplacement supply bounds | [06-22 Ground-pin positions, swap directions, and staggered support towers](../../proofs/06-forced-words.md#s06-22) |
| 5. Shared exits and cut sets at different heights | [06-38 Cross-layer paths](../../proofs/06-forced-words.md#s06-38), [06-89 Joint filtering](../../proofs/06-forced-words.md#s06-89) |
