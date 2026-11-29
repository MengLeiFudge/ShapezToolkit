# TMAM Theory VI: Cascades of Repeated Descent and Globally Forced Operation Words

**Abstract.** From a manufacturable starting state, six quadrants suffice for a cascade of any positive number of settling passes and give the least even width. Eight quadrants can use a lower shared height cap for the same number of passes. For full targets we compare tails over all legal swap origins and single-layer feeds, and give constructions and lower bounds for arbitrarily long mandatory intermediate stacking runs. At four quadrants three consecutive pins can be the unique shortest word, and rewrites can remove certain alternating stages. When the quadrant count may grow with the sequence, the existence of an arbitrary prescribed alternating word remains open.

**Keywords:** repeated settling, pin-free support cycles, cascade constructions, single-layer stacking, shortest operation words

## 1. Stabilization Time and Shortest Words

**Definition 1.1 (Stabilization time of a fixed starting state).** Let $F$ be the single-pass settling operator of Paper I and set $F^0(X)=X$. Define

$$
d(X)=\min\{r\ge0\mid F^{r+1}(X)=F^r(X)\}.
$$

Each settling pass that changes cell positions reduces the crystal count, so the minimum exists for any manufacturable starting state. A pure crystal feed layer can trigger the pass. To construct a starting state with stabilization time $k$, give a manufacturing tree for the preparation and determine each of the $k$ successive passes.

At six quadrants and five layers, Paper IV, Theorem 2.1 gives $d(X)\le1$, and $V_3$ attains $1$. This paper allows a larger height cap to obtain several settling rounds from a given starting state.

**Definition 1.2 (Forced words after a swap).** For a target $T$, allow any legal recipes for both inputs to the final swap and for each single-layer feed. Preparation and tail share the same height cap. The letters $P,S$ denote a pin operation and a single-layer stack, respectively. If every minimum-length route gives the same sequence of letters, it is the unique shortest word. A succession of stages is forced if all legal routes pass through them in that order.

## 2. Cascades That Reuse a Descent Channel

**Theorem 2.1 (Same-column cascade).** For every $k\ge1$, at $n=8$ and $H=6k-1$ there is a manufacturable starting state $S \in \mathcal{R}(8, 6k-1)$ with $d(S)=k$. In this section $S$ denotes this cascade starting state.

The quadrants $q_0$ through $q_7$ form a ring, with $q_7$ adjacent to $q_0$. Layers are indexed from $0$. Use $C$ for crystal, $N$ for an ordinary cell, and `.` for an empty cell. Index the units from low to high by $j=0,\dots,k-1$, with base height $h_j=2+6j$.

```text
Layer       q0 q1 q2 q3 q4 q5 q6 q7
h_j+2        C  N  N  .  C  N  N  N
h_j+1        C  .  N  .  C  .  .  N
h_j          C  N  X  N  C  N  N  N
```

Use $X=N$ in the lowest unit $j=0$, and $X=C$ in the other units $j\ge1$. That bottom crystal in each upper unit isolates a single-cell trigger when it shatters. Place the following additional cells.

- At ground layer $z=0$, add one $N$ each at $q_0, q_4$.
- In each non-top unit ($0\le j\le k-2$), add one $N$ in each column of $q_0, q_4$ at each of layers $h_j+3, h_j+4$. Leave all of layer $h_j+5$ empty.

All unspecified sites are empty. Denote the preparation by $D$. Its highest occupied layer is $h_{k-1}+2=6k-2$, so the shared height cap $H=6k-1$ suffices throughout.

Within each unit, the base strip and top caps connect two three-crystal pillars into the outer frame $A_j$. The $N$ at $(h_j+1, q_7)$ contacts the crystal at $(h_j+1, q_0)$ across the ring boundary and also belongs to $A_j$. The single $N$ at $(h_j+1, q_2)$ forms the independent inner group $I_j$. The $X$ at $(h_j, q_2)$ supports $I_j$, and the left top cap of $A_j$ is in turn supported by $I_j$. These groups form a support cycle. The added ordinary cells $N$ at ground and at the pillar tops also have direct support, so $D$ is stable.

Stack a single basic $N$ in $q_3$ onto $D$. It passes through the opening in the top unit's cap and comes to rest at layer $h_{k-1}+1$. It touches the inner group at $(h_{k-1}+1, q_2)$ and the crystal at $(h_{k-1}+1, q_4)$. A stack does not regroup once the feed has landed, so $S$ retains every crystal and the top unit becomes unstable on the next application of $F$. The proof of Theorem 2.1 proceeds in three steps.

### 2.1 Manufacturing Certificates for the Two Halves

First check column condition $A$ from Paper III for each column of $D$.

- Consecutive three-crystal segments in $q_0, q_4$ are separated by `N N .`. The nearest occupied cell below the lowest segment is the ground $N$. Two ordinary cells $N$ separate consecutive segments and the site immediately above the lower segment is occupied.
- In $q_2$, the cells $X=C$ in successive units ($j\ge1$) are separated by the unit's middle $N$, cap $N$, and three empty cells. The lowest unit $j=0$ uses $X=N$, so the nearest occupied cell below the lowest crystal is still $N$ and every crystal has a middle-layer $N$ immediately above it.
- The other columns contain no crystal, and the whole shape has no pins.

In the standard orientation take the two four-column halves on $\{q_0,q_1,q_2,q_3\}$ and $\{q_4,q_5,q_6,q_7\}$.

- **Left half.** The three-crystal pillar at $q_0$ joins the two caps and interlocks with the inner cell at $(h_j+1, q_2)$. The $N$ at $(h_j, q_3)$ attaches to the right of $X$. All units are stable along with the additional pillar-top $N$ and ground $N$. When peeling from the left, remove $q_0$ and add a full-height ordinary pillar at $q_4$. The base strip at each stage reaches the pillar via $q_3$ and grounds $X$. The middle cell $(h_j+1, q_2)$ rests on $X$ and supports the top cap through its $N$. Further peeling of $q_1, q_2$ preserves ground support and reaches a stable crystal-free base case.
- **Right half.** The three-crystal pillar at $q_4$ joins the right top and bottom caps. In this half $(h_j+1, q_7)$ is the inner cell and interlocks with the frame. Peel $q_4$ and add a full-height ordinary pillar at $q_0$. All retained horizontal strips and middle cells reach the pillar via $q_7$, giving a stable crystal-free base case.

Paper III, Theorem 2.2 therefore gives a manufacturing tree for each half within height cap $H$. Each half occupies only the side to be retained, so the swap's cuts delete no crystal. After assembly the right-half cell at $(h_j+1, q_7)$ joins the whole exterior and $(h_j+1, q_2)$ on the left remains independent. The result is the stable preparation $D \in \mathcal{R}(8, H)$, and one basic single-cell stack gives $S \in \mathcal{R}(8, H)$.

### 2.2 Propagation by a Single Trigger Cell

Suppose a non-lowest unit with base height $h = h_j$ and $j\ge1$ has an ordinary cell at its middle position $(h+1, q_3)$. At the next regrouping, $A_j, I_j$ and the trigger merge into one group without an external support and fall, shattering all $7$ crystals in that unit. Its original base strip `C N C N C N N N` breaks into three ordinary blocks: one $N$ in $q_1$, one $N$ in $q_3$, and three consecutive $N$ in $q_5 \sim q_7$. The next lower unit has base layer $h-6$.

- The single $N$ at $q_1$ is caught by the lower unit's left cap at $(h-4, q_1)$ and cannot enter the interior.
- The three consecutive $N$ in $q_5 \sim q_7$ are caught by the lower right cap.
- **The single $N$ in $q_3$ passes through the gap in the lower unit's cap at $q_3$ and lands in its middle layer at $(h-5, q_3)$.** The base strip at $(h-6, q_3)$ stops it, and it touches both the inner group at $(h-5, q_2)$ and the crystal pillar at $(h-5, q_4)$ at its new layer.

Column $q_3$ recreates the next trigger exactly. During this pass the next lower unit's old groups still support each other and remain stationary until the following pass. The staggered construction in Section 2.4 offsets the columns at each level to bypass the lower caps. Here, shattering the crystal in the base strip isolates an ordinary single cell, so all $k$ units use the same descent channel $q_3$.

### 2.3 Induction and Termination

In any round, the topmost surviving unit's caps and pillars keep all falling feed at or above its top layer, except the single $N$ at $q_3$ just released from the previous unit's base strip.

1. Left ordinary fragments contain $q_1$ or $q_2$. The cap at $q_1, q_2$ blocks them from entering the middle gap.
2. A trigger formerly at $q_3$ has adhered to the same-layer inner cell at $q_2$ to form the pair $q_2, q_3$. The next lower $q_2$ cap catches it upon descent, so it cannot skip levels.
3. Right fragments and the original single cell at $(h+1, q_7)$ are contained in $q_5 \sim q_7$ and are caught by the full right cap.
4. The added $N$ cells at the tops of $q_0, q_4$ descend vertically in their columns and land on the next surviving crystal pillars. They cannot move horizontally into $q_3$.
5. Regrouping can only widen a residual ordinary block from a shattered higher unit, so a block already spanning $q_2, q_3$ cannot become the single cell $q_3$.

Each unit awaiting a trigger has an empty layer immediately below its base. For higher units the additional $N$ below reaches only $h-2$, and below the lowest unit $z=1$ is entirely empty. The connected exterior must therefore fall. By induction each round shatters exactly one unit. The upper $k-1$ units each contain $7$ crystals, and the bottom unit contains $6$, so

$$
c(S)=7k-1, \qquad c(F^r(S))=7(k-r)-1 \quad (0\le r<k), \qquad c(F^k(S))=0, \qquad F^{k+1}(S)=F^k(S).
$$

Pass $k$ clears the last $6$ crystals and settles all ordinary blocks. Thus $d(S)=k$. This proves Theorem 2.1. Q.E.D.

**Corollary 2.2 (Known height upper bounds).** At stabilization time $k$ the same-column cascade at eight quadrants uses height $6k-1$. A single staggered chain uses $n=2k+6$ quadrants and $H=5k+1$ layers. These constructions give $H_{\min}(k)\le\min(6k-1,5k+1)$.

### 2.4 Two Space Tradeoffs for a Three-Pass Cascade

In the two-half construction with horizontally staggered frames, the trigger released by stage $j$ falls through a gap in the next lower frame. At twenty quadrants and twenty-one layers both halves have three stages, each with six crystals that will shatter. Four additional top crystals are linked in a separate cycle. The original ordinary ring in layer 18 provides a second measurement for distinguishing the successive outputs.

| Settling passes | Crystals remaining | Layer of the original ordinary strip |
|---|---:|---:|
| 0 | 40 | 18 |
| 1 | 28 | 16 |
| 2 | 16 | 14 |
| 3 | 4 | 10 |
| 4 | 4 | 10 |

The first released ordinary cell falls from layer 13 to layer 9, and the second from layer 8 to layer 4. Both complete the connection to the next frame at the end of their settling passes. The lowest frame starts at layer 3, so the three ordinary cells produced by shattering in its edge column can stack no higher than layer 2 and cannot ground the frame from the side. The four crystals that survive still belong to two mutually supported groups.

The single-chain construction puts the left edge of frame $j$ in column $2j$, connecting auxiliary crystals to one top-contact pillar. Assemble the preparation on the two sides with the outer-pillar method of Paper III. After a pin deletes the auxiliary pillar, the frames start at layers $3+5j$. Stack a single ordinary cell in the top gap to start the cascade. Each newly shattered frame releases exactly one ordinary cell into the next unit, and the next cap catches the other horizontal fragments. Exactly six crystals vanish per pass, yielding the twelve-quadrant, sixteen-layer instance in Corollary 2.2. The reference index entry `05-03` gives the full positions and construction.

### 2.5 Six-Quadrant Cascades of Arbitrary Length

**Theorem 2.3 (Minimum even width).** For every $k\ge1$ at $n=6,H=8k$, there is a manufacturable starting state $S$ with $d(S)=k$. Six is the least even width for any positive stabilization time.

**Construction and Proof.** Use $h=5+8j$ for stages $j=0,\dots,k-1$. The lowest unit has $X=N$ and the others have $X=C$. Add a ground $N$ in each spine column $q_0,q_5$. Above each spine of a non-top unit add a consecutive pair of $N$. All other sites are empty.

```text
Layer    q0 q1 q2 | q3 q4 q5
h+2       C  N  N |  .  .  .
h+1       C  .  N |  .  N  C
h         C  N  N |  N  N  C
h-1       C  N  N |  N  .  C
h-2       .  .  . |  N  N  C
h-3       .  .  . |  N  X  C
```

Each left or right triple has a support cycle. The inner cells are in layer $h+1$ of $q_2$ and layer $h-1$ of $q_3$, respectively. Every column satisfies $A$. Peel each half from its outer spine, with an ordinary helper at the inner end transferring support, so Paper III, Theorem 2.2 supplies the construction. After a swap the spines meet at the diametrically opposite seam, and the right inner cell also joins the outer group through layer $h-1$. The left inner cell still maintains the cycle in each unit.

Stack a single cell in $q_3$. It lands at the top unit's layer $h+1$ and joins the inner and outer groups. At the next pass the unit's crystals shatter. In any unit above the bottom, shattering $X$ in the lowest row releases a single ordinary cell in $q_3$ to feed the next unit. Other same-column falling feed has an ordinary partner in $q_2$ or $q_4$ that encounters the next cap or wing. On writeback the new single cell merges the lower inner and outer groups. Gaps between crystal spines and the same-column landing ensure that the merged group has no support. Inductively one unit shatters each round and everything eventually settles. At two and four quadrants all manufacturable states are in $\mathcal{K}$, so six is the minimum even width. Q.E.D.


## 3. A Mandatory Stacking Run Between Two Pins

**Theorem 3.1 (Global intermediate window).** Fix four quadrants ($n=4$). For each $k\ge1$ take the shared height cap $H=k+11$. There is a manufacturable target $W_k \in \mathcal{R}(4, k+11)$ such that every tail recipe from any legal swap starting state contains exactly two pin operations and at least $k$ single-layer stacks between them. Its unique shortest operation word is $P S^k P$.

In the table, layers start at $0$, empty intervals carry no material, and ordinary cells and crystals each use a single legal label. Define $W_k$ as follows.

| Column | Pins $P$ | Ordinary cells $N$ | Retained crystals $C$ |
|---|---|---|---|
| $q_0$ | None | $0,\,5,\,6,\,8\dots k+7,\,k+9$ | $7$ |
| $q_1$ | $0,\,1,\,3$ | $2,\,4,\,9\dots k+7,\,k+9$ | None |
| $q_2$ | $0,\,1$ | $2,\,3,\,4$ | None |
| $q_3$ | $0,\,1;\ 6\dots k+8$ | $2,\,k+9$ | $4,\,5$ |

At $k=1$, the interval $9\dots k+7$ is empty. Starting at layer $8$, $q_0$ has $k$ consecutive $N$, a gap at layer $k+8$, and a roof $N$ at layer $k+9$. Column $q_1$ likewise has a gap at $k+8$ and a roof $N$ at $k+9$. The old roof in $q_3$ lies at layer $k+9$, supported by a continuous pin chain. Define the corresponding preparation $D_k$ as follows.

| Column | Pins $P$ | Ordinary cells $N$ | Crystals $C$ |
|---|---|---|---|
| $q_0$ | None | $1,\,3,\,4,\,6$ | Retained $5$, auxiliary $7\dots k+10$ |
| $q_1$ | $5$ | $0,\,7$ | Auxiliary $1\dots 4$ |
| $q_2$ | None | $0,\,1,\,2$ | Auxiliary $4\dots k+9$ |
| $q_3$ | $4\dots k+6$ | $0,\,k+7$ | Retained $2,\,3$ |

Split into halves $\{q_0,q_1\}$ and $\{q_2,q_3\}$. In the left half the grounded auxiliary tower at $q_1$ holds the low strip. The retained crystal and high auxiliary tower in $q_0$ rest on $N$ below. The $N$ at $(7, q_1)$ hangs from the side of the high tower at $q_0$. In the right half the retained crystal pair is grounded through low $N$ at $q_2$, and the high auxiliary tower at $q_2$ connects back to that pair through the old roof and continuous pins at $q_3$. Both halves are stable. Each column satisfies the Paper II conditions $A$ and $D/E$. The cell directly beneath $(2, q_2)$ is $(1, q_2)$, $(0, q_3)$ touches ground, and the upper regions contain only continuous crystal towers and pin chains. Paper II, Theorem 3.1 therefore builds the halves within the shared cap $H=k+11$, with occupied cells up to layer $H-1=k+10$. A single swap gives $D_k$. The proof of Theorem 3.1 follows in six steps.

### 3.1 Construction Attaining the Upper Bound

Apply the first pin $P$ to $D_k$. Top contact deletes the high auxiliary tower at $q_0$. The fusion component $R$ comprising the low tower at $q_1$ and high tower at $q_2$ survives and rises as a unit to the top. This gives the following positions.

- The highest ordinary cell in $q_0$ is at layer $7$, and the suspended $N$ at $(8, q_1)$ still adheres to the auxiliary tower in $q_2$.
- The old roof in $q_3$ is at layer $k+8$, with its pin chain extending from layer $5$ through $k+7$.
- The auxiliary tower in $q_2$ rises to layer $k+10 = H-1$.

Apply $k$ consecutive single-layer stacks $S$, each with a horizontal pair of $N$ on $q_0, q_1$. Their consecutive landings are $9, 10, \dots, k+8$. The first feed is blocked by $(8, q_1)$, each remaining pair lands on the preceding one, and all adhere horizontally to the auxiliary tower in $q_2$.

Apply the second pin $P$, deleting fusion component $R$ by top contact. The highest new pair of $N$ rises to layer $k+9$, adheres to the old roof in $q_3$, and is held by the pin chain in $q_3$. The remaining $k-1$ new pairs of $N$ first rise to layers $10$ through $k+8$ and then, after loss of $R$, descend by one layer to $9$ through $k+7$. The lowest pair is caught by the old $N$ at layer $8$ of $q_0$, and the others stack above it. Low material settles at the same time. The low $N$ in $q_0$ lands on the ground $z=0$. The previously suspended pin and $N$ in $q_1$ land at layers $3$ and $4$ respectively. The retained crystals are at $(7, q_0)$ and $(4, q_3), (5, q_3)$, giving $W_k$ cell for cell.

### 3.2 Pin-Count Upper Bound and Exclusion of Zero Pins

In $W_k$ the lowest retained crystal in $q_3$ is at layer $4$, with two ground pins and the $N$ at $(2, q_3)$ beneath it. The below-crystal count and pin-prefix bounds give $p\le\max(2,4-2)=2$ directly.

If $p=0$, the four-quadrant tail stays in $\mathcal{K}$. Since basic stacking adds only above column tops, the ordinary cell $(5, q_0)$ below retained crystal $(7, q_0)$ must be preset in the final swap output. In the orientation $\{q_0,q_1\}$, $(5, q_0)$ has neither a non-pin neighbor at its layer nor direct support below. In orientation $\{q_3,q_0\}$, $(5, q_0)$ forms an adhesive group with the retained crystal pair in $q_3$, with empty space below. The upper ordinary layers and the pin chain do not touch the low group. Neither cut orientation retains it stably, so zero pins are impossible.

### 3.3 Low Skeletons and the Old Roof in the Two Cases

Let $X$ be the first pin input and $p$ the actual pin count. Working backward from retained crystals, old cells below them, and supports in the original true halves leaves only orientation $\{q_0,q_1\}/\{q_2,q_3\}$ in both cases. The two low skeletons are below. See Volume 06 entries `06-02` and `06-03` for the cellwise exclusions.

| $p$ | Low part of $q_0$ | Low part of $q_3$ | Low part of $q_2$ | Component $R$ deleted at the final pin |
|---|---|---|---|---|
| $1$ | $C_6$, $N_2,N_4,N_5$ | $C_3,C_4$, $N_1$ | $P_0,N_1,N_2,N_3$, empty $4$ | $C_4,C_5$ at $q_1$, rising through $(6,q_2)$ |
| $2$ | $C_5$, $N_1,N_3,N_4$ | $C_2,C_3$, $N_0$, empty $1$ | $N_0,N_1,N_2$, empty $3$ | $C_1\dots C_4$ at $q_1$, connected to $C_4,C_5$ at $q_2$ |

The high tower $R$ in the original right half cannot connect to ground along $q_2$. There is no auxiliary crystal above the retained pair at $q_3$. Its support must therefore pass through the ordinary roof and pin chain in $q_3$. Consider $p=1$ first. The last pin output $E$ lies in $\mathcal{K}$ and is a lower prefix of $W_k$ in each column, containing all retained crystals.

In the original right half, let $t$ be the height of the ordinary support cell that connects the high tower into $q_3$. This retained $N$ can only become the unique high $N$ at $(k+9, q_3)$, so $t\ge k+8$. The continuous pins below it from layer $5$ onward all survive. The target chain has length $k+3$, so $t\le k+8$. A roof at $t$ high enough to be truncated would leave more pins below, and a suspended pin cycle would also leave an extra $N$ below the chain. Thus $t=k+8$. State $X$ in $q_3$ contains the pins from layer $5$ through $k+7$ and $(k+8, q_3)=N$, and auxiliary crystal in $q_2$ is continuous from layer $6$ through $k+8$.

So $E$ already contains $(k+9, q_3)=N$. The roofs of $q_0, q_1$ at the same level cannot be stacked after $E$. Feed omitting $q_3$ has permitted column tops at most $k+7$ and would land at $k+8$. Feed extending into $q_3$ is blocked by the old roof up to $k+10$. Feed extending into $q_2$ would leave an extra ordinary cell, with no later deletion of a temporary spacer. Neither roof can fall into place from a higher layer during the pin pass, because layer $k+8$ has only $q_3$ pins and no support that could set the landing without a conflict. Thus the roofs in $q_0, q_1$ of $X$ are already at layer $k+8$, and all target material below them is already in place in $E$.

### 3.4 Both Low Arrangements for One Pin Lead to Contradictions

In $X$ the space above the retained crystal in $q_0$ at layer $6$ and below the roof at layer $k+8$ must hold $k$ ordinary cells $N$ destined for layers $8$ through $k+7$. The permitted sites $7\dots k+7$ number $k+1$, so exactly one contains no $N$.

The old target pin at $(1, q_1)$ must come from the ground pin at $(0, q_1)$ in $X$. Otherwise $\mathcal{Q}$ would place it above the auxiliary crystal $(5, q_1)$. Together with $N_2, P_3, N_4$ and the $k-1$ higher $N$ cells, there would be $k+3$ cells to fit into the $k+2$ positions $6\dots k+7$ below the roof. Likewise the non-ground pin at $(3, q_1)$ must lie above $(5, q_1)$ in $X$ and leave room for $k$ $N$ cells. It can only lie at layer $6$ or $7$. At layer $7$, putting $C$ directly below at $(6, q_1)$ would fuse it with the retained crystal $(6, q_0)$, putting $N$ would hold an extra cell at $(7, q_1)$, and putting $P$ would exceed the pin count. Thus the pin is at $(6, q_1)$. The lowest ordinary cell above it, denoted by $V$, is at layer $7$ or $8$. Since $V$ must fall to $(4, q_1)$, it cannot adhere to same-layer $N$ in $q_0$. Hence the only layer without $N$ in $q_0$ is the layer of $V$.

- **If $V$ is at layer $7$.** The lowest upper $N$ of $q_0$ lies at $(8, q_0)$. The site $(8, q_1)$ is empty, since the horizontal pair could not separate into $(8, q_0)$ and a higher cell in $q_1$. In the original left half, $(8, q_0)$ has no direct support and $(8, q_1)$ is above a non-ground pin and cannot contain crystal. Prior feed on $q_0$ alone lands at $(7, q_0)$. Including $q_1$ leaves an extra $(8, q_1)$. Including $q_3$ conflicts with the pin chain.
- **If $V$ is at layer $8$.** The cell $(7, q_0)=N$ is fixed and $(7, q_1)$ is empty. If $V$ is in the original left half, only $(8, q_0)=C$ can support it. The crystal has $(7, q_0)=N$ below, $(9, q_0)=N$ above, and $V$ and $(8, q_3)=P$ to its two sides. It is isolated and directly supported, so it cannot be deleted by top contact or shattered by descent. If prior stacking supplies $V$, feed in one column lands at $(7, q_1)$. Including $q_0$ leaves the forbidden $(8, q_0)=N$, and including $q_2$ is blocked by the tower above the roof.

Both cases contradict manufacturability. Hence $p=1$ is impossible and every legal route uses exactly two pins.

### 3.5 The Two-Pin Route Fixes the Intermediate Gaps

Let $p=2$ and write $Y$ for the second pin input. Stacking is allowed in all three intervals. From the low skeleton in Section 3.3, the low $N$ of $q_0$ must reach ground after the second pin. Its support $R$ is grounded, so it can only disappear by top contact at that step, with its highest cell at $H-2=k+9$ in $X$.

Repeating the count for the original right roof and pins in Section 3.3 with two lifts, the old roof can only be at $(k+7, q_3)$, the pins occupy layers $4\dots k+6$, and $R$ is continuous in $q_2$ through layers $4\dots k+7$. Thus just before the second pin, $Y$ has pins in $q_3$ at layers $5\dots k+7$, the roof $(k+8, q_3)=N$, and continuous crystals in $q_2$ at $5\dots k+8$. The old roof again forces the roofs of $q_0, q_1$ in $Y$ to be in place at layer $k+8$, with no way to insert their underlying material after the second pin. Repeating the layer count of Section 3.4 in $Y$, putting $V$ at layer $7$ would leave $(8, q_0)=N$ unsupported in legal state $Y$. Thus $V$ lies at $(8, q_1)$. In $Y$, column $q_0$ has $N_7$, empty $8$, $N_9\dots N_{k+7}$, and roof $N_{k+8}$. Column $q_1$ has $P_6$, empty $7$, $V_8$, $N_9\dots N_{k+7}$, and roof $N_{k+8}$. The gap at $(8, q_0)$ cannot hide an isolated auxiliary crystal either.

### 3.6 All $k$ Ordinary Cells Must Be Fed Between the Pins

In $Y$, the cell $(8, q_1)=V$ has an empty cell directly beneath it. Intermediate stacking cannot supply it. Including $q_0$ fills the forbidden site $(8, q_0)$, and including $q_2$ hits the auxiliary tower. Nor can the cell settle in the unsupported layer $8$ during the first pin. Thus the first pin input $X$ already contains $(7, q_1)=V$ and $(5, q_1)=P$, with $(6, q_1)$ empty. Similarly $V$ cannot come from prior stacking. In the original left half it must be supported by $(7, q_0)=C$, which is fixed by $(6, q_0)=N$ directly beneath. That crystal must disappear after the first pin and so is deleted by top contact at that pin. The non-ground pins of $q_1$ forbid higher crystal there and the pin chain of $q_3$ also blocks lateral passage. Thus this auxiliary tower is continuous in $q_0$ from layer $7$ through $H-1$. Arbitrary prior stacking does not change this constraint.

Consider the $k$ ordinary cells of $Y$ in column $q_0$ at layers $9$ through $k+8$. They cannot originate in $X$ before the first pin. In $X$, column $q_0$ from layer $7$ upward is all auxiliary crystal, and ordinary cells lower down can rise only to layer $7$ in one lift. They also cannot be supplied after the second pin by passing through the existing roof. Thus all $k$ ordinary cells must be fed by single-layer stacks between the pins. Each feed contributes at most one cell to $q_0$, so at least $k$ stacks are required in that interval. The $k+2$-step construction of Section 3.1 gives minimum length $k+2$. Every shortest route has the unique word $P S^k P$. This proves Theorem 3.1. Q.E.D.

## 4. Count Lower Bounds, Rewrites, and Open Problems

**Proposition 4.1 (Shortest words for representative targets).** At four quadrants and twelve layers, take $T_2=W_1$ and apply one more pin to obtain $T_3$. Their shortest words are $P S P$ and $P S P P$, respectively. A four-quadrant eleven-layer target $E$ has shortest word $P P P$. For every even $n\ge4$ and every $k\ge1$ there is also a target family of height $k+3$ with shortest word $P S^k$.

**Proof outline.** Target $T_2$ is the $k=1$ case of Theorem 3.1. Entries `06-04` and `06-05` give the four-step construction of $T_3$ and exclude shorter origins. For $E$, neither orientation clears the low supports and retains the right-half support cycle within two pins. A three-pin origin attains the target cell by cell. For the final-run family, the auxiliary tower occupies the feed channel before the sole pin, so the $k$ ordinary cells in the gap column must be fed one layer at a time afterward. The positions and the exclusion over all origins for these two families are in Volume 06 entries `06-09` and `06-07`. Q.E.D.

**Proposition 4.2 (Rewriting alternating stages at four quadrants).** For any four-quadrant route $P S^b P S^c P$ with $b,c\ge1$, there is a choice of legal origins or feeds that removes at least one intermediate stacking run, uses no more pins, and adds at most one single-layer stack. The endpoint is unchanged, so any common suffix can follow it.

**Proof.** Classify pins into $D$ and $L$ according to whether deletion propagates below the top layer through vertically adjacent crystals. In pin order, three consecutive $D$ events are geometrically impossible at four quadrants. If the first pin is $L$, absorb it into preparation of both halves. If one of the later pins is $L$, move the preceding stacking run after that pin. It takes at most one layer of feed to supply the pins that would have arisen in columns newly occupied at ground by the old run. Replay the retained blocks in their original order. Other old cells and landings rise together, yielding the same final positions. The reference index entry `06-11` provides the hypotheses and the complete argument for both cut orientations. Q.E.D.

**Example 4.3 (Raising the target and changing the origin).** For $r\ge2$, raise the twelve-layer target $T_2$ by $r$ layers and preset $r$ pins from ground in each column, with shared cap $H=r+11$. Extending the original recipe by further lifts gives a route with $r+2$ tail pins. Choosing different manufacturable halves lets us preset bottom pins and extend the support tower, obtaining the same target with $P S P$. The feasible pin counts are all integers from 2 through $r+2$. Raising the finished shape alone therefore does not force additional pins. A shorter tail can be excluded only with constraints on the source pin prefixes as well.

Thus four quadrants cannot force all routes to keep two stacking windows among three pins. For **shortest** routes, however, the extra step in a rewrite affects the comparison. Ground occupancy can compare equal-length alternating routes and gives an eight-pin upper bound for a unique shortest fully alternating word starting with a pin. Shallow-origin landing records and capacity constraints give further width lower bounds. See `06-12`, `06-18`, and `06-20` for the complete results. At six quadrants, if all retained crystals originate in the lowest two layers of the swap starting state, the same target has a recipe with at most two top-contact crystal deletions. Other pins can serve only to raise material. These restrictions concern the width or the origin. It remains to prove or disprove that for every finite sequence of positive integers, one can choose an even width, a shared height cap, and a target forcing that sequence for all legal origins.

## References and Proof Volume Index

| Scope in this paper | Full proofs |
|---|---|
| Repeated units and width-height bounds | [05-02 Swap of two halves](../../proofs/05-cascades.md#s05-02), [05-03 Space bounds and a single chain](../../proofs/05-cascades.md#s05-03), [05-04 Same-column reuse at eight quadrants](../../proofs/05-cascades.md#s05-04), [05-05 Six-quadrant width lower bound](../../proofs/05-cascades.md#s05-05) |
| Final run, intermediate window, and consecutive pins | [06-07 Complete word $P S^k$ at arbitrary length, explicit target and global lower bound](../../proofs/06-forced-words.md#s06-07), [06-08 Arbitrarily long mandatory stacking between two pins](../../proofs/06-forced-words.md#s06-08), [06-09 Three consecutive pins as the global shortest word](../../proofs/06-forced-words.md#s06-09) |
| Counts and positions in the twelve-layer examples | [06-01 Forced pins and stacking after swap, global alternation and the arbitrary-sequence problem](../../proofs/06-forced-words.md#s06-01), [06-02 No one-pin route to $T_2$ from any swap starting state](../../proofs/06-forced-words.md#s06-02), [06-03 $T_2$ forces stacking between two pins, exclusion over all swap starting states](../../proofs/06-forced-words.md#s06-03), [06-04 Minimum tail-pin count for $T_3$, three from any swap starting state](../../proofs/06-forced-words.md#s06-04), [06-05 The exact shortest tail word for $T_3$ is $P\to S\to P\to P$](../../proofs/06-forced-words.md#s06-05) |
| Rewrites and limits of extension | [06-10 Obstructions to arbitrary forced sequences, initial lifts and final pin additions](../../proofs/06-forced-words.md#s06-10), [06-11 Three pins cannot be forced to alternate at four quadrants](../../proofs/06-forced-words.md#s06-11), [07-01 Geometry of three top-contact deletions and roof elimination at four quadrants](../../proofs/07-reductions.md#s07-01), [07-08 Two-deletion rewrite for origins in the lowest two layers at six quadrants](../../proofs/07-reductions.md#s07-08) |
