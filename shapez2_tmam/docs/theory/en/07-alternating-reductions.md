# TMAM Theory VII: Alternating Reductions, Normal Forms, and Multiwindow Families

**Abstract.** This paper compares pin pushes and single-layer stacks after the last swap under one shared manufacturing height cap. At four quadrants a pin push with no downward shattering can move across a stack segment at a cost determined exactly by newly occupied ground columns. A unique shortest word that starts with a pin push and is fully alternating contains at most eight pin pushes. Cross-half support, limits on preplacement, and roof deadlines give forced segments at four and six quadrants. At greater width, four records of ground landings eliminate candidate pin counts and force five pin pushes with four internal feed segments of arbitrary lengths. For fixed sources or fixed pin counts, the respective geometric conditions reduce supply to interval counting, giving minimum lengths, tied shortest words, and quota costs.

**Keywords:** alternating operations, local rearrangement, inversion normal form, unique shortest word, three-column settlement stability, multiwindow families

## 1. Quantifiers, Local Rewrites Across $L$, and the Fully Alternating Bound

### 1.1 Model and Three Types of Quantification

Fix four quadrants ($n=4$), shared height cap $H\ge2$, and 0-indexed layers $z\in\{0,\dots,H-1\}$. The letters $P, S$ denote a pin push ($\mathrm{Pin}$) and a single-layer stack ($\mathrm{Stack}$). The symbols $N, C$ denote ordinary cells and crystals, and $P$ denotes the pin material (called a pin in prose to distinguish it from the operation). Absorb rotations into the orientations of the starting shape and upper materials. Both half-shapes and all upper materials can be legally prepared under the same height cap $H$ as the tail.

Start $B$ must come from the last swap ($\mathrm{Swap}$) of two true post-cut halves. The start $B$ and all upper materials may be reselected freely. The cost counts only $P, S$ operations after that swap. Let $d(T)$ be the minimum total tail length for target $T$. We distinguish three types of quantification.

- **Necessary stage.** Every legal route passes through the specified stage.
- **Unique shortest operation word.** All routes of length $d(T)$ have the same $P/S$ word. Sources and upper materials may differ.
- **A shortest operation word.** Some route of length $d(T)$ has the specified word, with ties allowed.

The eight-pin bound applies under the second type when the unique shortest operation word **starts with $P$ and places single-layer stacks between every pair of adjacent $P$ events**; under the third type, equal-length alternatives may coexist as tied shortest routes. Here a shortest word minimizes the combined count of pin pushes and single-layer stacks; by comparison, Theory IV, Theorem 4.2 allows start reselection at six quadrants and five layers and bounds only the number of tail pins by two.

Classify pin pushes by the input crystal positions.
- $D$: A column has $C$ at both layers $H-2, H-1$, so fusion deletion propagates below the top layer.
- $L$: No column has consecutive top-layer crystals $CC$. An isolated fusion component in the top layer may still shatter, but deletion does not propagate downward.

We use four facts: [all manufacturable four-quadrant outputs belong to $\mathcal{K}$](../../proofs/01-foundations.md#s01-06), so stacking preserves old cells and appends only $N$ or pins above column tops, [every nonempty legal output has a ground cell](../../proofs/01-foundations.md#s01-07-h4), [ground occupancy is nondecreasing along a tail](../../proofs/01-foundations.md#s01-08-h12), and [the pin subsequence cannot contain three consecutive $D$ events, namely $DDD$](../../proofs/07-reductions.md#s07-01-h2). Stacks may intervene between pin pushes. Insufficient height for the required crystals also excludes $DDD$.

Let $G(X)$ be the set of occupied ground columns of state $X$. Stacking preserves old ground cells. Pin push inserts pins in all previously occupied ground columns, even when the original ground $C$ shatters. Thus $G$ is nondecreasing along a tail, with at most one transition to ground occupancy per column.

### 1.2 Local Rewrites Across $L$ and Their Exact Cost

**Lemma 1.1 (At most one extra pin layer).** Let $X_0 \to S_1 \to X_1 \to \dots \to S_m \to X_m \to L$ be a legal four-quadrant path with single-layer upper materials. Set $G = G(X_m) \setminus G(X_0)$. There is a rewrite from the same start $X_0$ to the same final state $L(X_m)$:

$$
S^m L \implies L S^r, \qquad r \le m + \delta, \qquad \delta = \begin{cases} 0, & G = \varnothing, \\ 1, & G \neq \varnothing. \end{cases}
$$

The single-layer upper materials may be reselected, and any suffix can follow the rewritten path unchanged.

**Proof.** All $X_i \in \mathcal{K}$, so stacking preserves old cells and crystal positions. Since $X_m$ meets the $L$ condition, $X_0$ also meets the $L$ condition. Operation $L$ removes only separate non-pin groups and pins at the top layer, lifts the lower portion, and inserts ground pins in the originally occupied ground columns. The lower portion does not fall.

A new upper cell can land on the ground only in a wholly empty column because it cannot pass an old column top. Thus all columns in $G$ are empty in $X_0$. Apply $L$ to $X_0$ to obtain $L(X_0)$. If $G \neq \varnothing$, stack one all-pin base layer to add ground pins in all columns of $G$. Omit the step when $G = \varnothing$.

Process the upper materials in their original order. Remove crystals that cannot survive and discard each remaining horizontal $N$ block or singleton pin if its original landing was at $H-1$ or above. The blocks in each upper material occupy disjoint columns, so the filtered material is still a legal single layer. Blocks that formerly landed on ground now land on the preplaced ground pins. Other retained blocks meet their old blockers lifted by one layer, so all retained landings shift up exactly one layer. Adding the pins early cannot obstruct an earlier retained block, since no earlier upper material occupied the column before its first ground cell. Omitting overheight blocks does not change retained landings because any later block supported by one would also fail to survive $L$. Induction over the stacks gives $L(X_m)$ with at most $m$ filtered layers and one pin layer. Q.E.D.

**Proposition 1.2 (One extra stack can be necessary locally).** For each $m\ge1$, there is a fixed legal start $X$ such that rewriting $S^m L$ into $L S^*$ needs at least $m+1$ single-layer stacks.

**Construction and Proof.** Set $H=m+2$. Let $X$ contain only a single ground crystal at $(0, q_0)$, with $q_2$ entirely empty. Stack a singleton $N$ in $q_2$ a total of $m$ times, making an ordinary column at $z=0\dots m-1$, then apply $L$. The target $Y$ is:

| Column | Occupied cells from the ground up |
|---|---|
| $q_0$ | Pin, $C$ |
| $q_2$ | Pin, followed by $m$ consecutive $N$ |
| $q_1, q_3$ | Empty |

Each column stays continuously grounded. A single-column crystal construction makes $X$. Before $L$, the highest $N$ is at layer $m-1$ and the $C$ is on the ground, so truncation and downward deletion remove nothing. If $L$ is applied first to the same $X$, $q_2$ remains entirely empty in $L(X)$. The target $Y$ contains $m+1$ cells at $q_2$, and one single-layer upper material adds at most one cell there. At least $m+1$ stacks are needed. Adding a ground pin at $q_2$ and then $m$ cells of $N$ meets the bound. For $m=2$ the target short code is:

```text
P---P---:cr--Cu--:----Cu--
```

If the swap start may change, both full columns can be prepared independently and swapped directly into $Y$. Proposition 1.2 measures the rewrite cost at a fixed start. Q.E.D.

### 1.3 First-Step Constraints and Inversion Normal Form

**Lemma 1.3 (The first pin push on a shortest route has type $D$).** If the first pin push of a four-quadrant tail is $L$, possibly preceded by single-layer stacks, reselecting the legal swap start eliminates the pin push without increasing the stack count.

**Proof.** The crystal components removed by $L$ occupy only the top layer $H-1$. Traced back to the start $B$ they still occupy only the top layer. Use [legal top-cap replacement](../../proofs/07-reductions.md#s07-01-h6) to turn them into $N$ while preserving non-pin bonds, support, and the final output. The first pin push now sees no crystal in the top layer.

Assign the new ground blocks from the stacks before the first pin push to the two original halves. They occupy previously empty columns and can land on the ground. Apply pin push separately to the two halves and swap. The new start is exactly what results from truncating, lifting, and inserting pins in $B$ with the new ground blocks. Feed the remaining retained blocks in their old order with every landing shifted up one layer, omitting old ground landings and truncated top blocks. Each original upper material gives at most one new single layer, so the tail saves one pin push with no extra stacks. See [Moving the first pin push without downward shattering earlier](../../proofs/06-forced-words.md#s06-10-h1). Q.E.D.

**Lemma 1.4 (Both swap halves are nonempty on a shortest route starting with pin push).** In four quadrants, if a shortest tail starts with $P$, both true post-cut halves in its last swap are nonempty. Initially at least two ground columns are occupied ($|G(B)|\ge2$).

**Proof.** Let $B=\mathrm{Swap}(Q_0, Q_1)$, with true post-cut halves $Q_0, Q_1$. If only one half $Q$ is nonempty, then $P(B)=P(Q)$. Pin push does not expand occupied columns, and in four quadrants $P(Q)\in\mathcal{K}$ is stable. Prepare $P(Q)$ as that side's input and keep the legal input yielding the empty half for the other side. The final swap's precut preserves crystals in the retained columns and leaves stable $P(Q)$ unchanged. This gives $P(B)$ as a new start and saves the first $P$, contradicting minimality. If both halves were empty the first push would be the identity. Thus $Q_0, Q_1$ are nonempty. Each has a ground cell, and their column sets are disjoint, giving $|G(B)|\ge2$. Q.E.D.

This absorption uses $P$ as the first tail operation. Earlier stacks can create cross-cut bonds that prevent separating the two halves for individual pin pushes.

**Theorem 1.5 (Uniform bound on $L$ events immediately following stacks).** Every four-quadrant target with a legal tail has a shortest route in which the nonempty stack segment immediately before each such $L$ adds at least one new ground column. Hence at most $3$ such $L$ events occur. If a shortest route starts with $P$, one can choose a shortest route still beginning with $P$ and having at most $2$ such $L$ events. Both bounds are independent of $H$.

**Proof.** Among all shortest routes choose one minimizing the inversion count

$$
I = |\{(u, v) \mid u < v,\ \text{step } u \text{ is } S,\ \text{step } v \text{ is } P\}|
$$

Consider any $L$ immediately preceded by a nonempty stack segment $S^m$ ($m\ge1$). If the segment adds no ground occupancy ($G=\varnothing$), Lemma 1.1 rewrites it as $L S^r$ ($r\le m$) and preserves the state afterward. If $r<m$, the route becomes shorter. If $r=m$, the rewrite moves $L$ across $m$ occurrences of $S$ and keeps all other pairwise orders, reducing $I$ by $m$ and contradicting the minimality of $I$. Thus the segment just before each such $L$ adds at least one ground column.

The preceding stack segments are disjoint and $G$ is nondecreasing, so each such $L$ accounts for a different new ground column. A shortest route with a pin push starts its pin subsequence with $D$ by Lemma 1.3, so start $B$ is nonempty, $|G(B)|\ge1$, with at most $3$ columns to add. The statement is vacuous for routes without pins. Restricting the choice of minimum $I$ to shortest routes beginning with $P$ preserves their first $P$ under the rewrite. Lemma 1.4 gives $|G(B)|\ge2$ and leaves at most $2$ columns to add. Q.E.D.

Theorem 1.5 guarantees the existence of a shortest representative in normal form. Any other tied shortest routes need not be normalized, and necessary stacks before a $D$ can still remain.

### 1.4 The Eight-Pin Bound for a Unique Fully Alternating Shortest Word and Its Scope

**Theorem 1.6 (Bound for a unique fully alternating shortest word starting with pin push).** Suppose all shortest routes for a four-quadrant target $T$ have the same operation word

$$
P S^{b_1} P S^{b_2} \cdots P S^{b_{p-1}} P S^{b_p}, \qquad b_1, \dots, b_{p-1} \ge 1,\quad b_p \ge 0
$$

(starting with $P$, with nonempty stacks between adjacent $P$ events and optional stacks at the end). Then

$$
p \le 8.
$$

More precisely, let $e = 4 - |G(B)|$ be the number of empty ground columns at the input of the first $P$. Then $e \le 2$ and $p \le 3e + 2$.

**Proof.** By Lemma 1.3 the first $P$ has type $D$, and Lemma 1.4 gives $e \le 2$. Let $\ell$ count the $L$ events in the route. Since the first pin push has type $D$, every $L$ is immediately preceded by a nonempty inter-pin stack segment. If the segment adds no occupied ground column, Lemma 1.1 gives a route of no greater length with $L$ adjacent to the preceding $P$. A shorter route contradicts minimality, and a tied word containing adjacent $PP$ contradicts uniqueness of the fully alternating word. Thus each segment before $L$ adds a different ground column, giving $\ell \le e$. The $D/L$ sequence contains no three consecutive $D$. Its $p-\ell$ copies of $D$ are separated by $\ell$ copies of $L$ into at most $\ell+1$ runs with at most two $D$ per run. Hence

$$
p - \ell \le 2(\ell + 1) \implies p \le 3\ell + 2 \le 3e + 2 \le 8.
$$

Q.E.D.

Stratifying by the initial number of occupied ground columns gives the tighter bounds below. Each entry is a necessary upper bound; proving a bound tight requires a target at that $e$ whose unique shortest word is fully alternating and attains $p=3e+2$:

| Initially occupied ground columns $|G(B)|$ | Remaining empty columns $e$ | Pin bound for the unique fully alternating shortest word $3e+2$ |
|---:|---:|---:|
| $2$ | $2$ | $8$ |
| $3$ | $1$ | $5$ |
| $4$ | $0$ | $2$ |

**Corollary 1.7 (Exclusion of ninefold alternation).** At four quadrants and any height, no target has $(PS)^9$ as its unique shortest tail operation word. More generally, no word starting with $P$, with at least $9$ occurrences of $P$ and stacks between successive $P$ events, is forced on all shortest routes when starts, upper materials, and height $H$ may be reselected.

If a unique shortest word may begin with a stack prefix before its first $P$, nonemptiness of the start gives only $|G(B)|\ge1$ ($e\le3$), and the same count gives $p\le 3\times 3+2=11$. These exclusions apply only when all shortest routes share that alternating word; a long alternating word may still appear as one of several tied shortest routes alongside a nonalternating route.

The eight-pin bound uses two four-quadrant facts: all intermediate results stay in $\mathcal{K}$, and the $D/L$ sequence excludes $DDD$. Six quadrants ($n=6$) admit legal $DDD$ and arbitrarily long finite $D/L$ clocks. Stacking can also make old lower material fall again, so substituting $n$ into the ground-column count does not extend Theorem 1.6. At greater widths Lemma 1.1 applies under the additional hypothesis that [every stack input and output is stable](../../proofs/06-forced-words.md#s06-11-h18). The known [six-quadrant independent-column clocks](../../proofs/06-forced-words.md#s06-11-h9) can be prepared independently in the two halves and swapped into place with zero tail pins, giving no global lower bound.

## 2. Three-Column Settlement Stability, Cross-Half First-Pin Obstructions, and Global Window Witnesses

### 2.1 Single-Pass Stability in Three Consecutive Columns

From this section onward we allow even widths of six quadrants or more. Write $F$ for one pass of gravity after regrouping by current cell positions.

**Theorem 2.1 (Three-column settlement stability).** Theory I, Theorem 6.6, applied to three consecutive columns gives $F(F(X))=F(X)$ provided truncation preserves retained support. Section 5.3 also uses the three-column roof property. The endpoints still form a line.

**Corollary 2.2 (Stable and idempotent true half-cuts at six quadrants).** At six quadrants ($n=6$) and any height $H\ge2$, every nonempty output $Q$ of a true half-cut $\mathrm{Cut}$ satisfies $F(Q)=Q$. Cutting $Q$ again to retain the same half returns $Q$.

**Proof.** After fusion deletion across the cut, the gravity input occupies only three consecutive columns within $H$ layers, so truncation deletes nothing. Theorem 2.1 makes $Q$ stable. Repeating the cut deletes only empty columns and gravity preserves $Q$. Q.E.D.

Corollary 2.2 permits a pin-free cycle in three columns, so $Q$ need not belong to $\mathcal{K}$. A swap can destabilize two stable halves, and a stable three-column grid still requires a manufacturing certificate.

### 2.2 Cross-Half Obstruction to the First Pin Push and First-Step Exclusion at Six Quadrants

**Theorem 2.3 (Substitution criterion for preparing pin push separately in the two halves).** Let $n\ge4$ be even and let $B = Q_0 \cup Q_1$ be the last swap output, where $Q_0, Q_1$ are true post-cut halves on complementary column sets. For a shape $X$ let $\Gamma(X)$ contain all crystals fused to crystals in layer $H-1$. Let $V(X)$ be the intermediate grid after fusion deletion, truncation, lifting, and ground-pin insertion but before settlement $F$, so $P(X)=F(V(X))$. Suppose both conditions hold:

1. **Identical top-contact fusion deletion in both halves.** $\Gamma(Q_i) = \Gamma(B) \cap Q_i$ ($i=0,1$).
2. **Stable pre-settlement projections.** Let $V_0, V_1$ be the projections of $V(B)$ onto the two halves. Then $F(V_i)=V_i$ ($i=0,1$).

Then one can reselect a legal swap start and replace the first tail pin push $P$ exactly by at most one single-layer stack, with no increase in tail length and the original suffix unchanged.

**Proof.** Condition 1 together with columnwise truncation, lift, and pin insertion gives $V(Q_i)=V_i$. Condition 2 gives $P(Q_i)=V_i$. Prepare each nonempty $Q_i$ and apply one pin push to obtain $V_i$. Since $V_i$ is stable and on the original half, the precut leaves it unchanged. For an empty half use a legal input giving an empty cut. The new swap start is exactly

$$
B' = V_0 \cup V_1 = V(B).
$$

If $B'$ is already stable it equals $P(B)$. Otherwise stack onto $B'$ a pure crystal single layer $S_C$ made by crystallizing an all-pin base layer. It shatters completely and triggers just one $F$, giving

$$
B' \to S_C \to F(B') = P(B),
$$

Thus the first $P$ is replaced by at most one single-layer stack. Q.E.D.

If all shortest routes for a target start with $P$, the first $P$ of each violates at least one condition of Theorem 2.3. Either top-contact fusion deletion crosses a cut line or some $V_i$ is unstable by itself.

**Corollary 2.4 (Six quadrants cannot force a start with $L$).** At six quadrants and any height, if the first post-swap $P$ has type $L$, Theorem 2.3 can replace it by at most one single-layer stack. If the original start $B$ is stable, the first $P$ can be absorbed entirely into preparation, saving a step.

**Proof.** Corollary 2.2 makes the true post-cut halves $Q_0, Q_1$ stable. The top-contact crystal components of $L$ occupy only layer $H-1$, so the whole-shape and separate half pushes delete the same top crystals, satisfying condition 1. Since there is no cross-layer crystal deletion and new ground pins replace original ground support, $V(Q_i)$ stays stable, satisfying condition 2. If $B$ is stable, $V(B)$ is also stable and $S_C$ can be omitted. Q.E.D.

**Corollary 2.5 (Both halves are nonempty for a shortest six-quadrant route starting with a pin push).** At six quadrants, every shortest route starting with $P$ has two nonempty true post-cut halves in its last swap, hence $|G(B)|\ge2$.

**Proof.** If only $Q$ is nonempty, the pre-settlement input of $P(B)=P(Q)$ occupies just three consecutive columns within $H$ layers. Theorem 2.1 makes $P(Q)$ stable. Prepare it and swap it with an empty half to obtain $P(B)$ directly, saving a step. Since [every nonempty true half-shape has a ground cell](../../proofs/01-foundations.md#s01-07-h4), $|G(B)|\ge2$ follows. Q.E.D.

### 2.3 Absorbing Intermediate Sources and Witnessing Global feed windows

**Theorem 2.6 (Intermediate source absorption).** Let $n\ge4$ be even and $H$ the height cap. Suppose $B \to u \to Y \to v \to T$ is a legal route with nonempty $P/S$ prefix $u$. If intermediate $Y$ is itself a legal last swap output, $T$ has a legal tail with word $v$, with prefix $u$ absorbed entirely into preparation. A globally shortest route thus cannot enter the set of legal swap outputs after leaving its start. In particular, if a half-cut direction projects $Y$ to $Y_0, Y_1$ with (1) no fusion component of $Y$ crossing the cut and (2) $F(Y_0)=Y_0$ and $F(Y_1)=Y_1$, then $Y$ is a legal swap output.

**Proof.** Append suffix $v$ to a legal swap manufacturing tree of $Y$, saving $|u|$ tail operations. For sufficiency, make two copies of $Y$ along the original route and feed them into the swapper with the same orientation. Condition 1 preserves crystals on the retained sides. Condition 2 preserves the projections through cut gravity. Their union is $Y_0 \cup Y_1 = Y$. Q.E.D.

**Corollary 2.7 (Necessary cross-half protection of intermediate states).** If the full target globally forces a nonempty tail word, at every noninitial state on every shortest route, at least one sufficient condition of Theorem 2.6 fails for each half-cut direction.

Ordinary cells in a tail come only from the last swap start or a stack. Cells cannot pass each other in a column, so their sources can be traced by their final column order. In a route with $p$ pin pushes, call the stack stage after exactly $j$ pushes and before push $j+1$ **window $j$** ($0\le j\le p$).

**Theorem 2.8 (Global feed-window witness).** For positive integers $a_1,\dots,a_m$ and $b_1,\dots,b_m$, set $p=\sum_{i=1}^m a_i$ and $j_i=\sum_{t=1}^i a_t$. Suppose the full target $T$ satisfies:

1. Every route to $T$ from a legal last swap start has exactly $p$ pin pushes.
2. For each $i\in\{1,\dots,m\}$, a column of $T$ contains $b_i$ ordinary cells that can only be supplied by single-layer stacks in window $j_i$ in every legal route.
3. A legal route uses exactly $p$ pin pushes and $\sum_{i=1}^m b_i$ single-layer stacks.

Then the unique shortest tail word of $T$ is

$$
P^{a_1} S^{b_1} P^{a_2} S^{b_2} \cdots P^{a_m} S^{b_m}
$$

If the word ends with pin pushes, witnesses are needed only for nonempty stack windows.

**Proof.** A single-layer upper material supplies at most one ordinary cell in the specified column, so condition 2 forces at least $b_i$ stacks in window $j_i$. The indices $j_i$ strictly increase and the windows are disjoint, giving total length at least $p + \sum_{i=1}^m b_i$. Condition 3 attains it. Every shortest route therefore uses exactly the quotas in the specified windows with no extra stacks elsewhere. Condition 1 fixes all segment lengths. Q.E.D.

The words “a column” in condition 2 matter: $b_i$ cells in different columns could be supplied in parallel. The witness also has to exclude preplacement, earlier supply, and later supply for every legal swap start. Column $q_0$ of $W_k$ in Theory VI is a global witness. The ordinary cells in the [three-tower, five-step example](../../proofs/07-reductions.md#s07-12) can be prepared beforehand and do not provide one.

## 3. Two Necessary Pin Pushes After an Arbitrarily Long Stack Segment (Family $P S^k P P$)

Fix four quadrants ($n=4$). For $k\ge1$ take shared height $H=k+11$ with layers starting at $0$. Combine the [internal window of $W_k$](../../proofs/06-forced-words.md#s06-08) from Theory VI with two terminal pin pushes to obtain a global family.

### 3.1 An Optional Top Cap Preserves the Internal Window

**Lemma 3.1 (The internal window persists under an optional top cap).** Let manufacturable target $T^+$ agree with $W_k$ cell by cell from layer $0$ through $H-2$. Layer $H-1$ may contain arbitrary legal cells, called an optional top cap. From any legal last swap start, making $T^+$ still takes exactly two pin pushes, with at least $k$ single-layer stacks between them.

**Proof.** The lowest surviving crystal of $q_3$ is still at layer $4$ above two ground pins and $(2, q_3)=N$. The [columnwise pin bound](../../proofs/06-forced-words.md#s06-01-h8) gives $p\le2$. Since $(5, q_0)=N$ lies below surviving crystal $(7, q_0)$, the lower support gaps for the two cut directions stay the same, giving $p\neq0$.

All four-quadrant outputs lie in $\mathcal{K}$. Stacking adds only above column tops and neither deletes old crystals nor inserts cells below old cells. First fix the surviving crystals and material below them. The original cut direction and lower part of auxiliary component $R$ are fixed by the [proof for $W_k$](../../proofs/06-forced-words.md#s06-08-h4). If $p=1$, the only pin push deletes $R$. If $p=2$, the lower $N$ in $q_0$ must land after the second pin push, so $R$ shatters at that push. In both cases the highest source layer of $R$ is $H-p$.

In the original right half, $R$ cannot reach ground along $q_2$ and must transfer to ordinary cells in $q_3$. The lowest upper $N$ in target $q_3$ is still the layer-$H-2$ roof. Even if an old supporting $N$ ultimately reaches top cap $H-1$, the roof and its pin chain must already exist since they cannot be inserted under the old $N$ later. For ground support, $N$ below $H-2-p$ can neither become the roof nor be truncated. Support from above through a pin chain to the surviving crystal pair would leave more than $k+3$ pins. For a pin-containing cycle, the two attachments $N$ are at or below $H-p$ with at least one pin between them, so the lower $N$ is at most $H-p-2$, fixing the roof's source layer. Both forms of support restore the $N_{H-2-p}$ in original $q_3$ and its full chain of $k+3$ pins. Extra top-cap crystals fused to the necessarily deleted $R$ would only invalidate the route.

Once the old roof in $q_3$ is fixed, the roof deadline, gap count, and supply proof of Theory VI, Sections 3.3–3.6, use only cells at or below it. The top cap supplies no blocker under the roof and cannot connect the fully isolated crystal of Section 3.4. Thus both cases of $p=1$ remain impossible. With $p=2$ the first tower to be deleted still occupies layers $7$ through $H-1$ in $q_0$. Its $k$ upper target cells must be supplied after the first push clears the tower and before the second locks the roof. Q.E.D.

### 3.2 Target Family $Z_k$ and the Complete Shortest-Word Theorem

Set $Z_k = P(W_k)$. Since $W_k$ is stable and its top layer is $H-2$, this pin push only lifts it and inserts ground pins. The columns of $Z_k$ are:

| Column | Pins $P$ | Ordinary cells $N$ | Surviving crystals $C$ |
|---|---|---|---|
| $q_0$ | $0$ | $1,\,6,\,7,\,9\dots k+8,\,k+10$ | $8$ |
| $q_1$ | $0\dots2,\,4$ | $3,\,5,\,10\dots k+8,\,k+10$ | None |
| $q_2$ | $0\dots2$ | $3,\,4,\,5$ | None |
| $q_3$ | $0\dots2;\ 7\dots k+9$ | $3,\,k+10$ | $5,\,6$ |

For $k=1$ the interval $10\dots k+8$ is empty and $Z_1 = T_3$. Use the [two halves of $D_k$](../../proofs/06-forced-words.md#s06-08-h1) under shared height $H=k+11$, first applying $P S^k P$ to obtain $W_k$, then $P$ to obtain $Z_k$.

**Theorem 3.2 (Complete shortest word $P S^k P P$).** For each $k\ge1$, every legal tail for $Z_k$ has exactly three pin pushes and at least $k$ single-layer stacks between the first two. The minimum total length is $k+3$ and the unique shortest word is $P S^k P P$.

Allow arbitrary single-layer stacks before, between, and after the pin pushes. The next two parts prove Theorem 3.2.

### 3.3 Three-Pin Upper Bound and Exclusion of One and Two Pins

The lowest surviving crystal in $q_3$ is at layer $5$ and its grounded pin prefix has length $3$, so $p\le\max(3, 5-2)=3$. Cell $(6, q_0)=N$ lies below surviving crystal $(8, q_0)$ and lacks lower support in both cut directions, ruling out $p=0$.

For $p\in\{1,2\}$, write $X$ for the first pin input. The surviving crystals are at $(8-p, q_0)$ and $(5-p, q_3), (6-p, q_3)$, and the fixed $N$ in $q_0$ are at layers $6-p, 7-p$. In the [low-section inversion for $T_3$](../../proofs/06-forced-words.md#s06-04-h2), replace target roof layer $11$ by $R_0 = k+10$ and pin-chain length $4$ by $k+3$. The only possible original cut direction is still $\{q_0,q_1\}/\{q_2,q_3\}$, and the original right-half support path is fixed in the same way:

$$
q_3(X)\colon P_{7-p \dots k+9-p},\ N_{k+10-p}; \qquad R \supseteq \{C_{8-p}, \dots, C_{k+10-p}\}_{q_2},
$$

The three lower $N$ in $q_2$ and the layer of the lower $N$ in $q_3$ also remain fixed.

- **Exclude $p=1$.** In $X$, $(7, q_0)=C$ and the fixed $N$ are at layers $5, 6$. The old roof $(k+9, q_3)=N$ requires the same-layer roof of $q_0, q_1$ to be present in $X$ at layer $k+9$. Below it, at $q_0$ the $k$ upper $N$ occupy $k+1$ slots $8\dots k+8$, leaving exactly one gap. In $q_1$, $R$ contains $C_5, C_6$ and the nongrounded pin must occupy $(7, q_1)$. The lowest upper $N$, denoted $V$, is at layer $8$ or $9$, fixing the unique missing $N$ position in $q_0$. If $V$ is at $8$, $(9, q_0)=N$ is unsupported and unstable. If $V$ is at $9$, the original left-half support crystal $(9, q_0)=C$ is fully isolated and has a lower blocker, so it cannot disappear. Stacks before the pin push also have nowhere to land, a contradiction.
- **Exclude $p=2$.** At the bottom of target $q_0$, $P_0, N_1$ forces $(0, q_0)$ of $X$ to be vacant and the lower $N$ to land after the first pin push. As in the [first release proof for $T_3$](../../proofs/06-forced-words.md#s06-04-h7), the fixed lower skeleton of $q_2, q_3$ places the lower $N$ originally at $(2, q_0)$ on grounded support $(2, q_1)=C$ connected to $R$. Hence $R$ shatters at the first push, leaving no crystals at or above layer $7$ in $q_2$. The second pin input $Y$ already contains the three roof $N$ in $q_0, q_1, q_3$ at layer $H-2$, and $(H-2, q_2)$ is crystal-free. The second pin push has type $L$. Inverting it gives

$$
Y = W_k \cup (\text{optional top cap in layer } H-1)
$$

Yet $Y$ is made from the last swap by only one pin push and stacks, contrary to Lemma 3.1. Thus all legal routes use exactly three pin pushes.

### 3.4 The $k$ Single-Layer Stacks Must Fall Between the First Two Pin Pushes

With $p=3$, the bottom $P_0, N_1$ in target $q_0$ forces the lower $N$ to land just after the second pin push. Its supporting auxiliary component $R$ shatters at that push and has highest source layer $H-2$. The original right half has fixed roof $(k+7, q_3)$ and pin chain $4\dots k+6$, and after the second push $q_2$ has no crystal at layer $6$ or above. Repeating the roof argument for the third push gives type $L$ and shows that the three roof cells of $W_k$ cannot be added after the second push. Its direct output $E$ therefore satisfies

$$
E = W_k \cup (\text{optional top cap in layer } H-1).
$$

Exactly two pin pushes take start $B$ to $E$. Lemma 3.1 forces at least $k$ single-layer stacks between them. With the $k+3$-step construction of Section 3.2, the unique shortest word is $P S^k P P$. This proves Theorem 3.2. Q.E.D.

## 4. Two Necessary Stack Windows with Independent Lengths (Family $P S^a P S^b$)

Fix four quadrants ($n=4$), take integers $a\ge1, b\ge0$, and write $r=a+9$ and $H=r+b+1=a+b+10$ with layer numbering from $0$. Use ordinary cells `Su` and crystals `cr`. Target $V(a,b)$ agrees with $W_a$ from layer $0$ through $r$ and has four $N$ per layer from $r+1$ through $r+b$. When $b=0$, reduce the shared manufacturing height of $W_a$ to its minimum containing height $a+10$.

### 4.1 Target $V(a,b)$, Source, and Exact Route

Source $D(a,b)$ uses $D_a$ from Theory VI, with tower $A$ in $q_0$ extended or truncated to $H-1$ and the top layer of $R$ in $q_2$ set to $H-2$. The halves remain $\{q_0,q_1\}/\{q_2,q_3\}$. The [direct release construction at four quadrants](../../proofs/02-four-quadrants.md#s02-15) gives a certificate under the same cap.

The first $P$ deletes $A$ and lifts $R$ to the top layer. Stack $a$ copies of `SuSu----`, which land at layers $9$ through $r-1$. The second $P$ deletes $R$ to give $W_a$. Stack $b$ copies of `SuSuSuSu` to occupy layers $r+1$ through $r+b$, for $a+b+2$ steps total.

**Theorem 4.1 (Independent length bounds for the two stack windows).** From any legal last swap start, $V(a,b)$ requires exactly two pin pushes, at least $a$ single-layer stacks between them, and at least $b$ after the second. The minimum length is $a+b+2$ and the unique shortest word is $P S^a P S^b$.

### 4.2 Fixed Lower Skeleton at Increased Height and Exclusion of Pin Cycles in Multilayer Top Caps

As for $W_a$, the lowest surviving crystal in $q_3$ gives $p\le2$ and $(5,q_0)=N$ excludes zero pins. Write $B$ for the last swap output and $X$ for the first pin input. New upper ordinary cells of $q_2$ start at layer $r+1\ge11$ and cannot come from lower cells lifted at most twice. The lower skeleton and unique cut direction from Theory VI, Section 3.3, still hold, and the highest source layer of $R$ is $H-p$. The original roof support needs a separate argument for the multilayer top cap.

As $H$ grows with $b$, first exclude auxiliary crystals in original $q_3$ above the surviving pair and at or below $H-p$. If there were one, take the lowest. Invariants $\mathcal{Q}, \mathcal{J}$ require an old $N$ between it and the pair, with source layer $\le H-p-1$. This $N$ survives truncation and becomes an $N$ at layer $r$ or higher in target $q_3$. The $a+3$ nongrounded target pins below it also existed in the source, violating $\mathcal{Q}$ if an auxiliary crystal is above them.

Thus $R$ must span layers along the continuous crystal column in $q_2$ and then obtain original right-half support from a same-layer attachment $N$ in $q_3$. In a pin-containing cycle the two $N$ attachments on $q_3$ have a pin between them. After $p$ pin pushes the lower $N$ stays below the pin, contradicting the order of $a+3$ pins followed by consecutive $N$ above the surviving pair. Hence $R$ must descend along $q_3$ to the surviving pair. Let $t$ be the height of the ordinary attachment in $q_3$ leaving $R$. Between it and the original top of the pair at layer $5-p$ there are $t-(5-p)-1$ consecutive pins. If $t=H-p$, the $N$ is truncated and $H-6=a+b+4 > a+3$ pins survive, a contradiction. This $N$ therefore survives and the number of pins beneath it equals the target count:

$$
t - (5 - p) - 1 = a + 3 \implies t = r - p,
$$

This fixes the lowest old roof $(r-p, q_3)=N$ in the original right half and its complete pin chain.

### 4.3 Two Auxiliary Towers Fix the Internal and Final Windows

After the last pin push, $(r, q_3)=N$ is in place. As in Section 3, the layer-$r$ roof in $q_0, q_1$ can neither be stacked later, since the higher ordinary cap provides no blocker in layer $r-1$, nor fall into place during pin gravity. It was therefore in layer $r-1$ before the last push. The arrangement below it excludes $p=1$, fixes $p=2$, and forces the first input $X$ to contain tower $A$ in $q_0$ at every layer from $7$ to $H-1$, which the first pin push deletes. Thus all $a$ $N$ in $q_0$ at layers $9$ through $r-1$ must be supplied between the two pin pushes, requiring at least $a$ single-layer stacks there.

In $X$, component $R$ deleted by the second push goes from layers $4, 5$ in $q_2$ to top layer $H-2$. Nongrounded pins prohibit crystals above layer $5$ of $q_1$ and above layer $4$ of $q_3$. Layers $5, 6$ of $q_0$ hold surviving crystal and ordinary cells, while layer $7$ and up is tower $A$, deleted by the first push. Fusion with that tower would cause premature deletion. Hence $R$ rises only in column $q_2$ and $X$ must satisfy

$$
q_2(X)\colon C_4, C_5, \dots, C_{H-2} \in R.
$$

Original lower $N_0, N_1, N_2$ in $q_2$ reach at most layer $4$ after two lifts. The only possible preplacement at the tower top, $(H-1, q_2)$, is truncated by the first push. After that push $R$ rises to top layer $H-1$ and prevents any new retained $N$ in $q_2$ during the internal stacks. Thus all $b$ $N$ of target column $q_2$ at layers $r+1$ through $r+b$ must be supplied after the second push, requiring at least $b$ final stacks. The windows are disjoint. With the $a+b+2$-step route of Section 4.1, the unique shortest word is $P S^a P S^b$. This proves Theorem 4.1. Q.E.D.

### 4.4 A Twelve-Layer Example and Rearrangement with a Final Pin Push

When $a=b=1$, $H=12$ and the target short code, formed by joining the two lines, is:

```text
SuP-P-P-:--P-P-P-:--SuSuSu:--P-Su--:--SuSucr:Su----cr:
Su----P-:cr----P-:Su----P-:------P-:SuSu--Su:SuSuSuSu
```

Its unique shortest route is $P \to S \to P \to S$, with successive upper materials `SuSu----` and `SuSuSuSu` and operation word $PSPS$.

For $b\ge1$, appending $P$ to $V(a,b)$ does not yield a second forced internal window. The top of $V(a,b)$ is four $N$, so the final $P$ is $L$, and $W_a$ already occupies all four ground columns. With $U$ the base layer `SuSuSuSu`, the cellwise identity is

$$
P(S_U^b(W_a)) = S_U^{b-1}(P(W_a)),
$$

Thus the target of $P S^a P S_U^b P$ has the strictly shorter route $P S^a P P S_U^{b-1}$.

## 5. A Global Internal Stack Segment at Minimum Containing Height for Six Quadrants (Family $P S^a P$)

Take six quadrants ($n=6$) and integer $a\ge1$. Let $r=a+9$ and $H=r+1=a+10$, with layer numbering starting at $0$, and use $H$ in preparation and the tail. This section establishes the global internal stack bound at minimum containing height $H=a+10$. A greater $H$ would leave more room for temporary support removed by truncation and needs a separate exclusion of sources. We make no assumption that six-quadrant intermediate states belong to $\mathcal{K}$.

### 5.1 Target $M_a$ and Manufacturing Route

The columns of $M_a$ follow. Columns $q_4, q_5$ copy the lower surviving crystal pair and roof without the high pin chain, which occurs only under the roof of $q_3$. When $a=1$, the interval $9\dots a+7$ is empty.

| Column | Pins $P$ | Ordinary cells $N$ | Surviving crystals $C$ |
|---|---|---|---|
| $q_0$ | None | $0,\,5,\,6,\,8\dots a+7,\,r$ | $7$ |
| $q_1$ | $0,\,1,\,3$ | $2,\,4,\,9\dots a+7,\,r$ | None |
| $q_2$ | $0,\,1$ | $2,\,3,\,4$ | None |
| $q_3$ | $0,\,1;\ 6\dots r-1$ | $2,\,r$ | $4,\,5$ |
| $q_4, q_5$ | $0,\,1$ | $2,\,r$ | $4,\,5$ |

The columns of preparation shape $D_a$ are:

| Column | Pins $P$ | Ordinary cells $N$ | Crystals $C$ |
|---|---|---|---|
| $q_0$ | None | $1,\,3,\,4,\,6$ | Retained $5$, auxiliary $A$ at $7\dots H-1$ |
| $q_1$ | $5$ | $0,\,7$ | Auxiliary $R$ at $1\dots4$ |
| $q_2$ | None | $0,\,1,\,2$ | Auxiliary $R$ at $4\dots H-2$ |
| $q_3$ | $4\dots H-4$ | $0,\,H-3$ | Retained $2,\,3$ |
| $q_4, q_5$ | None | $0,\,H-3$ | Retained $2,\,3$ |

Split into halves $\{q_5,q_0,q_1\}/\{q_2,q_3,q_4\}$. Every column satisfies condition $A$. The [recursive external scaffold for three columns](../../proofs/03-general-construction.md#s03-04) makes both halves within cap $H$, with a helper in $q_2$ and peeling order $5\to0\to1$ for the left half, and a helper in $q_5$ and order $2\to3\to4$ for the right. Swap to make $D_a$, then apply $P S^a P$. (1) The first $P$ deletes $A$, lifts $R$ to $H-1$, and puts the old roof at $H-2$. (2) Stack $a$ copies of `SuSu--------`, landing at layers $9\dots H-2$. (3) The second $P$ deletes $R$. The highest new pair of $N$ joins the old roof to complete layer $H-1$, while each other new pair of $N$ falls one layer. The lower portion settles simultaneously to give $M_a$ in $a+2$ steps.

**Theorem 5.1 (Global six-quadrant shortest word $P S^a P$).** At shared height $H=a+10$, manufacturing $M_a$ from any legal last swap start uses exactly two pin pushes with at least $a$ single-layer stacks between them. The minimum total length is $a+2$ and the unique shortest operation word is $P S^a P$.

Lemmas 5.2–5.4 establish the properties below without assuming full-shape stability, then we finish the proof of Theorem 5.1.

### 5.2 Two Local Properties Without Full-Shape Stability

**Lemma 5.2.** By Theory I, Lemma 5.1, an ordinary-only maximal group in a true output occupies one layer and touches the ground or has an immediate external blocker.

**Lemma 5.3 (The lower section is in place before a stack-only suffix).** If actual state $E$ reaches $M_a$ by stacks alone, several cells are already in their target positions in $E$: $N_0, N_5, N_6, C_7$ in $q_0$, $P_0, P_1, N_2, N_3, N_4$ in $q_2$, and $P_0, P_1, N_2, C_4, C_5$ in $q_3, q_4, q_5$.

**Proof.** All surviving crystals are already in $E$ and stay fixed. Any $N$ or additional $C$ in their non-pin group is also fixed in its target position. The $N_5, N_6$ of $q_0$ cannot be inserted later under $C_7$, so they already occupy layers $5, 6$.

First exclude deletable auxiliary crystals in layers $0\dots3$ of $E$. Crystals at $z=0,1$ have permanent ground support. The target $N$ of $q_1, q_2$ are at or above layer $2$. If a crystal in layers $2, 3$ has a gap below, invariant $\mathcal{J}$ requires a lower $N$ that can only be $N_2$, already grounded on two base pins. At $q_3, q_4, q_5$, $C_3$ would fuse to surviving $C_4$, while $C_2$ stands on ground pin $P_1$. In $q_0$ only an isolated spine at layers $2, 3$ can remain. It lacks the three-layer span for a pin-free cycle that stacking can break, and cannot survive unsupported. Thus layers $0\dots3$ contain no deletable auxiliary crystals.

Now consider the $N$ below surviving $C_4$ in $q_3, q_4, q_5$. Two ground pins are in place. If an $N$ were still in layer $3$, its pure $N$ horizontal group could bond neither to the $q_0$ cell in layer $0$ nor to the $q_2$ cell in layer $3$. It would have no surviving material immediately below, contradicting Lemma 5.2. All three lower $N$ are therefore already at layer $2$. The fixed group $G$ containing the crystal pairs of $q_3, q_4, q_5$ and $(5, q_0)=N$ has no external blocker in layer $3$, so it already contains $(4, q_2)=N$ and stands on $(3, q_2)=N$, fixing $N_3, N_2, P_1, P_0$ in $q_2$. Finally, the lowest $N$ of $q_0$ would neither bond to adjacent columns nor have a deletable blocker in layers $1,2,3$. In layer $4$ it would bond to surviving $(4, q_5)=C$. Thus it is already on the ground at $(0, q_0)$. Q.E.D.

### 5.3 Excluding Cut Directions, Fixing the Old Roof, and Append-Only Behavior After the Final Pin Push

The lowest surviving crystal of $q_3$ at layer $4$ and its ground-pin prefix of length $2$ give $p\le2$. If $p=0$, Lemma 5.3 fixes the lower section in the last swap output. Cut directions `012/345`, `123/450`, and `234/501` remove the lower blockers of retained crystal groups in halves `345`, `450`, and `501` respectively. Corollary 2.2 requires true three-column halves to be stable, so $p\neq0$. For $p\in\{1,2\}$, write $B$ for the last swap output, $X$ for the first pin input, and $Y$ for the last pin input.

- **If $p=1$.** In $B$, $(5,q_0)=N, (4,q_0)=N, (6,q_0)=C$ are fixed and the lowest $N$ is at layer $1$ or $2$. Lower auxiliary $C_1, C_2$ in $q_2$ have permanent support and $C_3, C_4$ fuse with retained crystals, so neither is a deletable passage. The layer-$1$ auxiliary crystals required by cut directions `450/123` and `012/345` are sealed above, below, and at both ends, so cannot be removed. Only `501/234` remains. Left-half support requires auxiliary component $R$ to continue through $C_4, C_5$ in $q_1$ to $(6, q_2)=C$ and shatter in the only pin push. This also fixes original $P_0, N_1, N_2, N_3$ in $q_2$ and $(1, q_3)=N$.
- **If $p=2$.** In $B$, $(5,q_0)=C$ and the lowest $N$ at $(1, q_0)$ are fixed, with $(0, q_5)=N$ and vacant $(1, q_5)$. Direction `450/123` cannot support $(1, q_0)$. The others need grounded $(1, q_1)=C$, whose auxiliary component we call $R$. To avoid an early landing and extra ground pin after the first push, $R$ must shatter at the second, with highest source layer $H-2$. It contains $C_1\dots C_4$ in $q_1$ and $C_4, C_5$ in $q_2$. This fixes $N_0, N_1, N_2$ in $q_2$, and $N_0$ and vacant layer $1$ in $q_3, q_4$, ruling out `012/345` and leaving only `501/234`.

The highest source layer of $R$ is $H-p$ in both cases, and it is suspended low in $q_2$ in original half `234`. Invariants $\mathcal{Q}, \mathcal{J}$ and layer counting exclude auxiliary crystals in $q_3$ above the surviving pair through $H-p$. Column $q_4$ has no available cell between the surviving pair and the required roof source layer $h=H-1-p$. Without an $N$ at $(h, q_3)$, $R$ has no external blocker if $p=1$. If $p=2$, the two remaining top layers cannot support $R$ from below, since it reaches only $H-2$. Both contradict stability of original half `234` by Corollary 2.2. Thus the old roof $(h, q_3)=N$ and its $a+3$ consecutive pins must already be in $B$, and $R$ spans continuously in $q_2$ through layer $h$.

**Lemma 5.4 (Only additions after the last pin push).** The final pin output $E$ and all states in a successful stack suffix from it are stable. Every stack in the suffix preserves all old material.

**Proof.** By Lemma 5.3 and the fixed old roof, all variable material above layer $5$ is confined to three consecutive columns $\{q_0, q_1, q_2\}$. The outer $q_4, q_5$ can contain only extra roof leaves in the top layer, contributing no downward support edges. Apply the three-column pin-free-cycle roof geometry of Theorem 2.1 to fixed groups in the last pin push. The fixed roof in the middle column of the outer group blocks new ordinary landings in $\{q_0, q_1, q_2\}$ during the pin push or later stacks. New outer cells occur only in the top layer above all inner groups. Thus no pin-free cycle merges, and $E$ and all later stack outputs are stable with old cells preserved. Q.E.D.

By Lemma 5.4, $E$ is a bottom prefix in each column of $M_a$. The other four roof cells at layer $r$ can neither be stacked later nor fall to top layer $H-1$ in the final push. Thus the roofs at $q_0, q_1, q_3, q_4, q_5$ occupy layer $r-1$ before that push.

### 5.4 Excluding One Pin Push and Fixing the Internal $a$ Single-Layer Stacks

- **Exclude $p=1$.** In $X$ the layer count fixes $(0, q_1)=P, (1, q_1)=N, (2, q_0)=N, (1, q_5)=N$, the nongrounded pin at $(6, q_1)$, and lowest upper $N$, denoted $V$, at layer $7$ or $8$. These give the unique missing $N$ position in $7\dots a+7$ of $q_0$. With $V$ at $7$, $(8, q_0)=N$ violates Lemma 5.2. With $V$ at $8$, the original left-half support crystal $(8, q_0)=C$ is fully isolated and cannot disappear, and preceding stacks have nowhere to land. Hence $p=2$.
- **Fix the internal window ($p=2$).** In second pin input $Y$ the same count excludes $V_7$ and fixes $(8, q_1)=V$. Column $q_0$ has $N_7$, empty layer $8$ with no room for an isolated crystal, and $N_9\dots N_{r-1}$. Inversion places $(7, q_1)=V$ and $(5, q_1)=P$ in first input $X$. In original half `501`, $(7, q_0)=C$, part of the first deleted component $A$, stands on $(6, q_0)=N$ and must support $V$. The nongrounded pin in $q_1$ and lower separator in $q_5$ force $A$ to fill at least layers $7$ through $H-2$ in $q_0$. Consequently the $a$ cells $N$ in $Y$ at $q_0$, layers $9$ to $H-2$, cannot come from $X$ or be added below the old roof after the second push. They must all enter by single-layer stacks between the pushes, requiring at least $a$ stacks. With the $a+2$-step route of Section 5.1, the unique shortest word is $P S^a P$. This proves Theorem 5.1. Q.E.D.

### 5.5 An Eleven-Layer Example and Rearranging Final Additions

For $a=1$, $H=11$ and the short code of target $M_1$ is the following three lines joined together:

```text
SuP-P-P-P-P-:--P-P-P-P-P-:--SuSuSuSuSu:--P-Su------:
--SuSucrcrcr:Su----crcrcr:Su----P-----:cr----P-----:
Su----P-----:------P-----:SuSu--SuSuSu
```

Its shortest route is $P \to S \to P$ with internal single-layer upper material `SuSu--------`. Final additions also admit a rearrangement.

**Corollary 5.5 (Rearranging additions and a lift after $M_a$).** Keep shared cap $H=a+10$. For $b\ge1$ and any $b$ legal single-layer upper materials, every target obtained by $S^b P$ from $M_a$ can be obtained from the same $M_a$ by $P$ followed by at most $b$ single-layer stacks.

**Proof.** Every group of $M_a$ reaches ground ($M_a \in \mathcal{K}$) and all six ground columns are occupied. The highest retained crystal is at layer $7$ and $H\ge11$, so final $P$ has type $L$ without downward shattering. Also $G=\varnothing$, so no additional pin layer is needed. As in Lemma 1.1, perform $P$ first and replay the single-layer upper materials after excluding crystals and overheight blocks, reaching the same output in at most $b$ stacks. Q.E.D.

Thus following the explicit route to $M_a$ with $S^b P$ always has an alternative word of no greater length:

$$
P S^a P P S^c, \qquad 0 \le c \le b,
$$

Hence this does not make $P S^a P S^b P$ the unique shortest word.

## 6. Global Pin-Count Spectrum and Parallel Supply

### 6.1 Fixing the Actual Pin Count and Four Internal Windows

The geometry of the source first determines feasible pin counts. In the [four-record construction](../../proofs/06-forced-words.md#s06-83), the design bound is $r\ge5$, the even width is $n\ge34$, and the shared height satisfies $H\ge r+12$. Both opposite cut lines are fixed together. The tail can use exactly the counts from $1$ to $r$ except for four specified positive integers below $r$. Every other count has a zero-stack source. Three-layer crystal strips block auxiliary crystal paths, and each ground-landing record excludes its corresponding count by counting cells in the absence of an old ground pin.

Set $r=5$, exclude $1,2,3,4$, and add four spaced roofs with deadlines. For positive integers $a_1,\dots,a_4$, even $n\ge90$, and $H\ge\max(17,a_1+10,a_2+8,a_3+6,a_4+4)$, every legal source requires exactly five pin pushes. Between pushes $i$ and $i+1$, one column needs $a_i$ specified new target ordinary cells. All window bounds can be attained together, so the unique shortest word is

$$
P S^{a_1} P S^{a_2} P S^{a_3} P S^{a_4} P.
$$

For positive integer $b$, even $n\ge100$, and $H\ge b+6$, a final release module appends $S^b$ to the shortest word. A new roof or release module wholly inside one half generally changes only supply at a fixed pin count. With fewer actual pin pushes the whole module may be attached starting from a later stable state. Four records can therefore allow both five and six pins. Even with supply required in all five internal windows of a six-pin route, a five-pin route may still be shorter.

### 6.2 Interval Supply: Counting and Attainment

Fix a feasible actual pin count $s$. Let $x_j$ count single-layer stacks after push $j$, with $x_s$ for the final window, $U_h=\sum_{j=1}^h x_j$, and $U_0=0$. Roofs can impose a window opening, a deadline, and a required count of new cells. A release module imposes only an opening, with demand equal to the deficit after maximal preplacement. The count below applies to [spaced constructions with proven independent supply](../../proofs/06-forced-words.md#s06-88). Different modules can share a single-layer upper material, and each module can receive its supplies in order at any times within its window.

Each nonzero demand gives a lower bound $U_h-U_{a-1}\ge b$ over an interval $[a,h]$. Use vertices $0,\dots,s$, zero-weight edges from $i-1$ to $i$, and edges of weight $b$ from $a-1$ to $h$. Longest paths give the pointwise least cumulative counts. Hence the minimum number of stacks $M=d(0,s)$ equals the maximum sum of demands of disjoint windows, where $d(u,v)$ is the longest path length in the original graph. Every feasible allocation of total $M$ is realizable, yielding all shortest words at fixed $s$.

For an upper quota $L$ on interval $[a,h]$, let $u=a-1$ and $v=h$. There is no feasible allocation if $L<d(u,v)$. Otherwise the minimum stack count is

$$
\max\left(M,\ d(0,v)+d(u,s)-L\right).
$$

This is the longest path after adding edge $v\to u$ of weight $-L$. With no positive cycle it need be used at most once. The quota may be zero. To close several intervals, remove the corresponding gaps and renumber, provided each window of positive demand keeps at least one gap. Volume 06, `06-86` through `06-88`, gives exact ranges for counts of shortest words and constructions prescribing any number of tied shortest words or any cost of skipping a window.

The [earlier window families](../../proofs/06-forced-words.md#s06-24) with a fixed swap start use the same count, but their targets can also be made by direct swap from other sources. Scheduling gives a global operation lower bound once the pin-count and window constraints hold for every source.

## References and Proof Volume Index

| Section | Full reference proof |
|---|---|
| 1. Local rewrites across $L$, normal form, and the fully alternating bound | [06-12 Normal form for alternating operations and ground occupancy bound](../../proofs/06-forced-words.md#s06-12) |
| 2. Three-column stability, cross-half obstruction, and window witnesses | [06-13 Three-column settlement stability and cross-half conditions for the first pin push](../../proofs/06-forced-words.md#s06-13), [06-14 Global source constraints and feed windows for arbitrary words](../../proofs/06-forced-words.md#s06-14) |
| 3. Global four-quadrant family $P S^k P P$ | [06-15 Two necessary pin pushes after an arbitrarily long stack segment](../../proofs/06-forced-words.md#s06-15) |
| 4. Four-quadrant two-window family $P S^a P S^b$ | [06-16 Two necessary stack windows with independent lengths](../../proofs/06-forced-words.md#s06-16) |
| 5. Minimum-height six-quadrant family $P S^a P$ | [06-17 Arbitrarily long necessary internal stack segment at six quadrants](../../proofs/06-forced-words.md#s06-17) |
| 6. Five pins, four windows, and general counting | [06-83 Four records](../../proofs/06-forced-words.md#s06-83), [06-84 Variable counts](../../proofs/06-forced-words.md#s06-84), [06-85 Preplacement and release](../../proofs/06-forced-words.md#s06-85), [06-88 Intervals, quotas, and window closure](../../proofs/06-forced-words.md#s06-88) |
