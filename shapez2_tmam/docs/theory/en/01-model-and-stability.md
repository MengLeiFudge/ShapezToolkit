# TMAM Theory I: Game Physics Rules and Solver Foundations

**Abstract.** In building the Shapez 2 universal arbitrary-shape manufacturing machine (TMAM), the first problem is an exact characterization of the target set: under the game's physics rules, which shapes can be manufactured and which can never be manufactured, so that the set covered by the solver misses nothing and adds nothing. Forward enumeration of machine sequences from single-layer supplies explodes combinatorially within a few steps, and a shape absent from the search tree carries no proof of non-manufacturability either. From the decompiled game source (`Game.Content.Features.dll`) this paper advances in strict acyclic dependency order. It first proves that changing input colors and ordinary corner subtypes preserves the output spatial structure (label-erasure homomorphism) and thereby reduces the study, legitimately, to the four-state spatial skeleton. On that skeleton it locates the single common gravity settlement operator $F$ (`ShapeLogic.Collapse`) behind all processing machines, exposes three counterintuitive low-level mechanisms, and, with every machine semantics complete, gives an explicit lifting map, "spatial manufacturing path $\to$ colored manufacturing path". Starting from why even the cell-by-cell grounded `C–P–C` cannot be manufactured, it derives the single-column physical barrier (rule A) and its $\mathcal{O}(H)$ state machine. Finally, it asks whether **pins** can hollow out a suspended pin-free cycle at four quadrants, and proves $\mathcal{R}(4, H) \subseteq \mathcal{K} \cap \mathcal{A}$ exactly at the four-column ring fusion barrier.

**Keywords:** Shapez 2; TMAM; decompiled source; label-erasure homomorphism; single settlement operator $F$; support graph; rule A; $\mathcal{K}$-class closure

## Introduction: Exact Characterization of the Manufacturable Set

### Research Question: From Forward Enumeration to Structural Characterization

A universal arbitrary-shape manufacturing machine (TMAM) covering every manufacturable shape cannot be assembled from a local subset of familiar structures picked up by experience. The boundary has to be fixed at the root: under the constraints of the game's underlying physics engine, which of all legal target shapes belong to the manufacturable set?

### Definition of the Full Theoretical Set $\mathcal{R}(n, H)$ and the Limits of Forward Enumeration

Stating the benchmark problem precisely is easy. Fix an even quadrant count $n \ge 2$ and a height cap $H \ge 2$. Let $\mathcal{B}(n)$ be the set of single-layer crystal-free ordinary shapes collected directly from resource patches, and let the available machine operators $\mathcal{O}$ comprise **Rotate**, **Cut**, **Swap**, **Stack**, **Pin**, **Crystallize**, and **Paint**. All nonempty legal shapes obtainable from $\mathcal{B}(n)$ by any finite number of operations in $\mathcal{O}$ form the **true manufacturable set $\mathcal{R}(n, H)$** (written $\mathcal{R}$ for short).

This generative definition is of little practical use in research:

1. **Forward search has no termination criterion.** Every additional machine step inflates the state count and the processing tree exponentially; worse, when a target has not appeared within the first 10 steps, it is impossible to tell whether step 11 produces it or physics forbids it forever.
2. **Nothing may be missing and nothing spurious.** A solver that misses even one family of marginal legal structures is incomplete, while admitting even a single non-manufacturable shape makes every construction fail. The analysis therefore moves from enumeration over operation histories to necessary and sufficient criteria stated directly on shape structure.

### The Two-Set Squeeze Route ($\mathcal{C} = \mathcal{R}$) and Its Verification Basis

The series therefore follows the **two-set squeeze** research route (proving $\mathcal{C} = \mathcal{R}$):

```flow
caption: Overall research route of TMAM theory: squeezing C = R from construction and invariants, grounded in the decompiled source
start: Benchmark set R(n, H) | All shapes reachable from single-layer supplies by any finite legal machine sequence
down: Forward enumeration cannot prove non-manufacturability, so the game's low-level physics source is dissected directly
branch:
  step: Direction one: constructive set C ⊆ R | Give a legal manufacturing tree for every shape in C, so that nothing spurious enters
  step: Direction two: source invariants R ⊆ C | Derive local and global necessary barriers from the low-level physics, so that nothing is missed
endbranch
down: The squeeze closes both set inclusions
ok: Strict equivalence C = R | A complete foundation that decides membership in linear time and exports manufacturing flows directly
```

Verifying that nothing spurious enters ($\mathcal{C} \subseteq \mathcal{R}$) needs only manufacturing steps that actually run in the game; the hard direction for every researcher is nothing missed ($\mathcal{R} \subseteq \mathcal{C}$). Regularities induced from gameplay experience are easily broken by exotic multi-step couplings, so the only reliable foundation is a direct check of the decompiled source of `Game.Content.Features.dll`, the assembly of game version `1.2.0-rc3` (Steam build `24668948`) (see [Volume 01 source record](../../proofs/01-foundations.md#s01-09-h18)). Every repository source file, line number, and reference-proof link cited in the text and at the end of this paper is preserved in the PDF as a clickable direct link to the GitHub web page.

## Shape Representation and Bonding Rules: Label-Erasure Homomorphism and the Four-State Skeleton

### First Research Question: Do Input Colors and Corner Shapes Change the Output Spatial Structure?

Before any derivation, one basic dimension-reduction question must be settled: can colors (8 of them) and ordinary corner subtypes (circle, square, star, windmill, and so on) change the spatial form produced by a machine operation? Keeping the order of argument straight avoids circular reasoning that would drag in construction steps whose rules are not yet established. Until the constructive power of every machine is analyzed, exactly one question is tested first: **does modifying colors or ordinary subtypes on arbitrary inputs always preserve the purely spatial position structure of every machine output?**

Decompiling the connection and fusion predicates of `ShapeLogic.cs` and the crystallization kernel of `ShapeOperationCrystallize.cs` exposes the low-level criteria directly:

```csharp
// Source: ShapeLogic.cs :: Logic_IsConnected & Logic_IsFused (L61–L93)
// 1. Gravity bonding: same-layer left/right non-pin 'P' neighbors bond;
//    two crystals 'c' bond vertically only within one column
if (a.LayerIndex == b.LayerIndex
    && (FastMath.SafeMod(a.PartIndex + 1, partCount) == b.PartIndex
        || FastMath.SafeMod(a.PartIndex - 1, partCount) == b.PartIndex)
    && a.Part.Shape.Code != 'P' && b.Part.Shape.Code != 'P')
    return true;
if (a.Part.Shape.Code == 'c' && b.Part.Shape.Code == 'c'
    && math.abs(a.LayerIndex - b.LayerIndex) == 1)
    return a.PartIndex == b.PartIndex;

// 2. Crystal fusion (sets the half-cut/top-contact cascade range):
//    holds only between two adjacent crystals 'c'
if (a.Part.Shape.Code != 'c' || b.Part.Shape.Code != 'c') return false;
if (a.LayerIndex == b.LayerIndex)
    return FastMath.SafeMod(a.PartIndex + 1, partCount) == b.PartIndex
        || FastMath.SafeMod(a.PartIndex - 1, partCount) == b.PartIndex;
return a.PartIndex == b.PartIndex
    && math.abs(a.LayerIndex - b.LayerIndex) == 1;
```

```csharp
// Source: ShapeOperationCrystallize.cs :: ExecuteInternal (L34–L47)
for (int i = 0; i < array.Length; i++) {   // current actual layers only
    ShapeLayer shapeLayer = array[i];
    for (int j = 0; j < input.Shape.PartCount; j++) {
        ref ShapePart reference = ref shapeLayer.Parts[j];
        // Rewrite only empty cells and pins P; existing ordinary
        // corners and crystals keep their shape and color
        if (reference.IsEmpty || reference.Shape.Code == PinShapePart.Code) {
            reference.Shape = CrystalShapePart;
            reference.Color = input.Color;
        }
    }
}
```

### Label-Erasure Homomorphism and the Full Four-State Set $\overline{\mathcal{R}}(n, H)$

Introduce the **label-erasure map $\pi$**: for any colored game shape with ordinary subtypes, erase the color and subtype labels cell by cell, keeping only each cell's spatial role in the four-state alphabet `{., N, C, P}` (empty, ordinary corner, crystal, pin). The result is the corresponding **four-state spatial skeleton**. Let the set of all nonempty legal spatial skeletons generated from the erased single-layer crystal-free base skeletons $\pi(\mathcal{B}(n))$ under the machines' spatial transfer operators be the **full spatial manufacturable set $\overline{\mathcal{R}}(n, H)$** (written $\overline{\mathcal{R}}$ for short). From the decompiled source above, the one-way homomorphic projection follows without any complex construction:

**Proposition 2.1 (Label-erasure homomorphism: changing input colors and ordinary subtypes preserves the output spatial structure).** For every machine operator $g \in \mathcal{O}$ in the game and its counterpart operation $\overline{g}$ on four-state spatial skeletons (where painting is equivalent to the identity map under $\pi$), as long as the input cells retain the same four-state spatial roles,

$$\pi(g(X_1, \dots, X_r)) = \overline{g}(\pi(X_1), \dots, \pi(X_r)) .$$

In particular, the spatial skeleton of any colored manufacturable shape is itself manufacturable: $\pi(\mathcal{R}(n, H)) \subseteq \overline{\mathcal{R}}(n, H)$.

**Proof.** Check the `ExecuteInternal` of every operator in `Game.Content.Features.dll` item by item. First, `Logic_IsConnected` and `Logic_IsFused` read only `LayerIndex`, `PartIndex`, and whether `Code` is `'P'` or `'c'`; they never read the `Color` field and never distinguish circle, square, star, windmill, or other ordinary shapes. Second, crystallization writes `'c'` only into empty cells and `'P'` within the current height, attaching the input color, and leaves the positions and codes of existing `'N'` and `'c'` untouched. Finally, the remaining structural machines and gravity settlement depend only on geometric grouping, fusion sets, and `Code`, while painting modifies `Color` alone and leaves every `Shape` and spatial occupancy intact. Every machine operator therefore commutes strictly with the erasure map $\pi$, and induction along an arbitrary finite manufacturing tree gives $\pi(\mathcal{R}(n, H)) \subseteq \overline{\mathcal{R}}(n, H)$. Q.E.D.

Proposition 2.1 makes it **legitimate to set colors and ordinary shapes aside and study all machine physics and spatial manufacturability (the decision of $\overline{\mathcal{R}}(n, H)$) exhaustively**. The opposite direction, strictly lifting an arbitrary pure-skeleton manufacturing path to a colored manufacturing path with any prescribed legal coloring, needs the machine transition semantics analyzed in full in Section 3. Section 3.5 establishes that **path lifting map** explicitly, closing the equivalence loop without circularity (full cross-reference in [Volume 01 color-removal proof](../../proofs/01-foundations.md#s01-09-h4)).

### The Four-State Grid and the Series-Wide Diagram Conventions

By Proposition 2.1 the series analyzes machine semantics and support structure on the **four-state spatial skeleton** from here on. Each shape is a two-dimensional grid with layer heights `z0..z(H-1)` and quadrant columns `q0..q(n-1)` closing into a ring, and every cell takes one of empty (`.`), ordinary corner (`N`), crystal (`C`), and pin (`P`). The following diagram-reading conventions apply to every figure in the series (later figures reuse them without repeating the legend):

- **Clockwise quadrant encoding:** columns are numbered `q0, q1, ..., q(n-1)` clockwise from the 12 o'clock direction at the top; at the standard four quadrants, `q0, q1` form the **right half** and `q2, q3` the **left half**.
- **Provenance tints decoupled from automatic bonding:** a light cell tint expresses provenance only. **Light blue** marks a single input or the left input (the lower input by default for two-input machines), **light orange** the right input (the upper input), and **light green** crystals or pins newly generated at this step. The **dark solid bridges** between cells are computed and drawn by the engine according to `Logic_IsConnected` for each figure separately (including the short `q0 ↔ q(n-1)` closure bridge of the ring).
- **Top-down orthogonal flow:** machine flows always run top to bottom, one row per step, along purely orthogonal connectors (no arrowheads). At every fork the **left branch is drawn as `Cut (left half)` (keeping `q2–q3`) and the right branch as `Cut (right half)` (keeping `q0–q1`)**; figure cards receive a title only when later text must name them or compare their outputs.

The figure below shows the engine's automatic bonding rules as implemented in [physics.py :: Rules.groups](../../../synthesis/physics.py#L78-L103):

```shapegrid
meta: H ≥ 2
caption: The three kinds of nonempty unit and their automatic bridges, as decided by Logic_IsConnected and Logic_IsFused
title: Ordinary corner N: horizontal only, never vertical
cols: q0 q1 q2 q3
z1: . N . .
z0: N N . .
note: z0 bonds horizontally within its layer; the N at z1 does not bond vertically to the cell below
---
title: Crystal C: bonds horizontally and vertically
cols: q0 q1 q2 q3
z1: . C . .
z0: C C . .
note: Bonds horizontally within the layer, and C stacked vertically bond into one chain
---
title: Pin P: absolutely isolated
cols: q0 q1 q2 q3
z1: N P N .
z0: P P P .
note: P forms no bridge with any neighbor above, below, left, or right
```

## The Common Gravity Settlement Operator $F$ and Three Counterintuitive Source Mechanisms

### Source Audit: Which Machines Trigger the Common Gravity Operator $F$

The shortest way into TMAM research is to establish how many separate gravity and shatter rule sets the game writes for its seven tools. Reading the decompiled `ExecuteInternal` of every machine gives an unexpectedly clean answer: **every gravity fall, crystal shatter, and height truncation in the game comes from one common settlement core, `ShapeLogic.Collapse`** (formally the **single physical settlement operator $F$** below).

No processing tool carries a gravity algorithm of its own; each first rewrites cells and then decides whether to hand the grid to $F$:

- **Machines that call $F$:** **Cut** (splits along the midline and calls $F$ on each half separately, passing the pre-cut crystal fusion groups), **Pin** (truncates the top allowed layer, lifts everything by one layer, inserts `P` into the originally occupied `z0` columns, then calls $F$ with the pre-lift fusion groups), **Stack** (moves the upper input entirely outside the height cap, merges, then calls $F$ without fusion groups), and the first half of **Swap** (which internally calls Cut on each of its two inputs).
- **Machines that do not call $F$:** **Rotate**, **Crystallize**, **Paint**, and the second half of **Swap**, the merge step (`MergeHalves`).

| Tool | Decompiled source location and pre-rewrite | Relation to operator $F$ |
|---|---|---|
| **Rotate** | `ShapeOperationRotate`: cyclic shift of column indices | **Does not call $F$.** Output is folded directly. |
| **Crystallize** | `ShapeOperationCrystallize`: fills empty cells and pins with `C` within the current height | **Does not call $F$.** The shape is emitted as is; nothing is deleted and nothing falls. |
| **Swap** | `ShapeOperationSwapHalves`: the first half calls Cut twice, the second half `MergeHalves` | **The first half enters $F$ twice; the merging second half does not call $F$.** |
| **Cut** | `ShapeOperationCut`: extracts the original fusion groups and splits along the midline into two halves | **Both halves enter $F$ separately.** A crystal chain crossing the seam is then destroyed as a whole group. |
| **Pin** | `ShapeOperationPushPin`: removes the top layer, adds one to the remaining layers, inserts `P` where the old bottom was occupied | **Enters $F$ after the pins are inserted.** A crystal chain fused with the top layer is then destroyed as a whole group. |
| **Stack** | `ShapeOperationStack`: applies `LayerIndex += H + 1` to the whole upper input | **Enters $F$ once after merging.** Upper-input crystals are not deleted in advance. |

Rotate, Crystallize, and the ordinary landing behaviour of Stack are already fully settled, so later text lists neither their source nor a basic figure. Flow diagrams throughout the series adopt, on the basis of $F$, two uniform conventions for compactness. The **expanded form** splits a gravity-triggering machine into two independent vertical segments, the pre-rewrite and the "$F$", even when the shape's appearance does not change; steps that do not trigger $F$ show only the operation name. The **compact form** merges "machine rewrite + $F$" into `machine + F` in the longer multi-step construction paths.

### Execution Logic and Column-Top Scan of Operator $F$ (`ShapeLogic.Collapse`)

Since one function ultimately governs every fall and every shatter, understanding the physical boundary of TMAM reduces to one question: **what happens inside $F$ (`ShapeLogic.Collapse`)?** The core code in `ShapeLogic.cs` that drives the per-group blocking test, crystal destruction, and the five-stage pipeline comes first:

```csharp
// Source: ShapeLogic.cs :: SimulateFallDownPhysics & Collapse (L384–L438, L530–L548)
// A. Per-group fall test (ground or a non-vanishing group below)
if (ref2.LayerIndex <= 0) { canFall = false; break; }
if (!Logic_AllowFallDownByOne(ref2, ref3)) { canFall = false; break; }
foreach (ShapePartReference ref4 in group2.References) {
    if (ref4.Part.Shape.DestroyOnFallDown) vanish.Add(ref4);  // shatter on fall
    else keep.Add(ref4);
    ref4.LayerIndex--;
}
groups.Remove(group2);
groups.AddRange(SplitGroupIntoKeepAndVanish(group2, keep, vanish, partCount));

// B. Five-stage flow (BuildGroups runs once; MergeGroups does not
//    recompute new contacts)
var groups = BuildGroups(list, partCount);
if (fuseGroups != null && fuseGroups.Count > 0)
    ComputeFusingResults(
        ref groups, fuseGroups, list, sourceReferences, partCount
    );
SimulateFallDownPhysics(groups, partCount);
RemoveExcessLayers(groups, maxShapeLayers);        // truncate LayerIndex >= H
MergeGroups(groups);
var shape = FoldAndConvert(
    GetAllReferences(groups), partCount, shapeIdManager
);
```

Assembling these fragments gives the complete, exact five-stage flow of the **single physical settlement operator $F$**:

```flow
caption: Five-stage execution flow of the single physical settlement operator F (ShapeLogic.Collapse)
start: Input grid to settle plus the optional pre-recorded fusion set fuseGroups
down: Stage 1: BuildGroups
step: Partition all maximal adhesive groups once, by Logic_IsConnected
down: Stage 2: ComputeFusingResults
step: A pre-recorded crystal fusion group that is no longer complete is marked as vanished as a whole (it blocks nothing and triggers no fall)
down: Stage 3: SimulateFallDownPhysics
step: Groups not blocked directly by the ground or a stationary group fall cell by cell, their crystals are destroyed, and the remaining N/P land as one rigid block
down: Stage 4: RemoveExcessLayers
step: Truncate every surviving cell with layer index >= H
down: Stage 5: MergeGroups and FoldAndConvert
ok: Folded output with the original layer indices | Ordinary corners that newly touch after landing recompute bonds only at the next operation
```

The figure below shows a typical outcome of one settlement $F$: an adhesive group with nothing below starts falling, its `C` shatter on the spot, and the connected `N` in the same group keep their rigid horizontal connection and fall as one body (until one column is blocked first and everything comes to rest):

```shapegrid
width: 245pt
meta: H ≥ 3
caption: Single settlement operator F: crystals inside a movable group shatter, and the remaining N fall together as a rigid horizontal body
cols: q0 q1 q2 q3
z2: . C@1 N@1 N@1
z1: . C@1 .   .
z0: . .   .   N@1
VVV ① Crystal shatter and rigid fall (F)
cols: q0 q1 q2 q3
z2: . . .   .
z1: . . N@1 N@1
z0: . . .   N@1
```

Copying the C# per-layer loops verbatim into a Python solver would be extremely slow. [physics.py :: Rules.collapse](../../../synthesis/physics.py#L133-L154) in the repository exploits the rigidity extracted above for an equivalent simplification: first compute the greatest stationary set `stationary`. The remaining movable cells are necessarily single-layer `N` blocks or single `P` cells (every crystal is long destroyed), so one **single pass of column-top scanning** in increasing source layer suffices:

```python
# File: shapez2_tmam/synthesis/physics.py :: Rules.collapse (L133–L154)
vanished = set().union(*(g for g in fused if not g <= cells.keys()))
live = {pos: cell for pos, cell in cells.items() if pos not in vanished}
fixed = (
    self.stationary(live) if any(c[0] == "c" for c in live.values()) else set()
)
result = {pos: live[pos] for pos in fixed}
moving = {pos: c for pos, c in live.items() if pos not in fixed and c[0] != "c"}
barriers, tops = iter(sorted(fixed)), [-1] * self.quadrants
barrier = next(barriers, None)
for block in self.groups(moving):  # single-layer N/P only
    source = next(iter(block))[0]
    while barrier is not None and barrier[0] < source:
        tops[barrier[1]] = max(tops[barrier[1]], barrier[0])
        barrier = next(barriers, None)
    columns = {q for _, q in block}
    z = 1 + max(tops[q] for q in columns)   # one above the highest top
    for q in columns:
        tops[q], result[z, q] = z, moving[source, q]
return self.fold(result)          # truncate z >= height, then fold
```

This code, compressed to a dozen lines, brings the simulation cost down to linear time and puts one crucial theorem on the table: inside `Collapse`, **every crystal that survives to the end has not fallen a single cell during this settlement** (one fallen cell would have shattered it through `DestroyOnFallDown`).

### Three Counterintuitive Mechanisms Exposed by the Source

Analyzing $F$ and the related machine sources reveals three counterintuitive low-level mechanisms that directly decide the TMAM theoretical boundary.

#### Mechanism One: Fusion Cascades Penetrate, but a Swap Merge Does Not Recompute Gravity

Start with the three code sites that physically tear the original shape apart before feeding it into $F$: `ShapeOperationCut` and `ShapeOperationPushPin` record the original crystal fusion groups into `unfold.FusedReferences` and hand them to `Collapse` before destroying the structure, while `ShapeOperationSwapHalves` first cuts four half shapes with `CutOperation` (each completing its own $F$) and finally, inside `MergeHalves`, merges the two halves and emits them through `FoldAndConvert` **without calling $F$ at all**:

```csharp
// Source: ShapeOperationCut.cs (L37–L43) and ShapeOperationPushPin.cs (L34–L46)
// 1. Cut: split into q >= cutAt (left half), q < cutAt (right
//    half); pass the original fusion groups into F
var left = unfold.References.Where(r => r.PartIndex >= cutAt).ToList();
var right = unfold.References.Where(r => r.PartIndex < cutAt).ToList();
var leftRes = ShapeLogic.Collapse(
    left, shape.PartCount, MaxShapeLayers,
    ShapeIdManager, unfold.FusedReferences
);

// 2. Pin: strip z = H - 1, shift the rest up by 1, insert P
//    where the old bottom was occupied; fusion groups into F
var keep = unfold.References
    .Where(r => r.LayerIndex < MaxShapeLayers - 1).ToList();
foreach (ShapePartReference item in keep) item.LayerIndex++;
foreach (var r in keep.Where(r => r.LayerIndex == 1))
    buf.Add(new ShapePartReference(
        0, r.PartIndex, new ShapePart(PinShapePart, null)
    ));
var res = ShapeLogic.Collapse(
    buf, input.PartCount, MaxShapeLayers,
    ShapeIdManager, unfold.FusedReferences
);
```

```csharp
// Source: ShapeOperationSwapHalves.cs :: MergeHalves (L62–L65)
ShapeLogic.UnfoldResult unfoldA = ShapeLogic.Unfold(a.Layers);
ShapeLogic.UnfoldResult unfoldB = ShapeLogic.Unfold(b.Layers);
unfoldA.References.AddRange(unfoldB.References);
return ShapeLogic.FoldAndConvert(
    unfoldA.References, a.PartCount, ShapeIdManager
);
```

Both halves merged by `MergeHalves` have already been settled by $F$ and hold no suspended unsupported component, so merging them directly can neither create an unstable shape nor trigger a second fall across the seam (when the result enters a machine next time, cells that became adjacent across the seam do bond into one group in `BuildGroups`). This is why the full Cut, Pin, and Swap paths are drawn separately: every cross-column and cross-layer barrier in Chapters 4 and 5 operates on these three expanded figures (the corresponding Python models are [`Rules.cut`](../../../synthesis/physics.py#L163-L169), [`Rules.pin`](../../../synthesis/physics.py#L177-L185), and [`Rules.swap`](../../../synthesis/physics.py#L194-L204)):

```shapegrid
meta: H ≥ 2
caption: Cut (1 in, 2 out, expanded form; crystals fused across the seam are destroyed as a whole chain in F, and the suspended N then land separately)
cols: q0 q1 q2 q3
z1: N@1 C@1 C@1 N@1
z0: .   N@1 N@1 .
SPLIT Cut (left half) | Cut (right half)
cols: q0 q1 q2 q3
z1: .   .   C@1 N@1
z0: .   .   N@1 .
---
cols: q0 q1 q2 q3
z1: N@1 C@1 .   .
z0: .   N@1 .   .
VVV F | F
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: .   .   N@1 N@1
---
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: N@1 N@1 .   .
```

```shapegrid
width: 245pt
meta: H = 3
caption: Pin (1 in, 1 out, expanded form; the whole C chain fused with the truncated top layer is destroyed in the following F)
cols: q0 q1 q2 q3
z2: C@1 N@1 .   .
z1: C@1 .   .   .
z0: N@1 N@1 .   .
VVV Pin
cols: q0 q1 q2 q3
z2: C@1   .     . .
z1: N@1   N@1   . .
z0: P@new P@new . .
VVV F
cols: q0 q1 q2 q3
z2: .     .     . .
z1: N@1   N@1   . .
z0: P@new P@new . .
```

```shapegrid
meta: H ≥ 2
caption: Full swap path (2 in, 2 out, expanded form; once each half has been cut and has landed, the merge no longer calls F)
cols: q0 q1 q2 q3
z1: N@1 N@1 N@1 N@1
z0: N@1 .   .   .
---
cols: q0 q1 q2 q3
z1: .   .   C@2 .
z0: P@2 .   C@2 .
SPLIT Cut (left half) | Cut (right half) | Cut (left half) | Cut (right half)
cols: q0 q1 q2 q3
z1: .   .   N@1 N@1
z0: .   .   .   .
---
cols: q0 q1 q2 q3
z1: N@1 N@1 .   .
z0: N@1 .   .   .
---
cols: q0 q1 q2 q3
z1: .   .   C@2 .
z0: .   .   C@2 .
---
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: P@2 .   .   .
VVV F | F | F | F
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: .   .   N@1 N@1
---
cols: q0 q1 q2 q3
z1: N@1 N@1 .   .
z0: N@1 .   .   .
---
cols: q0 q1 q2 q3
z1: .   .   C@2 .
z0: .   .   C@2 .
---
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: P@2 .   .   .
XMERGE Merge | Merge
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: P@2 .   N@1 N@1
---
cols: q0 q1 q2 q3
z1: N@1 N@1 C@2 .
z0: N@1 .   C@2 .
```

#### Mechanism Two: Local Blocking Needs No Ground Contact: Support Graph and Three Stability Classes

Return to the two test lines in `SimulateFallDownPhysics` above: `ref2.LayerIndex <= 0` or `!Logic_AllowFallDownByOne(ref2, ref3)`. **The source checks only whether the cell directly below is the ground or another non-vanishing group; whether that blocking chain eventually reaches the ground is not examined at all!**

In other words, as soon as two (or more) adhesive groups press on each other in mid-air, each blocked directly below in at least one column by the other, the engine marks them all `canFall = false`, so they and every group resting on them stay **suspended and motionless** ([Volume 01 Section 6.3 correction record](../../proofs/01-foundations.md#s01-09-h16)).

To characterize this precisely, define the **support graph** of a shape: its vertices are all maximal adhesive groups, a directed edge $u \to v$ is drawn when some cell $(z, q)$ of group $u$ has the cell $(z - 1, q)$ immediately below it in another group $v \neq u$, and a group containing a ground-layer `z0` cell is a grounded endpoint. A shape is motionless under $F$ ($F(X) = X$) exactly when, from every adhesive group, support edges lead either to a grounded group or to some directed support cycle. According to whether such a cycle pivot can do without the ground or a pin `P`, stable shapes fall strictly into three mutually exclusive camps:

1. **Fully grounded class $\mathcal{G}$:** every adhesive group reaches the ground `z0` along downward support edges (a ground-only seed set already covers every cell).
2. **Stable pin-bearing cycle class $\mathcal{K} \setminus \mathcal{G}$:** some adhesive group cannot reach the ground (it hangs on an interlocking support cycle), yet every adhesive group reaches the ground or at least one isolated pin `P` along support edges (that is, every terminal cycle with no outlet contains the ground or a pin; $\mathcal{G}$ together with $\mathcal{K} \setminus \mathcal{G}$ is written as the **stabilizable class $\mathcal{K}$**).
3. **Suspended pin-free cycle class (non-$\mathcal{K}$):** at least one terminal support cycle is entirely suspended, presses only `N` and `C` against each other, and connects neither to the ground nor through any `P` (some groups reach neither the ground nor a pin).

```shapegrid
caption: The three stable classes split by support-graph structure (the series first meets a manufacturable example of the third, suspended pin-free cycle class at six quadrants and five layers)
title: 1. Fully grounded G
meta: H ≥ 3
cols: q0 q1 q2 q3
z2: N N . .
z1: N . . .
z0: N . . .
note: No cycle; layer by layer upward straight to the ground z0
---
title: 2. Stable pin-bearing cycle K \ G
meta: H = 5
cols: q0 q1 q2 q3
z4: C N . .
z3: C P . .
z2: C N . .
z1: . . . .
z0: N . . .
note: C-shaped frame interlocked with the isolated P at z3-q1 (manufacturable at 4q5l)
---
title: 3. Suspended pin-free cycle, non-K
meta: n ≥ 6, H = 5
wrap: off
cols: q0 q1 q2
z4: C N N
z3: C . N
z2: C N N
z1: . . .
z0: N . .
note: Empty columns omitted; the suspended C-shaped frame jams against the isolated N at z3-q2 (first manufacturable at 6q5l)
```

In the solver code, deciding whether a shape belongs to $\mathcal{G}$ or $\mathcal{K}$ needs no explicit group graph: one linear breadth-first flood from the ground `z0` (together with all `P` for the $\mathcal{K}$ test) suffices (see [`support.py :: in_support_class`](../../../synthesis/support.py#L8-L30)). This immediately yields a basic stability theorem and a foundational proposition that pins down where the TMAM difficulty sits:

**Theorem 3.1 (One settlement stabilizes when there is no pin-free cycle).** If the shape entering $F$ contains no suspended pin-free directed cycle formed of pure `N`/`C`, then one settlement $F(X)$ lies in $\mathcal{K}$ (in $\mathcal{G}$ when there is no cycle at all) and satisfies $F(F(X)) = F(X)$.

**Proof.** The stationary adhesive groups contain no pin-free cycle, so every stationary cell reaches `z0` or a `P` along downward support edges. Every crystal in a moving group is already destroyed, and the remaining single-layer ordinary blocks and single pins fall rigidly and come to rest on the ground or on those stationary obstacles. When groups are rebuilt at the next round, same-layer non-pin contacts only enlarge non-pin groups: they swallow no isolated `P` and conjure no interlocking cycle out of nothing. The result is therefore stable in $\mathcal{K}$ (in $\mathcal{G}$ when no cycle exists) and unchanged by a second settlement. Q.E.D.

**Proposition 3.2 (Necessary and sufficient condition for crystal-free shapes).** A legal crystal-free shape belongs to $\mathcal{R}(n, H)$ exactly when it is stable (equivalently, when it lies in $\mathcal{G}$).

**Proof.** With no crystals, every adhesive group lies within one horizontal layer and support edges point strictly downward without a cycle, so stability coincides with membership in $\mathcal{G}$. No crystal ever appears, so every output settles in $\mathcal{G}$. Conversely, for any crystal-free shape $X \in \mathcal{G}$, stack its same-layer connected ordinary blocks and single pins one block at a time from `z0` upward (a single pin is first supplied with the required `P` at the bottom layer and then moved to its layer height). Because the support below is in place in advance and the column sets of blocks within one layer are disjoint, each block stops exactly at its target height (see [Volume 01 Section 3](../../proofs/01-foundations.md#s01-09-h7)). Q.E.D.

Proposition 3.2 makes it clear: **manufacturability of crystal-free shapes is fully equivalent to grounded stability, and every deep topological difficulty of TMAM comes from the participation of crystals. One core question follows: since the engine physics lets the third class above, a suspended pin-free cycle (non-$\mathcal{K}$), rest in place, can machine operations manufacture it?**

#### Mechanism Three: Stacking Lifts the Upper Input Outside the Cap and Deletes No Crystal in Advance: A Cyclic Upper Input Is Cut Away Wholesale

Having established that an interlocking support cycle stays put under $F$, one look at the decompiled `ShapeOperationStack` makes the third common-sense-defying loophole jump out:

```csharp
// Source: ShapeOperationStack.cs :: ExecuteInternal (L36–L45)
var list = ShapeLogic.Unfold(input.LowerShape.Layers).References.ToList();
list.AddRange(
    ShapeLogic.Unfold(input.UpperShape.Layers).References.Select(r => {
        var moved = new ShapePartReference(r);
        moved.LayerIndex += MaxShapeLayers + 1;  // lift past H + 1
        return moved;
    })
);
// No upper crystal is deleted first and no fuseGroups is passed;
// the merged list goes straight into Collapse
return new ShapeStackResult(
    ShapeLogic.Collapse(
        list, input.LowerShape.PartCount, MaxShapeLayers, ShapeIdManager
    )
);
```

It is easy to assume that stacking first deletes the upper crystals and then lets the remaining parts fall; the source writes no such pre-deletion step at all (the corresponding Python model is [`Rules.stack`](../../../synthesis/physics.py#L171-L175)). Upper crystals disappear in ordinary cases only because, having lost support at $z = H + 1$, they incidentally fall one cell inside $F$ and shatter. Take an in-game manufacturable three-layer **pin-bearing interlocking cycle** (with `z0..z2` forming a `C`-shaped frame interlocked with the isolated `P` at `z1-q1`) as the upper right input (at $H = 5$ it is lifted wholly to `z6..z8` and no longer touches the ground), and the true and false paths part company on the spot (see [Volume 01 Section 6.2](../../proofs/01-foundations.md#s01-09-h15)):

```shapegrid
width: 330pt
meta: H = 5
caption: Source comparison for a cyclic upper input under stacking: the right input's internal cycle interlocks at z6..z8 without moving and is cut away wholesale by height truncation
cols: q0 q1 q2 q3
z2: . . .   .
z1: . . .   .
z0: . . N@1 .
---
cols: q0 q1 q2 q3
z2: C@2 N@2 . .
z1: C@2 P@2 . .
z0: C@2 N@2 . .
MERGE Stack
cols: q0 q1 q2 q3
z8: C@2 N@2 .   .
z7: C@2 P@2 .   .
z6: C@2 N@2 .   .
z1: .   .   .   .
z0: .   .   N@1 .
SPLIT True source F (interlock truncated) | Misreading: upper crystals deleted first, then a fall
title: True game output
cols: q0 q1 q2 q3
z2: . . .   .
z1: . . .   .
z0: . . N@1 .
---
title: Pseudo-output contradicting the source
cols: q0 q1 q2 q3
z2: . N@2 .   .
z1: . P@2 .   .
z0: . N@2 N@1 .
```

**In-game verification note:** entering the lower input `----Cu--` and the upper input `crCu----:crP-----:crCu----` in the game leaves `----Cu--` as the only true output.

The same example also closes the route of preserving upper crystals through stacking: **whatever the upper input, with or without an interlocking cycle, no crystal in it can ever survive into a stacking output.** If its group moves, it shatters directly through `DestroyOnFallDown`; if it is held motionless by an interlocking internal cycle, it stays beyond `z >= H + 1` and is cut away wholesale by `RemoveExcessLayers`.

### Six Axiom-Level Tool Properties Extracted from the Source

All decompilation results above compress into six invariants usable directly in later proofs (see [Volume 01 Section 1](../../proofs/01-foundations.md#s01-01-h1)):

1. **Column independence and whole-column permutation:** rotation only shifts whole columns cyclically; cut and swap delete or select whole columns per half and never mix the same column of two inputs layer by layer.
2. **Order-preserving vertical fall:** gravity moves only vertically within the original column; any two ultimately surviving cells of one column neither change column nor exchange their vertical order.
3. **Non-crystal cells are never destroyed passively:** ordinary corners `N` and pins `P` never vanish through falling or crystal shattering; as long as some crystal higher in the same column remains inside the cap, a lower `N`/`P` cannot be removed by pin truncation either.
4. **Non-decreasing layer of retained crystals:** every crystal that survives into the finished shape has never fallen a single cell inside $F$ since its creation; apart from the whole shape being lifted one layer by a pin, no operation changes its layer height.
5. **Crystallization leaves neither empty cell nor pin:** crystallization rewrites every empty cell and pin within the current height into a crystal, so its output contains neither inside.
6. **No upper crystal survives stacking, and none passes through a retained lower crystal:** the upper input of a stack falls from outside the cap and no crystal of its own ever survives; if a crystal in some column of the lower input survives this stacking, no upper cell can pass through it and land below.

### Lifting Map from Spatial Paths to Colored Paths

By Section 3.4 the exact rules of every processing machine and of $F$ on the four-state spatial skeleton are completely established. The reverse step left open in Chapter 2 can now be completed with no prerequisite and no circularity: lifting constructive power on spatial skeletons back, strictly, to the game's full set with colors and ordinary subtypes $\mathcal{R}(n, H)$.

**Theorem 3.3 (Path lifting from a spatial manufacturing tree to a colored manufacturing tree).** For any even quadrant count $n \ge 2$ and height cap $H \ge 2$, given any manufacturable spatial skeleton $\overline{X} \in \overline{\mathcal{R}}(n, H)$ together with one of its spatial manufacturing trees $\mathcal{T}$, and any labeled target $X$ with $\pi(X) = \overline{X}$ that assigns a legal base ordinary shape and a legal color to each ordinary `N` cell and a legal crystal color to each crystal `C` cell, one can explicitly construct a map lifting $\mathcal{T}$ to a colored manufacturing tree $\hat{\mathcal{T}}$ whose output is exactly $X$ ([Volume 01 color-removal proof](../../proofs/01-foundations.md#s01-09-h4)).

**Proof.** Construct the lifting map $\mathcal{T} \mapsto \hat{\mathcal{T}}$ in two steps:

1. **Explicit acyclic construction of any tight shape with a legal coloring.** Call a labeled shape **tight** when all $n$ columns within height $h \le H$ are completely filled by ordinary corners or crystals (no empty cell and no pin). Start with a single column. Fix any target column, place it at `q0`, and keep the other $n - 1$ columns completely filled with base ordinary corners at the current layer. Build upward from `z0` to `z(h-1)`. When the target cell is an ordinary corner of prescribed shape and color, stack that single layer of base ordinary material directly (the other columns are filled with ordinary corners and land in one step). When the target cell is a crystal of prescribed legal color, first prepare the bottom layer, or the currently full structure, together with a **pin** at that cell (introducing `P` at the target position in combination with the bottom base material while keeping the other $n-1$ columns full-height ordinary pillars; since every layer is full up to here, all cells are void-free and grounded layer by layer), then **crystallize** with the target color. By the source of `ShapeOperationCrystallize.ExecuteInternal`, this crystallization turns only the just-inserted `P` into the target crystal color and alters the coloring of no existing ordinary corner and no existing crystal. Once $h$ layers are complete, both sides of the target column's cut seam are entirely ordinary corners and no crystal is fused across the seam. Hence, by the **Rotate**, **Cut**, and **Swap** semantics established in Chapter 3, column indices are merged incrementally: align the already merged $k$ consecutive columns with column $k + 1$, cut out by the single-column construction, at the seam on the pure-ordinary side, and combine them by **Swap** (or by cutting and joining) into a full-height tight column segment. When $k$ reaches $n/2$, cross-merge the two full-height halves, all of whose columns are nonempty, through `MergeHalves` of **Swap** (no second gravity settlement, and every column is already at full height), which yields a tight shape with any legal coloring.
2. **Reverse labeling along the spatial manufacturing tree and subtree replacement.** Take the root of the given spatial manufacturing tree $\mathcal{T}$, assign the target labels of the finished shape to its cells, and work backwards from outputs to inputs:
   - For a **Rotate**, **Cut**, **Swap**, **Stack**, **Pin**, or **Paint** node, every cell retained into the output comes uniquely from some input cell (properties 1–4 and 6), so assign the target label of that cell directly to the corresponding input cell. Auxiliary cells that shatter inside $F$ or are cut away along the way may take any legal label, which removes the need for a dedicated **Paint** stage at the end entirely. If one intermediate output feeds several branches that require different colorings, copy that branch and label each copy separately.
   - Whenever the reverse pass meets a **Crystallize** node, property 5 makes its output a tight shape within the current height (no empty cell and no pin inside). Invoke the tight-shape manufacturing tree produced in step 1 with exactly the coloring required by that branch, and replace the crystallization node together with its former prerequisite subtree wholesale; the remaining upstream branches continue to be reverse-labeled recursively down to the base ordinary resource shapes $\mathcal{B}(n)$.

The nodes substituted in step 1 and the base supplies of step 2 both use genuinely executable labeled operations, and every downstream node of the tree keeps exactly the same spatial skeleton input from the bottom up. By the homomorphism of Proposition 2.1, all later gravity falls, fusion destructions, height truncations, and cut results in the tree are cell-by-cell isomorphic to those of the original spatial manufacturing tree $\mathcal{T}$, so the output is exactly the labeled target $X$. Q.E.D.

Combining Proposition 2.1 with Theorem 3.3 closes the bridge between the spatial research model and the game's true solution space:

**Corollary 3.4 (Necessary and sufficient equivalence of spatial and colored manufacturability).** For any game shape $X$ with colors and ordinary shape labels,

$$X \in \mathcal{R}(n, H) \iff \pi(X) \in \overline{\mathcal{R}}(n, H) .$$

Consequently, once any later paper proves $\overline{\mathcal{C}}(n, H) = \overline{\mathcal{R}}(n, H)$ for the spatial set generated by some algorithm on the four-state skeleton (nothing missing, nothing spurious), composing that with the path lifting map of Theorem 3.3 automatically guarantees completeness of the solver over the whole colored, multi-shape solution space $\mathcal{R}(n, H)$.

## Starting from the Unmanufacturable C–P–C: Single-Column Physical Barrier (Rule A)

### The Minimal Counterexample: A Steadily Grounded but Unmanufacturable C–P–C

Proposition 3.2 just confirmed that without crystals, standing steadily ($\mathcal{G}$) is enough to be manufacturable. With crystals in play, the first natural probe is: **does solid grounding everywhere, with a structure that looks completely clear, guarantee manufacturability?**

Try the simplest three-layer single-column shape `C–P–C` (bottom `z0` is `C`, middle `z1` is `P`, top `z2` is `C`) and the attempt hits a wall at once:

```shapegrid
width: 245pt
meta: any n (single column), H ≥ 3
caption: The minimal stable but unmanufacturable counterexample: the single-column C–P–C sits on the ground cell by cell (∈ G ⊆ K) yet cannot be manufactured at any height or quadrant count
title: Single-column C–P–C counterexample
wrap: off
cols: q0
z2: C
z1: P
z0: C
note: Grounded cell by cell (∈ G), yet it cannot avoid the conflict between crystallization rewriting P and pins replenishing only the bottom
```

Reverse-engineer its last manufacturing steps and every route is blocked at once:

1. The top `z2` crystal cannot arrive through stacking (upper crystals always shatter or are truncated); it can only come from one **Crystallize** in the same column.
2. But one **Crystallize** on a column that already contains the lower `C` (or even an existing `P`) rewrites every `P` within the current height into `C` in place (property 5). The middle `P` can therefore never exist before the upper `C`.
3. Can the two `C` be created first and this `P` be inserted between them afterwards? Still no: the only machine in the whole game that creates a new `P` is **Pin**, and pin always inserts new `P` at the bottom layer `z0` while lifting the existing structure as a whole, so it can never reach the gap between two existing crystals.

This `C–P–C` deadlock is no isolated case. A thorough inventory of a single column around "where a `P` can come from and what may sit with a gap below a `C`" leads directly to four necessary conditions, each declaring a shape unmanufacturable **from one isolated column alone**, collectively **rule A** (the set of shapes whose every column is legal and whose bottom layer `z0` is nonempty is written $\mathcal{A}$):

1. **Rule A1 (a high pin has support below):** for any `P` at `z > 0`, the cell `(z - 1, q)` directly below it must be nonempty.
2. **Rule A2 (invariant $Q$: grounded pin prefix):** an "outer pin", one that appears only after a non-pin cell and does not belong to the pin prefix running continuously upward from `z0`, can never have a crystal `C` above it (otherwise `C–P–C` reappears, or a `C` grows above a `P` held by non-crystal cells).
3. **Rule A3 (invariant $J$: the blocker below a crystal across a gap must be `N`):** for any crystal `C` at `z > 0` whose cell `(z - 1, q)` directly below is empty, the first nonempty cell met downward along that column must be an ordinary corner `N` (when the crystal falls or is held across the gap, a `P` as blocker collides with A2, and a `C` would mean a connected crystal was once cut away in the middle, whereas vertically connected crystals form one fusion group and cutting one destroys the other).
4. **Rule A4 (bridging constraint for two crystals across a gap):** if one column holds two successive crystals with at least one empty cell between them, then at least two ordinary corners `N` must lie between them, and the cell directly above the lower crystal must be nonempty (at the crystallization that finally creates the upper crystal, the space between the two is completely full; to open a gap in the middle afterwards without shattering the upper or the lower crystal, one non-destroyable `N` must be glued directly above and one directly below to separate the destroyable crystals in between).

```shapegrid
meta: single-column local conditions (any n)
caption: The four single-column death forms excluded by rule A (any column hitting one of them is ∉ R)
title: A1. High pin over empty space
meta: H ≥ 3
z2: N
z1: P
z0: .
note: The P at z>0 has an empty cell directly below
---
title: A2. Crystal growing above an outer pin
meta: H ≥ 4
z3: C
z2: P
z1: N
z0: N
note: The P has left the grounded pin prefix, so no C may appear above it
---
title: A3. Crystal across a gap resting on P/C
meta: H ≥ 4
z3: C
z2: .
z1: C
z0: N
note: With a gap below the crystal, the first nonempty cell must be N
---
title: A4. Two crystals missing a bridge
meta: H ≥ 4
z3: C
z2: .
z1: N
z0: C
note: Two crystals across a gap need >=2 N between them and a nonempty cell above the lower crystal
```

### Induction over the Manufacturing Tree and a Single-Pass State Machine

Each intuitive "wall" argument above becomes a watertight structural induction using the six axiom-level properties extracted from the source in Section 3.4 (full details in [Volume 01 Section 1](../../proofs/01-foundations.md#s01-01) and [Volume 09 source compilation](../../proofs/09-sources.md#s09-02-h1)):

**Theorem 4.1 (General single-column necessary condition $\mathcal{R}(n, H) \subseteq \mathcal{A}$).** For every even quadrant count $n \ge 2$ and height cap $H \ge 2$, every nonempty manufacturable shape in $\mathcal{R}(n, H)$ satisfies rules A1–A4 in each of its columns.

**Proof.** Induct structurally over the manufacturing tree from the bottom up. Base single-layer ordinary resource shapes satisfy the rules trivially; a crystallization output has no empty cell and no pin (property 5), so A1–A4 hold trivially; rotation and the swap merge only permute or extract whole columns (property 1) and leave the single-column rules unchanged. It remains to check the retained columns after Cut, Stack, and Pin one by one:

- **A1 (high pin support):** a new `P` is born at the bottom layer only through pin, at positions where the original `z0` was nonempty; an existing high `P` that loses its blocking below while settling falls until it rests on the ground or on a nonempty cell (properties 2 and 3).
- **A2 (invariant $Q$):** cut creates no `P`, and an existing `P` cannot fall through a retained crystal (properties 2 and 4); crystals retained in a stacking output come only from the lower input (property 6), which keeps the lower input's grounded pin prefix and lets no upper `P` pass through a retained crystal; pin lifts everything by one layer and inserts a continuous pin position from the new `z0`, so the grounded pin prefix stays or grows by one and no crystal ever appears above an outer pin.
- **A3 (invariant $J$):** consider a crystal $c$ retained after settlement. If `C` sits immediately below it before the operation, the two belong to one fusion group and deleting either deletes both, so the survival of $c$ leaves the lower crystal pressed directly against it. If `P` sits immediately below, $Q$ makes it the end of the grounded pin prefix, and neither the pin's simultaneous lift-and-insert nor cut opens a gap between them. If a gap already lies below, the induction hypothesis makes the first nonempty cell below an `N`; because `N` is never destroyed and keeps its order with $c$ without passing through it (properties 2, 3, and 6), that `N` remains the nearest nonempty cell. If `N` sat immediately below originally, it can at most be separated by falling into a vacancy below, and the nearest nonempty cell below is still that `N`.
- **A4 (bridging two crystals across a gap):** let one column hold two successive retained crystals $c_1$ (lower) and $c_2$ (upper) with an empty cell between them. By properties 4 and 6, tracking $c_2$ backwards along the manufacturing tree leads to the crystallization node $op$ that created it, at $op$, where $c_1$ was already below it or created in the same batch. At the moment $op$ emits, property 5 makes the space between $c_1$ and $c_2$ completely filled with `N` and `C`, with no empty cell and no pin. From then until the finished shape, no crystal that will later be deleted may be placed directly above $c_1$, and none may be placed directly below $c_2$: such crystals would fuse vertically with $c_1$ or $c_2$ and destroy the retained crystal when they vanish. The cell directly above $c_1$ at $op$ is therefore a permanently indestructible ordinary corner $N_1$ (property 3), and no machine can lift $N_1$ away from its position directly above $c_1$, so the cell above $c_1$ is nonempty in the finished shape. If at $op$ the single $N_1$ alone separated the two crystals, their layer difference is exactly 2 and $N_1$ jams them apart, so no gap can ever open. Opening an empty cell in the middle without harming either retained crystal requires a second ordinary corner $N_2$ directly below $c_2$ at $op$ as well, so at least the two `N` cells $N_1, N_2$ remain between the two crystals in the finished shape. Q.E.D.

In the repository, [corners.py :: CornerBuilder.admissible](../../../synthesis/corners.py#L25-L57) compresses all four seemingly intricate history-tracing rules into one bottom-to-top $\mathcal{O}(H)$ single-pass state-machine sweep (further precompiled into constant bit tables for $H \le 5$):

```python
# File: shapez2_tmam/synthesis/corners.py :: CornerBuilder.admissible (L25–L57)
for z, cell in enumerate(cells):
    if cell == PIN:
        if z and cells[z - 1] == EMPTY:   # A1: high pin over empty
            return False
        outside_pin |= not prefix         # outer pin off the prefix
    else:
        prefix = False                    # a non-P ends the prefix
    if cell[0] == "c":
        if outside_pin:                   # A2 (Q): crystal over pin
            return False
        if z and cells[z - 1] == EMPTY and (
            below in (EMPTY, PIN) or below[0] == "c"
        ):                                # A3 (J): first cell below N
            return False
        if lower >= 0 and gap and (
            ordinary < 2 or cells[lower + 1] == EMPTY
        ):                                # A4: too few bridging N
            return False
        lower, ordinary, gap = z, 0, False
    elif cell == EMPTY: gap = True
    elif cell != PIN: ordinary += 1
    if cell != EMPTY: below = cell
return True
```

A single column failing this state machine is therefore declared unmanufacturable in $\mathcal{O}(H)$ time at four, six, eight, or any even quadrant count and any height cap ($\mathcal{R}(n, H) \subseteq \mathcal{A}$).

## Can Four Quadrants Hollow Out a Suspended Pin-Free Cycle? The Fusion Barrier and $\mathcal{K}$-Class Closure

### Checking the Tools One by One: Only Pin Hollowing Remains as a Perilous Route

The core question left open in Section 3.3 is now answerable: **since the game source lets a "suspended pin-free cycle (non-$\mathcal{K}$)" rest motionless, can a shape outside $\mathcal{K}$ actually be manufactured at standard four quadrants ($n = 4$, any height cap $H \ge 2$)?** Checking every processing tool in turn shows quickly that almost every channel is impassable from the start:

1. **Rotate, Crystallize, and Stack:** rotation leaves the support-graph topology unchanged; a crystallization output has no empty cell and connects straight to the ground; stacking merely superimposes a lower input already in $\mathcal{K}$ with a landed upper input that likewise comes from $\mathcal{K}$ (mechanism three showed that an upper input, cycle or not, is cut away entirely outside the cap and can never drop into `z < H` to become an effective new cycle). The result amounts to hanging strictly downward acyclic branches on top of the lower input's support graph and necessarily stays in $\mathcal{K}$.
2. **Cut and Swap:** a half shape at standard four quadrants has only **2 columns** (`q2–q3` or `q0–q1`). Within a span just 2 columns wide, one layer holds at most 2 adjacent cells, and two non-adhesive non-pin groups can never appear on the same layer together (they would bond horizontally into one group at once). The height intervals occupied by the groups are therefore disjoint, support edges point strictly from higher to lower layers, and no cycle can form at all. As for cut and swap: by Theorem 3.1, each 2-column half entering $F$ carries no pin-free cycle, so every half settles in $\mathcal{K}$; merging two halves from $\mathcal{K}$ through `MergeHalves` keeps their existing ground or pin support intact and likewise creates no pin-free cycle across the halves.

After this sweep, **pin** is the only machine that can still cause trouble. The sole hypothetical route runs like this: manufacture a four-quadrant shape that still rests honestly on the ground (or on `P` support) but hides two or three interlocking mid-air groups, held up from beneath by one or two crystal-bearing pillars; then feed **pin** into it repeatedly, hoping that the shatter cascade triggered by top contact will burn through a hidden passage, hollow out the crystal pillars below, keep the interlocking groups above from falling apart, and end with exactly one **suspended pin-free cycle (non-$\mathcal{K}$)**!

### A Topological Iron Wall: The Four-Column Ring Fusion Barrier Lemma

Attempting to build a four-quadrant example along this pin-hollowing route runs into a topological iron wall in the ring geometry: for several non-adhesive groups on the four-column ring to press on each other in mid-air, they must offset themselves within each layer without bonding together, which forces them to seal all 4 quadrants densely on some middle layer and completely block the fusion cascade from penetrating downward (full proof in [Volume 01 four-column ring fusion barrier](../../proofs/01-foundations.md#s01-05-h3)):

**Lemma 5.1 (Four-column ring fusion barrier lemma).** On a 4-column ring, if several non-adhesive non-pin groups form a directed support cycle, then some group $G$ among them forms a **fusion barrier** at some layer $\ell$: $G$ occupies at least 3 cells on layer $\ell$ (or 2 crystals in opposite columns), includes at least one retained crystal, and every vacancy on that layer not occupied by $G$ is horizontally adjacent to some retained crystal of $G$ on layer $\ell$.

**Proof.** Take the non-pin group $G$ of the strongly connected component of this support cycle whose lowest layer is minimal, and choose a support edge from $G$ to another group $J$ of the component, with $G$ on $(z, q)$ and $J$ on $(z - 1, q)$. Since the lowest layer of $G$ is no higher than that of $J$, $G$ must extend down to layer $z - 1$ as well (or lower). On a ring of only 4 columns, two non-adhesive non-pin groups coexisting on layer $z - 1$ without being adjacent admit exactly one arrangement: one cell each, in opposite columns. So $G$ occupies the opposite column $q + 2$ on layer $z - 1$. Moreover $J$ cannot reach up to layer $z$ (otherwise both single-column groups would be jammed into opposite columns on layers $z - 1$ and $z$ at once and could not leave the column $q$ of layer $z$ to $G$). To climb from column $q + 2$ on layer $z - 1$ to layer $z$ and connect to $(z, q)$, group $G$ therefore holds two vertically connected crystals `C` in column $q + 2$ between layers $z - 1$ and $z$. Now examine layer $z$: $G$ already occupies at least $q$ and $q + 2$. If $G$ occupies a third cell on this layer, at most one vacancy remains, and on the 4-column ring that vacancy is flanked on both sides by $G$ (necessarily adjacent to the crystal at $(z, q + 2)$), so the fusion barrier holds immediately. If $G$ still occupies only the two opposite cells $q$ and $q + 2$ on layer $z$, then by the same argument the cell $(z, q)$ of layer $z$ is also a crystal `C` with no downward connection to another group, and both columns can only keep growing crystals vertically upward until they first occupy at least 3 cells on some layer $\ell$ and the two crystal branches meet. That layer $\ell$ inherits the opposite crystals carried up by both branches at once, at most one vacancy remains, and it necessarily touches a retained crystal, so the fusion barrier exists in that case as well. Q.E.D.

The two four-column barrier cross-sections below settle the argument: whether the case falls under barrier 1 or barrier 2, if the future suspended cycle's group $G$ is to survive intact, **no vacancy on layer `z2` left unoccupied by $G$ can ever hide a doomed crystal that a later top contact would shatter**: placing a doomed `C` in such a cell would fuse it with a retained `C` of $G$ through ring adjacency, and the destruction would blow $G$ apart with it. However the fusion cascade from top contact tries to slip through, it is welded shut the moment it meets layer $\ell$ and can never penetrate downward to destroy the support below:

```shapegrid
meta: H ≥ 3
caption: The two fusion barriers on the four-column ring: every vacancy on layer z2 is adjacent to a retained crystal C, so top-contact fusion can never penetrate downward
title: Barrier 1: two retained crystals in opposite columns of one layer
cols: q0 q1 q2 q3
z2: C . C .
z1: N N N N
z0: N . . .
note: A doomed C placed at q1/q3 would destroy the retained C at q0/q2 as well
---
title: Barrier 2: one retained crystal joined to an ordinary horizontal strip
cols: q0 q1 q2 q3
z2: C N N .
z1: N N . .
z0: N . . .
note: The only vacancy q3 is ring-adjacent to the C at q0, so fusion cannot penetrate
```

### Main Theorem and Link to Paper II

Lemma 5.1 seals the last pin-hollowing route, and the impossibility of a suspended pin-free cycle at four quadrants of any height closes at once (full tail-end induction in [Volume 01 s01-06](../../proofs/01-foundations.md#s01-06)):

**Theorem 5.1 (Four-quadrant support closure at arbitrary height $\mathcal{R}(4, H) \subseteq \mathcal{K}$).** For any height cap $H \ge 2$, no four-quadrant manufacturable shape ever contains a suspended pin-free cycle, hence $\mathcal{R}(4, H) \subseteq \mathcal{K}$.

**Proof.** Induct structurally over the operation nodes of a manufacturing tree. A single-layer ordinary supply and a crystallization output clearly lie in $\mathcal{K}$; rotation preserves the support graph up to isomorphism; stacking, since the upper input either carries no cycle or has its interlocking cycle truncated, amounts to hanging strictly downward acyclic branches on the $\mathcal{K}$ support graph of the lower input and preserves $\mathcal{K}$; cut and swap, as described in Section 5.1, first press each 2-column half back to acyclicity and then land and merge, again strictly preserving $\mathcal{K}$.

Suppose for contradiction that the manufacturing tree first produces, through **pin**, an output that crosses from $\mathcal{K}$ into non-$\mathcal{K}$, so that some suspended pin-free cycle $L$ lies inside it. By Lemma 5.1 the non-pin groups involved in $L$ contain a fusion barrier formed by a group $G$ at some layer $\ell$ (in the original coordinates before the pin operation, hence $\ell \le H - 2$, since the original top layer `H - 1` is stripped in the first step of pin). Every column of layer $\ell$ not occupied by $G$ is adjacent to a retained crystal of $G$ on that layer, so the fusion destruction chain detonated downward from the original top layer can never pass through layer $\ell$ (doing so would also destroy $G$'s own retained crystal, contradicting the survival of $G$). Trace further the ground or `P` support chain on which the half shape carrying $G$ (or its low branch in the same column) relied in the input before the pin operation: because the fusion chain cannot pass below layer $\ell$, the grounded branch or low `P` pivot that held this whole barrier steady in the $\mathcal{K}$ input, along with the bottom-layer `P` that may have been newly inserted at the bottom, remain intact under this pin operation. This contradicts the cycle $L$ in the output having neither the ground nor a pin as its pivot. Q.E.D.

With nothing but the decompiled source and the two layers of topological insight, and no brute-force search, the outer shell of the true manufacturable set is now locked down at four quadrants of any height:

$$\mathcal{R}(4, H) \subseteq \mathcal{K} \cap \mathcal{A} \quad (\forall H \ge 2)$$

This is still only the outer boundary (cross-half conflicts and the tail pin budget are not yet counted). The next paper turns to the constructive set $\mathcal{C}(4, H)$: starting from the `4q4l` and the rare `4q5l` catalog cases, it eventually establishes `Solver4` for arbitrary height and the equivalence theorem $\mathcal{C}(4, H) = \mathcal{R}(4, H)$.

## References and Proof Volume Index

| Module and symbol | Corresponding content in this paper | GitHub source location |
|---|---|---|
| `Rules.groups` | Non-pin horizontal bonding and vertical crystal fusion logic | [`physics.py` L78–L103](../../../synthesis/physics.py#L78-L103) |
| `Rules.stationary` | Reverse-queue method for stationary groups of the support graph | [`physics.py` L105–L131](../../../synthesis/physics.py#L105-L131) |
| `Rules.collapse` | Single settlement operator $F$ and the column-top scan | [`physics.py` L133–L154](../../../synthesis/physics.py#L133-L154) |
| `Rules.cut/stack/pin/swap` | Mirror implementation of the processing machines' physical semantics | [`physics.py` L163–L204](../../../synthesis/physics.py#L163-L204) |
| `in_support_class` | Linear BFS for the three stability classes ($\mathcal{G}$ and $\mathcal{K}$) | [`support.py` L8–L30](../../../synthesis/support.py#L8-L30) |
| `CornerBuilder.admissible` | The $\mathcal{O}(H)$ state machine for rules A1–A4 | [`corners.py` L25–L57](../../../synthesis/corners.py#L25-L57) |

| Scope of this paper | Topic | Full reference proof volume location |
|---|---|---|
| Chapter 1 | The manufacturable set, the squeeze route, and the source version | [Volume 01 `s01-09-h18`](../../proofs/01-foundations.md#s01-09-h18) |
| Chapter 2 | Bonding and crystallization source, and the label-erasure homomorphism | [Volume 01 `s01-09-h4`](../../proofs/01-foundations.md#s01-09-h4), [Volume 01 `s01-09`](../../proofs/01-foundations.md#s01-09) |
| Chapter 3 | Operator $F$, the three mechanisms, the axioms, and path lifting | [Volume 01 `s01-01-h1`](../../proofs/01-foundations.md#s01-01-h1), [`s01-09-h4`](../../proofs/01-foundations.md#s01-09-h4), [`s01-09-h15`](../../proofs/01-foundations.md#s01-09-h15), [`s01-20`](../../proofs/01-foundations.md#s01-20) |
| Chapter 4 | `C–P–C`, rules A1–A4, and the state machine | [Volume 01 `s01-01`](../../proofs/01-foundations.md#s01-01), [Volume 09 `s09-02-h1`](../../proofs/09-sources.md#s09-02-h1) |
| Chapter 5 | The fusion barrier lemma and the proof of $\mathcal{R}(4, H) \subseteq \mathcal{K}$ | [Volume 01 `s01-05-h3`](../../proofs/01-foundations.md#s01-05-h3), [`s01-06`](../../proofs/01-foundations.md#s01-06), [`s01-12`](../../proofs/01-foundations.md#s01-12) |
