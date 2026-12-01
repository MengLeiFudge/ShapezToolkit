import TMAM.FourClosure

namespace TMAM

/-- Every retained column is an exact prefix, including all target crystals. -/
def ColumnPrefix (D T : Skeleton c) : Prop :=
  ∀ q : Fin c.n, ∃ cut ≤ c.H,
    (∀ z : Fin c.H, D z q = if z.val < cut then T z q else .empty) ∧
    (∀ z : Fin c.H, T z q = .C → z.val < cut)

def deltaRaw (D T : Skeleton c) : Raw c.n Role := fun p =>
  if Grid.raw .empty D p = .empty then Grid.raw .empty T p else .empty

def AppendableDelta (D T : Skeleton c) : Prop :=
  ColumnPrefix D T ∧ (∀ p, deltaRaw D T p ≠ .C) ∧
    ∀ g ∈ adhesionGroups (deltaRaw D T) c.H,
      ∃ p ∈ g, p.z = 0 ∨ Grid.raw .empty T {p with z := p.z - 1} ≠ .empty

def SingleLayerFeed (layer : Skeleton c) : Prop :=
  SpatialMake layer ∧ ∃ z : Fin c.H,
    (∀ t q, layer t q ≠ .C) ∧ (∀ t q, layer t q ≠ .empty → t = z)

/-- A chain of legal stacks using manufacturable crystal-free single-layer feeds. -/
inductive StackAppend : Skeleton c → Skeleton c → Prop where
  | refl : StackAppend x x
  | step : StackAppend x y → SingleLayerFeed layer → NonemptyGrid spatial (stack spatial y layer) →
      StackAppend x (stack spatial y layer)

theorem stackAppend_preserves_spatialMake (made : SpatialMake D) (chain : StackAppend D T) : SpatialMake T := by
  induction chain with
  | refl => exact made
  | step _ feed nonempty previous => exact .binary .stack previous feed.1 nonempty

theorem stackAppend_preserves_K (controls : K D) (chain : StackAppend D T) : K T := by
  induction chain with
  | refl => exact controls
  | step _ _ _ previous => exact stack_preserves_K _ _ previous

theorem columnPrefix_refl (x : Skeleton c) : ColumnPrefix x x := by
  intro q
  exact ⟨c.H, Nat.le_refl _, fun z => by simp [z.isLt], fun z _ => z.isLt⟩

theorem columnPrefix_trans (dm : ColumnPrefix D M) (mt : ColumnPrefix M T) : ColumnPrefix D T := by
  intro q
  obtain ⟨a, aBound, lower, crysA⟩ := dm q
  obtain ⟨b, bBound, middle, crysB⟩ := mt q
  refine ⟨min a b, Nat.le_trans (Nat.min_le_left _ _) aBound, ?_, ?_⟩
  · intro z
    rw [lower, middle]
    by_cases za : z.val < a <;> by_cases zb : z.val < b <;> simp [za, zb, Nat.lt_min]
  · intro z crystal
    have belowB := crysB z crystal
    have belowA := crysA z (by simpa [middle, belowB] using crystal)
    exact Nat.lt_min.mpr ⟨belowA, belowB⟩

theorem columnPrefix_keeps {D T : Skeleton c} (pref : ColumnPrefix D T) (p : Site c.n)
    (live : Grid.raw .empty D p ≠ .empty) : Grid.raw .empty T p = Grid.raw .empty D p := by
  by_cases bound : p.z < c.H
  · obtain ⟨cut, _, equal, _⟩ := pref p.q
    have retains : p.z < cut := by
      by_cases lower : p.z < cut
      · exact lower
      · exact False.elim (live (by simp [Grid.raw, bound, equal, lower]))
    simp [Grid.raw, bound, equal, retains]
  · exact False.elim (live (by simp [Grid.raw, bound]))

theorem columnPrefix_delta_crystal_free {D T : Skeleton c} (pref : ColumnPrefix D T) (p : Site c.n) : deltaRaw D T p ≠ .C := by
  intro crystal
  by_cases bound : p.z < c.H
  · obtain ⟨cut, _, equal, keeps⟩ := pref p.q
    unfold deltaRaw at crystal
    split at crystal
    · rename_i empty
      have role : T ⟨p.z, bound⟩ p.q = .C := by simpa [Grid.raw, bound] using crystal
      have under := keeps ⟨p.z, bound⟩ role
      simp [Grid.raw, bound, equal, under, role] at empty
    · contradiction
  · simp [deltaRaw, Grid.raw, bound] at crystal

private theorem lift_group_support (raw out : Raw n Role) (H : Nat)
    (embeds : ∀ p ∈ occupied raw H, p ∈ occupied out H ∧ out p = raw p)
    {p : Site n} {g h : Group n} (inG : g ∈ adhesionGroups raw H)
    (inH : h ∈ adhesionGroups out H) (pg : p ∈ g) (ph : p ∈ h) : ∀ u ∈ g, u ∈ h := by
  intro u hu
  have path := adhesionGroups_connectedIn raw H inG hu pg
  have moved : ConnectedIn (occupied out H) (connected out) u p := by
    apply reaches_map (occupied raw H) (occupied out H) (connected raw) (connected out) _ _ id
      (fun q hq => (embeds q hq).1) _ _ path
    · intro a ha b hb edge
      simpa only [id_eq, connected, (embeds a ha).2, (embeds b hb).2] using edge
    · exact fun a ha seed => .seed (embeds a ha).1 seed
  exact adhesionGroups_closed out H inH ph moved

theorem appendableDelta_trans {D M T : Skeleton c} (dm : AppendableDelta D M) (mt : AppendableDelta M T) : AppendableDelta D T := by
  have pref := columnPrefix_trans dm.1 mt.1
  refine ⟨pref, columnPrefix_delta_crystal_free pref, ?_⟩
  intro g hg
  obtain ⟨p, hp⟩ := adhesionGroup_has_site _ _ hg
  obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
  have dEmpty : Grid.raw .empty D p = .empty := by
    by_cases empty : Grid.raw .empty D p = .empty
    · exact empty
    · exact False.elim (live (by simp [deltaRaw, empty]))
  have carry (Q : Raw c.n Role) (qs : ∀ q ∈ occupied Q c.H, q ∈ occupied (deltaRaw D T) c.H ∧ deltaRaw D T q = Q q)
      (source : p ∈ occupied Q c.H) (grounded : ∀ h ∈ adhesionGroups Q c.H,
        ∃ q ∈ h, q.z = 0 ∨ Grid.raw .empty T {q with z := q.z - 1} ≠ .empty) :
      ∃ q ∈ g, q.z = 0 ∨ Grid.raw .empty T {q with z := q.z - 1} ≠ .empty := by
    obtain ⟨h, hh, ph⟩ := adhesionGroups_cover _ _ source
    obtain ⟨q, hq, supported⟩ := grounded h hh
    exact ⟨q, lift_group_support Q (deltaRaw D T) c.H qs hh hg ph hp q hq, supported⟩
  by_cases mEmpty : Grid.raw .empty M p = .empty
  · apply carry (deltaRaw M T)
    · intro q hq
      have ⟨height, role⟩ := (occupied_iff _ _ _).mp hq
      have mEmpty : Grid.raw .empty M q = .empty := by
        by_cases m : Grid.raw .empty M q = .empty
        · exact m
        · exact False.elim (role (by simp [deltaRaw, m]))
      have dEmpty : Grid.raw .empty D q = .empty := by
        by_cases d : Grid.raw .empty D q = .empty
        · exact d
        · exact False.elim (d ((columnPrefix_keeps dm.1 q d).symm.trans mEmpty))
      have same : deltaRaw D T q = deltaRaw M T q := by simp [deltaRaw, dEmpty, mEmpty]
      exact ⟨(occupied_iff _ _ _).mpr ⟨height, fun empty => role (same.symm.trans empty)⟩, same⟩
    · exact (occupied_iff _ _ _).mpr ⟨bound, by simpa [deltaRaw, dEmpty, mEmpty] using live⟩
    · exact mt.2.2
  · apply carry (deltaRaw D M)
    · intro q hq
      have ⟨height, role⟩ := (occupied_iff _ _ _).mp hq
      have empty : Grid.raw .empty D q = .empty := by
        by_cases d : Grid.raw .empty D q = .empty
        · exact d
        · exact False.elim (role (by simp [deltaRaw, d]))
      have material : Grid.raw .empty M q ≠ .empty := by simpa [deltaRaw, empty] using role
      have same : deltaRaw D T q = deltaRaw D M q := by simp [deltaRaw, empty, columnPrefix_keeps mt.1 q material]
      exact ⟨(occupied_iff _ _ _).mpr ⟨height, fun gone => role (same.symm.trans gone)⟩, same⟩
    · exact (occupied_iff _ _ _).mpr ⟨bound, by simpa [deltaRaw, dEmpty] using mEmpty⟩
    · intro h hh
      obtain ⟨q, hq, ground | support⟩ := dm.2.2 h hh
      · exact ⟨q, hq, Or.inl ground⟩
      · refine ⟨q, hq, Or.inr ?_⟩
        rw [columnPrefix_keeps mt.1 _ support]
        exact support

private theorem stack_lower_stationary (D U : Skeleton c) (controls : K D) {p : Site c.n}
    (live : p ∈ occupied (Grid.raw .empty D) c.H) :
    p ∈ (stationaryGroups (adhesionGroups (stackInput spatial D U) (2 * c.H + 1))).flatten := by
  let raw := Grid.raw Role.empty D
  let input := stackInput spatial D U
  let cells := (occupied raw c.H).filter fun p => p.z ≤ c.H
  have allLower : SupportClosed raw c.H cells := support_subset_below_cap D controls c.H (by
    intro q impossible; simp [Grid.raw] at impossible)
  have enlarged : SupportClosed input (2 * c.H + 1) cells := by
    apply support_subset_relabel _ _ _ _ allLower
    intro q hq
    obtain ⟨bound, material⟩ := (occupied_iff _ _ _).mp (allLower.occupied q hq)
    have low : q.z < c.H + 1 := by omega
    have agrees : input q = raw q := by simp [input, raw, stackInput, spatial, low]
    exact ⟨(occupied_iff _ _ _).mpr ⟨by omega, fun h => material (agrees.symm.trans h)⟩, agrees⟩
  have cell : p ∈ cells := List.mem_filter.mpr ⟨live, by simpa using Nat.le_of_lt ((occupied_iff _ _ _).mp live).1⟩
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover _ _ (enlarged.occupied p cell)
  have route := support_subset_stationary_reaches input (2 * c.H + 1) cells enlarged g hg ⟨p, cell, hp⟩
  exact List.mem_flatten.mpr ⟨g, reaches_domain route, hp⟩

theorem stack_lower_fixed (D U : Skeleton c) (controls : K D) {p : Site c.n}
    (live : p ∈ occupied (Grid.raw .empty D) c.H) :
    (p, p) ∈ settlement (stackInput spatial D U) (2 * c.H + 1) [] := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp (stack_lower_stationary D U controls live)
  exact settlement_keeps_fixed _ _ [] hg hp

private theorem stack_adds_above_lower (D U : Skeleton c) (controls : K D) (p q : Site c.n)
    (present : p ∈ occupied (Grid.raw .empty (stack spatial D U)) c.H)
    (fresh : Grid.raw .empty D p = .empty) (lower : q ∈ occupied (Grid.raw .empty D) c.H) (col : q.q = p.q) :
    q.z < p.z := by
  let raw := Grid.raw Role.empty D
  let input := stackInput spatial D U
  obtain ⟨s, origin⟩ := collapse_has_origin c input (2 * c.H + 1) present
  have source := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)
  have fixedQ := stack_lower_fixed D U controls lower
  have upper : c.H ≤ s.z := by
    apply Classical.byContradiction
    intro notHigh
    have bound : s.z < c.H := by omega
    have low : s.z < c.H + 1 := by omega
    have value : input s = raw s := by simp [input, raw, stackInput, spatial, low]
    have old : s ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨bound, fun empty => source.2 (value.trans empty)⟩
    have same := settlement_unique_destination _ _ _ origin (stack_lower_fixed D U controls old)
    exact ((occupied_iff _ _ _).mp old).2 (same ▸ fresh)
  have levels := ((occupied_iff _ _ _).mp lower).1
  have qCol : q.q = s.q := col.trans (settlement_column _ _ _ origin)
  exact settlement_ordered _ _ _ (q, q) fixedQ (p, s) origin qCol (by change q.z < s.z; omega)

theorem columnPrefix_stack (D U : Skeleton c) (controls : K D) : ColumnPrefix D (stack spatial D U) := by
  let T := stack spatial D U
  let raw := Grid.raw Role.empty D
  let after := Grid.raw Role.empty T
  intro q
  let levels := (List.finRange c.H).filter fun z => D z q != .empty
  have keeps (z : Fin c.H) (nonempty : D z q ≠ .empty) : T z q = D z q := by
    let p : Site c.n := ⟨z.val, q⟩
    have old : p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr
      ⟨z.isLt, by simpa [p, raw, Grid.raw, z.isLt] using nonempty⟩
    have same := (collapse_read_origin c _ (2 * c.H + 1) (stack_lower_fixed D U controls old) z.isLt).2
    have low : z.val < c.H + 1 := by have := z.isLt; omega
    simpa [T, stack, p, Grid.raw, z.isLt, stackInput, spatial, low] using same
  cases highest : (levels.map Fin.val).max? with
  | none =>
    have empty (z : Fin c.H) : D z q = .empty := by
      apply Classical.byContradiction
      intro nonempty
      have slot : z ∈ levels := List.mem_filter.mpr ⟨by simp, by simpa using nonempty⟩
      have member : z.val ∈ levels.map Fin.val := List.mem_map.mpr ⟨z, slot, rfl⟩
      rw [List.max?_eq_none_iff.mp highest] at member
      simp at member
    refine ⟨0, Nat.zero_le _, fun z => by simp [empty z], ?_⟩
    intro z crystal
    have role := stack_crystal_from_lower spatial (by decide) D U z q crystal
    change T z q = D z q at role
    change T z q = .C at crystal
    rw [crystal, empty z] at role
    contradiction
  | some highestZ =>
    obtain ⟨top, member, atTop⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp highest).1
    subst highestZ
    have topLive : D top q ≠ .empty := by simpa using (List.mem_filter.mp member).2
    have lowerBound (z : Fin c.H) (material : D z q ≠ .empty) : z.val ≤ top.val := by
      have inLevels : z ∈ levels := List.mem_filter.mpr ⟨by simp, by simpa using material⟩
      exact (List.max?_eq_some_iff.mp highest).2 _ (List.mem_map.mpr ⟨z, inLevels, rfl⟩)
    refine ⟨top.val + 1, top.isLt, ?_, ?_⟩
    · intro z
      by_cases placed : D z q = .empty
      · rw [placed]
        by_cases lower : z.val < top.val + 1
        · rw [ite_eq_left lower]
          apply Classical.byContradiction
          intro nonempty
          let p : Site c.n := ⟨z.val, q⟩
          let s : Site c.n := ⟨top.val, q⟩
          have hp : p ∈ occupied after c.H := (occupied_iff _ _ _).mpr
            ⟨z.isLt, by simpa [p, after, Grid.raw, z.isLt] using Ne.symm nonempty⟩
          have hs : s ∈ occupied raw c.H := (occupied_iff _ _ _).mpr
            ⟨top.isLt, by simpa [s, raw, Grid.raw, top.isLt] using topLive⟩
          have added := stack_adds_above_lower D U controls p s hp (by simp [p, Grid.raw, z.isLt, placed]) hs rfl
          change top.val < z.val at added
          omega
        · simp [lower]
      · have below := Nat.lt_succ_of_le (lowerBound z placed)
        rw [ite_eq_left below]
        exact (keeps z placed).symm
    · intro z crystal
      have value := stack_crystal_from_lower spatial (by decide) D U z q crystal
      change T z q = D z q at value
      have lower : D z q = .C := value.symm.trans crystal
      exact Nat.lt_succ_of_le (lowerBound z (by simp [lower]))

theorem appendableDelta_stack (D U : Skeleton c) (controls : K D) : AppendableDelta D (stack spatial D U) := by
  let T := stack spatial D U
  let raw := stackInput spatial D U
  let low := Grid.raw Role.empty D
  let after := Grid.raw Role.empty T
  let delta := deltaRaw D T
  let height := 2 * c.H + 1
  have pref := columnPrefix_stack D U controls
  refine ⟨pref, columnPrefix_delta_crystal_free pref, ?_⟩
  intro g hg
  obtain ⟨p, hp⟩ := adhesionGroup_has_site _ _ hg
  obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
  by_cases ground : p.z = 0
  · exact ⟨p, hp, Or.inl ground⟩
  have lowEmpty : low p = .empty := by
    by_cases empty : low p = .empty
    · exact empty
    · exact False.elim (live (by change delta p = .empty; simp [delta, deltaRaw, T, show Grid.raw .empty D p ≠ .empty from empty]))
  have liveAfter : p ∈ occupied after c.H := by
    refine (occupied_iff _ _ _).mpr ⟨bound, ?_⟩
    change delta p ≠ .empty at live
    simpa [delta, deltaRaw, show Grid.raw .empty D p = .empty from lowEmpty, after] using live
  have moving : p ∉ (stationaryGroups (adhesionGroups raw height)).flatten := by
    intro fixed
    obtain ⟨h, hh, inside⟩ := List.mem_flatten.mp fixed
    have active := adhesionGroups_occupied raw height (stationaryGroups_subset _ hh) inside
    have nonempty := ((occupied_iff _ _ _).mp active).2
    have within : p.z < c.H + 1 := by omega
    exact nonempty (by simp [raw, stackInput, spatial, within, show Grid.raw .empty D p = .empty from lowEmpty])
  have keeps (a b : Site c.n) (pair : (a, b) ∈ settlement raw height []) (within : a.z < c.H)
      (unfixed : b ∉ (stationaryGroups (adhesionGroups raw height)).flatten) : delta a = after a := by
    have empty : low a = .empty := by
      apply Classical.byContradiction
      intro active
      have occupiedA : a ∈ occupied low c.H := (occupied_iff _ _ _).mpr ⟨within, active⟩
      have retained := stack_lower_fixed D U controls occupiedA
      have eq := settlement_unique_origin raw height [] pair retained
      exact unfixed (eq.symm ▸ stack_lower_stationary D U controls occupiedA)
    simp [delta, deltaRaw, show Grid.raw .empty D a = .empty from empty, after]
  obtain ⟨u, v, path, vLive, edge, row⟩ := collapse_projected_moved_support c raw height delta liveAfter
    (Nat.pos_of_ne_zero ground) moving keeps
  have back := connectedIn_symm (fun s t h => connected_symmetric delta s t ▸ h) path
  have member := adhesionGroups_closed delta c.H hg hp back
  have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).1
  have depth := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
  have below : ({u with z := u.z - 1} : Site c.n) = v := by cases u; cases v; simp_all
  exact ⟨u, member, Or.inr (below.symm ▸ ((occupied_iff _ _ _).mp vLive).2)⟩

private def appendBelow (D T : Skeleton c) (height : Nat) : Skeleton c :=
  fun z q => if z.val < height then T z q else D z q

private theorem append_layer (D T : Skeleton c) (possible : AppendableDelta D T) (z : Fin c.H)
    (controls : K (appendBelow D T z.val)) :
    StackAppend (appendBelow D T z.val) (appendBelow D T (z.val + 1)) := by
  let before := appendBelow D T z.val
  let next := appendBelow D T (z.val + 1)
  let delta := deltaRaw D T
  let feed (q : Fin c.n) := delta ⟨z.val, q⟩
  let layer := floorLayer c Role.empty feed
  have feedNoC (q : Fin c.n) : feed q ≠ .C := possible.2.1 _
  have new (q : Fin c.n) : feed q = if D z q = .empty then T z q else .empty := by
    simp [feed, delta, deltaRaw, Grid.raw, z.isLt]
  have columnRole (q : Fin c.n) (hf : feed q ≠ .empty) : D z q = .empty ∧ T z q = feed q := by
    rw [new] at hf
    split at hf
    · rename_i empty
      exact ⟨empty, by simp [new, empty]⟩
    · contradiction
  have clearance (t : Fin c.H) (q : Fin c.n) (high : z.val ≤ t.val) (hf : feed q ≠ .empty) :
      before t q = .empty := by
    obtain ⟨cut, _, slots, _⟩ := possible.1 q
    have upper : cut ≤ z.val := by
      apply Nat.le_of_not_gt
      intro lower
      have empty := (columnRole q hf).1
      rw [slots z, ite_eq_left lower] at empty
      exact hf ((columnRole q hf).2.symm.trans empty)
    have outside : ¬t.val < cut := by omega
    have atBefore : ¬t.val < z.val := by omega
    simp [before, appendBelow, atBefore, slots t, outside]
  have cells (t : Fin c.H) (q : Fin c.n) : next t q =
      if t = z ∧ feed q ≠ .empty then feed q else before t q := by
    by_cases eq : t = z
    · subst t
      have old : before z q = D z q := by simp [before, appendBelow]
      have later : next z q = T z q := by simp [next, appendBelow]
      rw [old, later]
      by_cases empty : D z q = .empty
      · simp [new, empty]
      · obtain ⟨cut, _, slots, _⟩ := possible.1 q
        have keeps : z.val < cut := by
          by_cases h : z.val < cut
          · exact h
          · exact False.elim (empty (by simp [slots z, h]))
        simp [new, slots z, keeps]
    · have unequal : t.val ≠ z.val := fun h => eq (Fin.ext h)
      by_cases lo : t.val < z.val
      · have hi : t.val < z.val + 1 := by omega
        simp [next, before, appendBelow, lo, hi, eq]
      · have hi : ¬t.val < z.val + 1 := by omega
        simp [next, before, appendBelow, lo, hi, eq]
  by_cases nonempty : ∃ q, feed q ≠ .empty
  · obtain ⟨q0, live0⟩ := nonempty
    have noCrystal (t : Fin c.H) (q : Fin c.n) : layer t q ≠ .C := by
      by_cases bottom : t.val = 0
      · simpa [layer, floorLayer, bottom] using feedNoC q
      · simp [layer, floorLayer, bottom]
    have made : SpatialMake layer := by
      apply (crystal_free_spatialMake_iff layer noCrystal).mpr
      refine ⟨grounded_stable _ (solid_columns_grounded _ ?_), ⟨⟨0, c.heightPositive⟩, q0, ?_⟩⟩
      · intro t q positive live
        exact False.elim (live (by simp [layer, floorLayer, Nat.ne_of_gt positive]))
      · simpa [layer, floorLayer, spatial] using live0
    have oneLayer : SingleLayerFeed layer := by
      refine ⟨made, ⟨0, c.heightPositive⟩, noCrystal, ?_⟩
      intro t q live
      apply Fin.ext
      by_cases h : t.val = 0
      · exact h
      · exact False.elim (live (by simp [layer, floorLayer, h]))
    have contact : z.val = 0 ∨ ∀ q ∈ layerColumns spatial feed,
        Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
          (fun q => before ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q != .empty) q := by
      by_cases bottom : z.val = 0
      · exact Or.inl bottom
      apply Or.inr
      intro q col
      let p : Site c.n := ⟨z.val, q⟩
      have pLive : p ∈ occupied delta c.H := by
        apply (occupied_iff _ _ _).mpr
        exact ⟨z.isLt, by simpa [layerColumns, spatial, feed, p] using col⟩
      obtain ⟨g, hg, hp⟩ := adhesionGroups_cover _ _ pLive
      obtain ⟨a, ha, supported⟩ := possible.2.2 g hg
      have row (s : Site c.n) (hs : s ∈ g) : s.z = z.val :=
        adhesionGroups_crystal_free_single_layer delta c.H (fun p _ => possible.2.1 p) hg s hs p hp
      have aDown : Grid.raw .empty T {a with z := a.z - 1} ≠ .empty := supported.resolve_left (by rw [row a ha]; exact bottom)
      have cols (s : Site c.n) (hs : s ∈ g) : s.q ∈ layerColumns spatial feed := by
        have active := ((occupied_iff _ _ _).mp (adhesionGroups_occupied delta c.H hg hs)).2
        have eq : (⟨z.val, s.q⟩ : Site c.n) = s := by cases s; exact congrArg (fun n => Site.mk n _) (row _ hs).symm
        simpa [layerColumns, spatial, feed, eq] using active
      have baseSupport : (before ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ a.q != .empty) = true := by
        have under : z.val - 1 < z.val := by omega
        have within : z.val - 1 < c.H := by have := z.isLt; omega
        have eq : ({a with z := a.z - 1} : Site c.n) = ⟨z.val - 1, a.q⟩ := by rw [row a ha]
        rw [eq] at aDown
        simpa [before, appendBelow, under, Grid.raw, within] using aDown
      have follows {s : Site c.n} (path : ConnectedIn (occupied delta c.H) (connected delta) s a)
          (hs : s ∈ g) : Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
            (fun q => before ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q != .empty) s.q := by
        induction path with
        | seed alive eq =>
          have equal := of_decide_eq_true eq
          rw [equal]
          exact .seed (cols a ha) baseSupport
        | @step s t alive edge rest ih =>
          have ht := adhesionGroups_closed delta c.H hg ha rest
          have sameS : (⟨z.val, s.q⟩ : Site c.n) = s := by cases s; exact congrArg (fun k => Site.mk k _) (row _ hs).symm
          have sameT : (⟨z.val, t.q⟩ : Site c.n) = t := by cases t; exact congrArg (fun k => Site.mk k _) (row _ ht).symm
          have sRole : delta s ≠ .C := possible.2.1 s
          have tRole : delta t ≠ .C := possible.2.1 t
          have level : s.z = t.z := (row s hs).trans (row t ht).symm
          have sOrd : delta s = .N := by
            cases h : delta s <;> simp_all [connected]
          have tOrd : delta t = .N := by
            cases h : delta t <;> simp_all [connected]
          have adj : ringAdjacent s.q t.q = true := by simpa [connected, level, sOrd, tOrd] using edge
          exact .step (cols s hs) (by simp [layerAdhesion, spatial, feed, sameS, sameT, sOrd, tOrd, adj]) (ih ht)
      exact follows (adhesionGroups_connectedIn delta c.H hg hp ha) hp
    have result := stack_layer_on_fixed_lower spatial (fun _ => Iff.rfl) before z feed feedNoC (by
      dsimp only
      intro p present under
      have bound : p.z < c.H + 1 := by omega
      have material := ((occupied_iff _ _ _).mp present).2
      have live : p ∈ occupied (Grid.raw .empty before) c.H := (occupied_iff _ _ _).mpr
        ⟨under, by simpa [Function.comp_apply, spatial, stackInput, bound] using material⟩
      exact stack_lower_stationary before layer controls live) clearance contact
    have asNext : stack spatial before layer = next := result.trans (funext fun t => funext fun q => (cells t q).symm)
    have finalLive : NonemptyGrid spatial (stack spatial before layer) := by
      rw [asNext]
      refine ⟨z, q0, ?_⟩
      simp [cells z q0, live0, spatial]
    change StackAppend before next
    rw [← asNext]
    exact .step .refl oneLayer finalLive
  · have equal : next = before := by
      funext t q
      rw [cells t q, ite_eq_right (fun inserted => nonempty ⟨q, inserted.2⟩)]
    change StackAppend before next
    rw [equal]
    exact .refl

theorem stackAppend_iff_appendable (D T : Skeleton c) (controls : K D) :
    StackAppend D T ↔ AppendableDelta D T := by
  constructor
  · intro chain
    induction chain with
    | refl =>
      have pref := columnPrefix_refl D
      refine ⟨pref, columnPrefix_delta_crystal_free pref, ?_⟩
      intro g hg
      obtain ⟨p, hp⟩ := adhesionGroup_has_site _ _ hg
      have material := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).2
      exact False.elim (material (by unfold deltaRaw; split <;> simp_all))
    | step before _ _ ih =>
      exact appendableDelta_trans ih (appendableDelta_stack _ _ (stackAppend_preserves_K controls before))
  · intro possible
    have combine {a b d : Skeleton c} (left : StackAppend a b) (right : StackAppend b d) : StackAppend a d := by
      induction right with
      | refl => exact left
      | step _ one live ih => exact .step ih one live
    have up (i : Nat) (bounds : i ≤ c.H) : StackAppend D (appendBelow D T i) := by
      induction i with
      | zero =>
        have eq : appendBelow D T 0 = D := by funext z q; simp [appendBelow]
        rw [eq]
        exact .refl
      | succ i ih =>
        have before := ih (by omega)
        exact combine before (append_layer D T possible ⟨i, by omega⟩ (stackAppend_preserves_K controls before))
    have result := up c.H (Nat.le_refl _)
    have equal : appendBelow D T c.H = T := by funext z q; simp [appendBelow, z.isLt]
    exact equal ▸ result

theorem columnPrefix_rotate {D T : Skeleton c} (coeff : ColumnPrefix D T) (turns : Nat) :
    ColumnPrefix (rotate D turns) (rotate T turns) := by
  intro q
  exact coeff (unturnCol q turns)

theorem appendableDelta_rotate {D T : Skeleton c} (possible : AppendableDelta D T) (turns : Nat) :
    AppendableDelta (rotate D turns) (rotate T turns) := by
  let raw := deltaRaw D T
  let out := deltaRaw (rotate D turns) (rotate T turns)
  let move (p : Site c.n) : Site c.n := {p with q := turnCol p.q turns}
  let undo (p : Site c.n) : Site c.n := {p with q := unturnCol p.q turns}
  have value (x : Skeleton c) (p : Site c.n) : Grid.raw .empty (rotate x turns) (move p) = Grid.raw .empty x p := by
    change (if h : p.z < c.H then x ⟨p.z, h⟩ (unturnCol (turnCol p.q turns) turns) else .empty) = _
    rw [unturn_turn]
    rfl
  have agrees (p : Site c.n) : out (move p) = raw p := by
    simp only [out, raw, deltaRaw, value]
  have back (p : Site c.n) : move (undo p) = p := by cases p; simp [move, undo, turn_unturn]
  have moves (p : Site c.n) (hp : p ∈ occupied raw c.H) : move p ∈ occupied out c.H := by
    obtain ⟨bound, material⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨bound, fun gone => material ((agrees p).symm.trans gone)⟩
  have old (p : Site c.n) (hp : p ∈ occupied out c.H) : undo p ∈ occupied raw c.H := by
    obtain ⟨bound, material⟩ := (occupied_iff _ _ _).mp hp
    refine (occupied_iff _ _ _).mpr ⟨bound, ?_⟩
    rw [← agrees (undo p), back]
    exact material
  have sameCol (p q : Site c.n) : ((move p).q == (move q).q) = (p.q == q.q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨turnCol_injective turns, fun eq => congrArg (fun q => turnCol q turns) eq⟩
  have coeff := columnPrefix_rotate possible.1 turns
  refine ⟨coeff, columnPrefix_delta_crystal_free coeff, ?_⟩
  intro g hg
  obtain ⟨p, hp⟩ := adhesionGroup_has_site _ _ hg
  have live := adhesionGroups_occupied out c.H hg hp
  obtain ⟨h, hh, inH⟩ := adhesionGroups_cover _ _ (old p live)
  obtain ⟨q, hq, below⟩ := possible.2.2 h hh
  have path := adhesionGroups_connectedIn raw c.H hh hq inH
  have transported : ConnectedIn (occupied out c.H) (connected out) (move q) p := by
    rw [← back p]
    apply reaches_map (occupied raw c.H) (occupied out c.H) (connected raw) (connected out) _ _ move moves _ _ path
    · intro s hs t ht edge
      have adjacent : ringAdjacent (move s).q (move t).q = ringAdjacent s.q t.q := rotate_adjacency _ _ _
      simpa only [connected, agrees, sameCol, adjacent] using edge
    · intro s hs seed
      have eq := of_decide_eq_true seed
      subst s
      exact .seed (moves _ hs) (by simp)
  refine ⟨move q, adhesionGroups_closed out c.H hg hp transported, ?_⟩
  rcases below with ground | support
  · exact Or.inl ground
  · apply Or.inr
    change Grid.raw .empty (rotate T turns) (move {q with z := q.z - 1}) ≠ .empty
    rwa [value]

theorem stackAppend_rotate_of_K {D T : Skeleton c} (controls : K D) (chain : StackAppend D T) (turns : Nat) :
    StackAppend (rotate D turns) (rotate T turns) :=
  (stackAppend_iff_appendable _ _ (controllable_rotate D turns controls)).mpr
    (appendableDelta_rotate ((stackAppend_iff_appendable _ _ controls).mp chain) turns)

end TMAM
