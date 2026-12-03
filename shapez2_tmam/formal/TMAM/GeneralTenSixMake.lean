import TMAM.GeneralTenSixFamily

namespace TMAM

private theorem packedColumns_stable {c : Config} (x : Skeleton c) (cols : Fin c.n → Prop)
    (height : Nat) [DecidablePred cols]
    (live : ∀ z q, x z q ≠ .empty ↔ cols q ∧ z.val < height) : Stable x := by
  unfold Stable spatialF
  rw [collapse_eq_of_solid_columns c .empty id (Grid.raw .empty x) c.H (Nat.le_refl _) (fun _ => Iff.rfl)]
  · funext z q
    simp [Grid.raw, z.isLt]
  · rintro ⟨z,q⟩ mem pos
    obtain ⟨bound,present⟩ := (occupied_iff _ _ _).mp mem
    change z < c.H at bound
    change 0 < z at pos
    have fits : z - 1 < c.H := by omega
    simp only [Function.comp_apply, id_eq, Grid.raw, dite_eq_left bound] at present
    simp only [id_eq, Grid.raw, dite_eq_left fits]
    have ⟨keep,low⟩ := (live ⟨z,bound⟩ q).mp present
    exact (live ⟨z-1,fits⟩ q).mpr ⟨keep,by change z - 1 < height; change z < height at low; omega⟩

private theorem cut_make_mask {c : Config} (x : Skeleton c) (side : Side) (made : SpatialMake x)
    (crystals : ∀ z q, x z q = .C → side.keeps q = true)
    (stable : Stable (stripMask x side)) (live : NonemptyGrid spatial (stripMask x side)) :
    SpatialMake (stripMask x side) := by
  have eq := strip_cut_eq_stable_mask x side crystals stable
  rw [← eq] at live ⊢
  exact .unary (.cut side) made live

private theorem rotate_one_make {c : Config} {x : Skeleton c} (made : SpatialMake x) : SpatialMake (rotate x 1) := by
  apply MakeWith.unary (.rotate 1) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q 1,?_⟩
  change x z (unturnCol (turnCol q 1) 1) ≠ .empty
  rwa [unturn_turn]

private def triggerPacked (c : Config) : Skeleton c := fun z q =>
  if z.val < 6 then if z.val = 5 ∧ q.val = c.n / 2 - 1 then .C else .N else .empty

private theorem triggerPacked_live (c : Config) (z : Fin c.H) (q : Fin c.n) :
    triggerPacked c z q ≠ .empty ↔ z.val < 6 := by
  by_cases hz : z.val < 6 <;> by_cases h : z.val = 5 ∧ q.val = c.n / 2 - 1 <;>
    simp [triggerPacked, hz, h]

private theorem triggerPacked_spatialMake (c : Config) (high : 6 ≤ c.H) : SpatialMake (triggerPacked c) := by
  have top : 5 < c.H := by omega
  apply strip_make_rectangular _ ⟨5,top⟩
  · intro z q h
    have hz : z.val < 6 := by change z.val ≤ 5 at h; omega
    by_cases hit : z.val = 5 ∧ q.val = c.n / 2 - 1 <;> simp [triggerPacked,hz,hit]
  · intro z q h
    have hz : ¬ z.val < 6 := by change 5 < z.val at h; omega
    simp [triggerPacked,hz]

private theorem triggerFront_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (stripMask (triggerPacked c) .front) := by
  have reads z q : stripMask (triggerPacked c) .front z q ≠ .empty ↔ q.val < c.n / 2 ∧ z.val < 6 := by
    by_cases side : q.val < c.n / 2 <;> simp [stripMask,Side.keeps,side,triggerPacked_live]
  apply cut_make_mask _ _ (triggerPacked_spatialMake c high)
  · intro z q crystal
    have col : q.val = c.n / 2 - 1 := by
      by_cases hit : z.val = 5 ∧ q.val = c.n / 2 - 1
      · exact hit.2
      · by_cases hz : z.val < 6 <;> simp [triggerPacked,hit,hz] at crystal
    simpa [Side.keeps,col] using (show c.n / 2 - 1 < c.n / 2 by omega)
  · exact packedColumns_stable _ _ _ reads
  · exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,(reads _ _).mpr ⟨by change 0 < c.n / 2; omega,by change 0 < 6; decide⟩⟩

private def triggerColumn (c : Config) : Skeleton c := fun z q =>
  if q.val = c.n / 2 ∧ z.val < 6 then if z.val = 5 then .C else .N else .empty

private theorem triggerWindow_eq (c : Config) (wide : 10 ≤ c.n) :
    stripMask (rotate (stripMask (triggerPacked c) .front) 1) .back = triggerColumn c := by
  funext z q
  have one : 1 % c.n = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases kept : c.n / 2 ≤ q.val
  · have pred : (q.val + c.n - 1) % c.n = q.val - 1 := by
      have eq : q.val + c.n - 1 = q.val - 1 + c.n := by omega
      rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    by_cases onSeam : q.val = c.n / 2
    · have lo : c.n / 2 - 1 < c.n / 2 := by omega
      simp only [stripMask,rotate,Side.keeps,decide_eq_true_eq,one,kept,ite_eq_left,pred]
      by_cases hz : z.val < 6 <;> simp [lo,triggerPacked,triggerColumn,onSeam,hz]
    · have lo : ¬ q.val - 1 < c.n / 2 := by omega
      simp [stripMask,rotate,Side.keeps,one,kept,pred,lo,triggerColumn,onSeam]
  · have neq : q.val ≠ c.n / 2 := by omega
    simp [stripMask,Side.keeps,kept,triggerColumn,neq]

private theorem triggerColumn_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (triggerColumn c) := by
  let x := rotate (stripMask (triggerPacked c) .front) 1
  have eq : stripMask x .back = triggerColumn c := triggerWindow_eq c wide
  rw [← eq]
  apply cut_make_mask _ _ (rotate_one_make (triggerFront_made c wide high))
  · intro z q crystal
    have one : 1 % c.n = 1 := Nat.mod_eq_of_lt (by omega)
    let orig := (q.val + c.n - 1) % c.n
    have bound : orig < c.n := Nat.mod_lt _ c.widthPositive
    simp only [rotate, stripMask, Side.keeps, decide_eq_true_eq, one] at crystal
    change (if orig < c.n / 2 then triggerPacked c z ⟨orig,bound⟩ else .empty) = .C at crystal
    split at crystal
    · have atCrystal : orig = c.n / 2 - 1 := by
        by_cases hit : z.val = 5 ∧ orig = c.n / 2 - 1
        · exact hit.2
        · by_cases hz : z.val < 6 <;> simp [triggerPacked,hit,hz] at crystal
      have atSeam : q.val = c.n / 2 := by
        by_cases nonzero : 0 < q.val
        · have hp : orig = q.val - 1 := by
            dsimp [orig]
            rw [show q.val + c.n - 1 = q.val - 1 + c.n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
        · have hp : orig = c.n - 1 := by
            dsimp [orig]
            rw [show q.val = 0 by omega, Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
          omega
      simp [Side.keeps,atSeam]
    · cases crystal
  · rw [eq]
    apply packedColumns_stable _ (fun q => q.val = c.n / 2) 6
    intro z q
    by_cases h : q.val = c.n / 2 ∧ z.val < 6 <;> by_cases top : z.val = 5 <;>
      simp [triggerColumn,h,top]
  · rw [eq]
    exact ⟨⟨0,by omega⟩,⟨c.n / 2,by omega⟩,by simp [triggerColumn,spatial]⟩

local macro "witness%" name:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.TMAM.GeneralTenSixWitness 0 |>.str "TMAM").append name.getId)

/-- The tight trigger column is manufactured by two half-cuts and one rotation. -/
theorem generalTenSixPreCut_back_spatialMake (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (stripMask (generalTenSixPreCut c) .back) := by
  have eq : stripMask (generalTenSixPreCut c) .back = triggerColumn c := by
    funext z q
    have seam : 5 ≤ c.n / 2 := by omega
    by_cases back : c.n / 2 ≤ q.val
    · have start : c.n / 2 - 5 ≤ q.val := by omega
      simp only [stripMask,Side.keeps,decide_eq_true_eq,back,ite_eq_left,generalTenSixPreCut,start]
      by_cases edge : q.val = c.n / 2
      · have column : q.val - (c.n / 2 - 5) = 5 := by omega
        rw [column]
        by_cases fit : z.val < 6
        · have table : ∀ r : Fin 6, (witness% witnessCell10) r.val 5 = if r.val = 5 then .C else .N := by decide
          simpa [triggerColumn,edge,fit] using table ⟨z.val,fit⟩
        · rw [(witness% witnessCell10_above) _ _ (by omega)]
          simp [triggerColumn,fit]
      · rw [(witness% witnessCell10_outside) _ _ (by omega)]
        simp [triggerColumn,edge]
    · have off : q.val ≠ c.n / 2 := by omega
      simp [stripMask,Side.keeps,triggerColumn,back,off]
  rw [eq]
  exact triggerColumn_made c wide high

/-- A construction of the retained frame suffices for the seam-aligned input. -/
theorem generalTenSixPreCut_spatialMake_of_front (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (front : SpatialMake (stripMask (generalTenSixPreCut c) .front)) : SpatialMake (generalTenSixPreCut c) :=
  generalTenSixPreCut_spatialMake_of_halves c wide high front (generalTenSixPreCut_back_spatialMake c wide high)

/-- The original trace constructs the retained frame before the trigger is attached. -/
theorem tenSixPreCut_front_spatialMake : SpatialMake (stripMask tenSixPreCut .front) := by
  let trace := (witness% tenSixTrace)
  have index : 82 < trace.length := by decide
  have made := (witness% tenSixCheck_sound) [] trace (by simp) (witness% tenSixTrace_valid)
    trace[82] (List.getElem_mem index)
  have eq : (witness% tenSixGrid) ((witness% TenSixStep.rows) trace[82]) = stripMask tenSixPreCut .front := by
    apply (witness% grid_ext10)
    change ∀ z q, (witness% tenSixGrid) (rows10% ["N...N", "", "CNNNC", "C.N.C", "CNN.N", "...NC"]) z q =
      stripMask tenSixPreCut .front z q
    decide +kernel
  exact eq ▸ made

/-- A manufactured frame yields a stable manufactured input with an unstable cut. -/
theorem general_ten_six_unstable_cut_of_front (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (front : SpatialMake (stripMask (generalTenSixPreCut c) .front)) :
    ∃ x : Skeleton c, A x ∧ Stable x ∧ SpatialMake x ∧
      NonemptyGrid spatial (cut spatial x .front) ∧ SpatialMake (cut spatial x .front) ∧
      ¬ Stable (cut spatial x .front) := by
  have made := generalTenSixPreCut_spatialMake_of_front c wide high front
  obtain ⟨rules,stable,live,cutMade,unstable⟩ := general_ten_six_unstable_cut_of_make c wide high made
  exact ⟨generalTenSixPreCut c,rules,stable,made,live,cutMade,unstable⟩

/-- The same witness exists with labels once the retained frame is manufactured. -/
theorem general_ten_six_unstable_cut_make_of_front (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (front : SpatialMake (stripMask (generalTenSixPreCut c) .front)) :
    ∃ x : Shape c, A (erase x) ∧ Stable (erase x) ∧ Make x ∧
      Make (cut labeled x .front) ∧ ¬ Stable (erase (cut labeled x .front)) := by
  obtain ⟨s,rules,stable,made,_,cutMade,unstable⟩ := general_ten_six_unstable_cut_of_front c wide high front
  let cell : Role → Cell := fun r => match r with
    | .empty => .empty
    | .N => .ordinary .circle .uncolored
    | .P => .pin
    | .C => .crystal .red
  let x : Shape c := fun z q => cell (s z q)
  have eq : erase x = s := by
    funext z q
    change (cell (s z q)).role = s z q
    cases s z q <;> rfl
  refine ⟨x,?_,?_,(make_iff_spatialMake x).mpr ?_,(make_iff_spatialMake _).mpr ?_,?_⟩
  all_goals (simp only [erase_cut, eq]; assumption)

end TMAM
