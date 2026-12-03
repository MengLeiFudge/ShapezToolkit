import TMAM.SixFiveThreePinClose
import TMAM.SixFiveSolver

namespace TMAM

local notation "E" => Role.empty
local notation "N" => Role.N
local notation "C" => Role.C
local notation "P" => Role.P

private def grid (rows : List (List Role)) : Skeleton sixFive := fun z q =>
  ((rows[z.val]?.getD [])[q.val]?).getD E

private def first : Skeleton sixFive := grid [
  [N,E,N,E,N,E],
  [C,E,C,N,C,E],
  [E,E,C,E,C,E],
  [E,E,C,E,C,E],
  [E,E,C,E,E,E]]

private def second : Skeleton sixFive := grid [
  [P,E,P,E,P,E],
  [N,E,N,E,N,E],
  [C,E,E,N,C,E],
  [E,E,E,E,C,E],
  [E,E,E,E,C,E]]

private def third : Skeleton sixFive := grid [
  [P,E,P,N,P,E],
  [P,E,P,E,P,E],
  [N,E,N,E,N,E],
  [C,E,E,E,E,E],
  [E,E,E,E,E,E]]

private theorem pinFirst : pin spatial first = second := (sameGrid_iff _ _).mp (by decide +kernel)
private theorem pinSecond : pin spatial second = third := (sameGrid_iff _ _).mp (by decide +kernel)
private def target : Skeleton sixFive := pin spatial third

private def liftedPinRaw : Raw 6 Role := Grid.raw E (grid [
  [P,E,P,E,P,E],
  [P,E,P,E,P,E],
  [P,E,P,E,P,E],
  [N,E,N,E,N,E],
  [C,E,E,N,E,E]])

private theorem firstRoot : SixFiveRoot first := by
  refine sixFive_root_of_peeling_seam first hasCornerDonors65 ⟨0,0,by decide⟩
    (grounded_stable _ (by unfold G; decide +kernel)) ?_ ?_
  · exact ⟨by unfold A; decide +kernel,grounded_stable _ (by unfold G; decide +kernel),by decide +kernel⟩
  · exact ⟨by unfold A; decide +kernel,grounded_stable _ (by unfold G; decide +kernel),by decide +kernel⟩

private theorem firstDirty : SixFiveLowSlot first 1 := by
  let g : Group 6 := [{ z := 1, q := (2 : Fin 6) }, ⟨2,2⟩, ⟨3,2⟩, ⟨4,2⟩]
  have hg : g ∈ pinBroken sixFive (Grid.raw E first) := by decide +kernel
  exact ⟨⟨1,2⟩,⟨g,hg,by decide⟩,by decide⟩

private theorem secondDirty : SixFiveLowSlot second 2 := by
  let g : Group 6 := [{ z := 2, q := (4 : Fin 6) }, ⟨3,4⟩, ⟨4,4⟩]
  have hg : g ∈ pinBroken sixFive (Grid.raw E second) := by decide +kernel
  exact ⟨⟨2,4⟩,⟨g,hg,by decide⟩,by decide⟩

private theorem thirdClean : ¬ SixFiveLowSlot third 3 := by
  have no : pinBroken sixFive (Grid.raw E third) = [] := by decide +kernel
  rintro ⟨_,⟨g,hg,_⟩,_⟩
  rw [no] at hg
  exact List.not_mem_nil hg

local macro "lateClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePinReplay 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem liftedRaw_eq : pinInput spatial (sixFive_raisedSecondReplayInput second) = liftedPinRaw := by
  funext p
  obtain ⟨z,q⟩ := p
  by_cases fit : z < 5
  · have values : ∀ v : Fin 5, ∀ q : Fin 6,
        (if v.val = 0 then pinInput spatial second ⟨0,q⟩ else pinInput spatial second ⟨v.val-1,q⟩) = liftedPinRaw ⟨v.val,q⟩ := by
      decide +kernel
    have eq := values ⟨z,fit⟩ q
    cases z with
    | zero => exact (sixFive_raisedSecondReplay_floor second q).trans eq
    | succ z => exact (sixFive_raisedSecondReplay_pinInput second z (by omega) q).trans eq
  · have blank : liftedPinRaw ⟨z,q⟩ = E := dite_eq_right fit
    exact ((lateClose% replay_pin_above_cap) _ ⟨z,q⟩ (by change 5 ≤ z; omega)).trans blank.symm

private def repairedRoot : Skeleton sixFive := grid [
  [P,E,P,E,P,E],
  [N,E,N,E,N,E],
  [C,E,C,E,C,E],
  [E,E,C,E,C,E],
  [E,E,C,E,E,E]]

private def repairedMiddle : Skeleton sixFive := grid [
  [P,E,P,N,P,E],
  [P,E,P,E,P,E],
  [N,E,N,E,N,E],
  [C,E,E,E,C,E],
  [E,E,E,E,C,E]]

private def floorFeed : Skeleton sixFive := grid [[E,E,E,N,E,E]]

private theorem repairedRoot_valid : SixFiveRoot repairedRoot := by
  refine sixFive_root_of_peeling_seam repairedRoot hasCornerDonors65 ⟨0,0,by decide⟩
    (grounded_stable _ (by unfold G; decide +kernel)) ?_ ?_
  · exact ⟨by unfold A; decide +kernel,grounded_stable _ (by unfold G; decide +kernel),by decide +kernel⟩
  · exact ⟨by unfold A; decide +kernel,grounded_stable _ (by unfold G; decide +kernel),by decide +kernel⟩

private theorem repairedReplay : TailForm repairedRoot (fun z q => pinInput spatial third ⟨z.val,q⟩) 2 := by
  have feed : SingleLayerFeed floorFeed := by
    have noC : ∀ (z : Fin 5) (q : Fin 6), floorFeed z q ≠ C := by decide
    have layer : ∀ (z : Fin 5) (q : Fin 6), floorFeed z q ≠ E → z = 0 := by decide
    have make := (crystal_free_spatialMake_iff floorFeed noC).mpr
      ⟨(sameGrid_iff _ _).mp (by decide +kernel), ⟨0,3,by decide⟩⟩
    exact ⟨make,0,noC,layer⟩
  have middle : stack spatial (pin spatial repairedRoot) floorFeed = repairedMiddle :=
    (sameGrid_iff _ _).mp (by decide +kernel)
  have live : NonemptyGrid spatial (stack spatial (pin spatial repairedRoot) floorFeed) := by
    rw [middle]
    exact ⟨0,3,by decide⟩
  have chain : StackAppend (pin spatial repairedRoot) (stack spatial (pin spatial repairedRoot) floorFeed) :=
    .step .refl feed live
  have append : StackAppend (pin spatial repairedRoot) repairedMiddle := middle ▸ chain
  have finish : pin spatial repairedMiddle = (fun z q => pinInput spatial third ⟨z.val,q⟩ : Skeleton sixFive) :=
    (sameGrid_iff _ _).mp (by decide +kernel)
  exact .step (.step (.zero .refl) append) (finish ▸ .refl)

/-- A normal cell can reach an empty floor during the raised second pin. The corresponding
original cell had already reached the floor before the third pin, so the target needs a pin there. -/
theorem sixFive_last_append_counterexample :
    ∃ r x a b c : Skeleton sixFive,
      SixFiveRoot r ∧ SixFiveThreeTrace r x a b c ∧ x 4 0 = C ∧
      SixFiveLowSlot a 1 ∧ SixFiveLowSlot b 2 ∧ ¬ SixFiveLowSlot c 3 ∧
      (¬ AppendableDelta (pin spatial (sixFive_raisedSecondReplayInput b)) (fun z q => pinInput spatial c ⟨z.val,q⟩)) ∧
      (∃ start, SixFiveRoot start ∧ TailForm start (fun z q => pinInput spatial c ⟨z.val,q⟩) 2) := by
  refine ⟨first,target,first,second,third,firstRoot,⟨.refl,pinFirst.symm ▸ .refl,pinSecond.symm ▸ .refl,.refl⟩,
    ?_,firstDirty,secondDirty,thirdClean,?_,⟨repairedRoot,repairedRoot_valid,repairedReplay⟩⟩
  · decide +kernel
  · intro append
    have raised : (pin spatial (sixFive_raisedSecondReplayInput second)) 0 3 = N := by
      change collapse sixFive E id (pinInput spatial (sixFive_raisedSecondReplayInput second)) 5 [] 0 3 = N
      rw [liftedRaw_eq]
      decide +kernel
    have rawRaised : Grid.raw E (pin spatial (sixFive_raisedSecondReplayInput second)) ⟨0,3⟩ = N := raised
    have nonempty : Grid.raw E (pin spatial (sixFive_raisedSecondReplayInput second)) ⟨0,3⟩ ≠ E :=
      fun h => Role.noConfusion (raised.symm.trans h)
    have kept := columnPrefix_keeps append.1 ⟨0,3⟩ nonempty
    have targetPin : pinInput spatial third ⟨0,3⟩ = P := by decide +kernel
    change pinInput spatial third ⟨0,3⟩ = _ at kept
    exact Role.noConfusion (targetPin.symm.trans (kept.trans rawRaised))

end TMAM
