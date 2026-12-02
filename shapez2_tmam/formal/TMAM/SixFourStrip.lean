import TMAM.SixFourHalf

namespace TMAM

/-- The four-column example from Theory III, with its opposite half empty. -/
abbrev eightFour : Config := ⟨8, 4, by decide, by decide⟩

def blindSpot : Skeleton eightFour := fun z q =>
  match z.val, q.val with
  | 0, 0 => .N
  | 1, 0 => .C
  | 1, 1 | 1, 2 => .N
  | 0, 3 | 1, 3 | 2, 3 => .P
  | 3, 1 | 3, 2 | 3, 3 => .C
  | _, _ => .empty

theorem blindSpot_stable : Stable blindSpot := by
  funext z q
  exact (show ∀ (r : Fin 4) (s : Fin 8), spatialF blindSpot r s = blindSpot r s by decide +kernel) z q

theorem blindSpot_A : A blindSpot := by
  intro q
  exact (show ∀ s : Fin 8, admissible ((List.finRange 4).map (fun z => blindSpot z s)) = true by
    decide +kernel) q

/-- The contiguous three-column windows inside the four occupied columns. -/
def blindSpotWindow (start : Fin 2) : Skeleton sixFour := fun z q =>
  if kept : q.val < 3 then blindSpot z ⟨start.val + q.val, by change start.val + q.val < 8; omega⟩ else .empty

/-- The two internal three-column windows avoid both orientations of the forbidden scan. -/
theorem blindSpot_windows_avoid_forbidden (start : Fin 2) :
    sixFourForbidden (blindSpotWindow start) = false ∧
      sixFourForbidden (mirror6 (blindSpotWindow start)) = false :=
  (show ∀ k : Fin 2, sixFourForbidden (blindSpotWindow k) = false ∧
    sixFourForbidden (mirror6 (blindSpotWindow k)) = false by decide +kernel) start

end TMAM
