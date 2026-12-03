import TMAM.SixFiveCertPilot

namespace TMAM

/-- A window is packed in thirty bits, with ten bits per column. -/
abbrev ProjState65 := Nat

private def roleDigit65 : Role → Nat
  | .empty => 0
  | .N => 1
  | .C => 2
  | .P => 3

private def digitRole65 : Nat → Role
  | 1 => .N
  | 2 => .C
  | 3 => .P
  | _ => .empty

private def packColumn65 (col : Fin 5 → Role) : Nat :=
  roleDigit65 (col 0) + 4 * roleDigit65 (col 1) + 16 * roleDigit65 (col 2) +
  64 * roleDigit65 (col 3) + 256 * roleDigit65 (col 4)

private def unpackColumn65 (code : Nat) (z : Fin 5) : Role :=
  digitRole65 ((code / (4 ^ z.val)) % 4)

private theorem digit_lt65 (r : Role) : roleDigit65 r < 4 := by cases r <;> decide

private theorem packColumn_lt65 (col : Fin 5 → Role) : packColumn65 col < 1024 := by
  unfold packColumn65
  have := digit_lt65 (col 0)
  have := digit_lt65 (col 1)
  have := digit_lt65 (col 2)
  have := digit_lt65 (col 3)
  have := digit_lt65 (col 4)
  omega

private theorem unpack_packColumn65 (col : Fin 5 → Role) (z : Fin 5) :
    unpackColumn65 (packColumn65 col) z = col z := by
  have levels : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  have decode (r : Role) : digitRole65 (roleDigit65 r) = r := by cases r <;> rfl
  have := digit_lt65 (col 0)
  have := digit_lt65 (col 1)
  have := digit_lt65 (col 2)
  have := digit_lt65 (col 3)
  have := digit_lt65 (col 4)
  rcases levels z with rfl | rfl | rfl | rfl | rfl <;>
    unfold unpackColumn65 <;> rw [← decode (col _)] <;> congr 1 <;>
    simp only [packColumn65, Fin.val_zero, Fin.val_one,
      show (4 : Nat) ^ (2 : Fin 5).val = 16 by decide,
      show (4 : Nat) ^ (3 : Fin 5).val = 64 by decide,
      show (4 : Nat) ^ (4 : Fin 5).val = 256 by decide] <;> omega

private def packWindow65 (l m r : Nat) : ProjState65 := l + 1024 * m + 1048576 * r

/-- Store the three visible columns in window order. -/
def encodeProj65 (h : Skeleton sixFive) : ProjState65 :=
  packWindow65 (packColumn65 (fun z => h z 0)) (packColumn65 (fun z => h z 1))
    (packColumn65 (fun z => h z 2))

/-- Recover a window, filling the other half with empty cells. -/
def decodeProj65 (s : ProjState65) : Skeleton sixFive := fun z q =>
  if q = 0 then unpackColumn65 (s % 1024) z
  else if q = 1 then unpackColumn65 (s / 1024 % 1024) z
  else if q = 2 then unpackColumn65 (s / 1048576 % 1024) z else .empty

private theorem window_columns65 (q : Fin 6) (inside : q.val < 3) : q = 0 ∨ q = 1 ∨ q = 2 :=
  (by decide : ∀ q : Fin 6, q.val < 3 → q = 0 ∨ q = 1 ∨ q = 2) q inside

/-- The packed code preserves each visible cell. -/
theorem decode_encodeProj65 (h : Skeleton sixFive) (z : Fin 5) (q : Fin 6) (inside : q.val < 3) :
    decodeProj65 (encodeProj65 h) z q = h z q := by
  let l := packColumn65 (fun z => h z 0)
  let m := packColumn65 (fun z => h z 1)
  let r := packColumn65 (fun z => h z 2)
  have lh : l < 1024 := packColumn_lt65 _
  have mh : m < 1024 := packColumn_lt65 _
  have rh : r < 1024 := packColumn_lt65 _
  have regroup : packWindow65 l m r = l + 1024 * (m + 1024 * r) := by
    simp [packWindow65,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
  have left : packWindow65 l m r % 1024 = l := by
    rw [regroup,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lh]
  have midDiv : packWindow65 l m r / 1024 = m + 1024 * r := by
    rw [regroup,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lh,Nat.zero_add]
  have mid : packWindow65 l m r / 1024 % 1024 = m := by
    rw [midDiv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mh]
  have right : packWindow65 l m r / 1048576 % 1024 = r := by
    rw [← show (1024 : Nat) * 1024 = 1048576 by decide,← Nat.div_div_eq_div_mul,
      midDiv,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt mh,Nat.zero_add,Nat.mod_eq_of_lt rh]
  change decodeProj65 (packWindow65 l m r) z q = h z q
  rcases window_columns65 q inside with rfl | rfl | rfl
  · change unpackColumn65 (packWindow65 l m r % 1024) z = h z 0
    rw [left]; exact unpack_packColumn65 _ _
  · change unpackColumn65 (packWindow65 l m r / 1024 % 1024) z = h z 1
    rw [mid]; exact unpack_packColumn65 _ _
  · change unpackColumn65 (packWindow65 l m r / 1048576 % 1024) z = h z 2
    rw [right]; exact unpack_packColumn65 _ _

private theorem decode_encode_blank65 (h : Skeleton sixFive)
    (blank : ∀ z (q : Fin 6), 3 ≤ q.val → h z q = .empty) : decodeProj65 (encodeProj65 h) = h := by
  funext z q
  by_cases inside : q.val < 3
  · exact decode_encodeProj65 h z q inside
  · have outside : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by
      refine ⟨?_,?_,?_⟩ <;> intro e <;> subst q <;> exact inside (by decide)
    simp [decodeProj65,outside.1,outside.2.1,outside.2.2,blank z q (by omega)]

private def row65 (col : Fin 5 → Role) (z : Nat) : Role := if h : z < 5 then col ⟨z,h⟩ else .empty

private def demandRows65 (lift : Nat) (next : Fin 5 → Role) : List Nat :=
  (List.range 5).filter fun z => decide (lift ≤ z) && row65 next z != .empty

private def matchesOrigin65 (lift : Nat) (prev next : Fin 5 → Role) (z s : Nat) : Bool :=
  row65 prev s == row65 next z && decide (z ≤ s + lift) && decide (s + lift < 5) &&
    (row65 next z != .C || decide (z = s + lift))

/-- Greedily match required rows to the earliest admissible source rows. -/
private def matchRows65 (fits : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | z :: zs, s :: ss =>
    if fits z s then matchRows65 fits zs ss else matchRows65 fits (z :: zs) ss
termination_by _ src => src.length

private theorem matchRows65_complete {fits : Nat → Nat → Bool} (src : Nat → Nat)
    {targets sources : List Nat} (orderedTargets : targets.Pairwise (· < ·))
    (orderedSources : sources.Pairwise (· < ·))
    (available : ∀ z ∈ targets, src z ∈ sources ∧ fits z (src z) = true)
    (monotone : ∀ a ∈ targets, ∀ b ∈ targets, a < b → src a < src b) :
    matchRows65 fits targets sources = true := by
  induction sources generalizing targets with
  | nil =>
    cases targets with
    | nil => simp [matchRows65]
    | cons z zs => exact (List.not_mem_nil (available z (by simp)).1).elim
  | cons s ss ih =>
    cases targets with
    | nil => simp [matchRows65]
    | cons z zs =>
      have ⟨low,ts⟩ := List.pairwise_cons.mp orderedTargets
      have ⟨first,ssOrder⟩ := List.pairwise_cons.mp orderedSources
      have hz := available z (by simp)
      have sLe : s ≤ src z := (List.mem_cons.mp hz.1).elim (fun e => e ▸ Nat.le_refl _) (fun h => Nat.le_of_lt (first _ h))
      have tail (t : Nat) (ht : t ∈ zs) : src t ∈ ss ∧ fits t (src t) = true := by
        have ht' := List.mem_cons_of_mem z ht
        have larger := monotone z (by simp) t ht' (low t ht)
        have info := available t ht'
        exact ⟨(List.mem_cons.mp info.1).resolve_left (by omega),info.2⟩
      rw [matchRows65]
      split
      · exact ih ts ssOrder tail (fun a ha b hb => monotone a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      · rename_i miss
        apply ih orderedTargets ssOrder _ monotone
        intro t ht
        rcases List.mem_cons.mp ht with rfl | rest
        · exact ⟨(List.mem_cons.mp hz.1).resolve_left (fun e => miss (e ▸ hz.2)),hz.2⟩
        · exact tail t rest

private def checkOriginsColumn65 (lift : Nat) (prev next : Fin 5 → Role) : Bool :=
  matchRows65 (matchesOrigin65 lift prev next) (demandRows65 lift next) (List.range 5)

private theorem origins_column_complete65 {lift : Nat} {prev next : Skeleton sixFive}
    (origins : ProjOrigins65 lift prev next) {q : Fin 6} (inside : q.val < 3) :
    checkOriginsColumn65 lift (fun z => prev z q) (fun z => next z q) = true := by
  obtain ⟨source,valid,order⟩ := origins
  let sourceNat (z : Nat) := if fit : z < 5 then (source ⟨z,fit⟩ q).val else 0
  have demand (z : Nat) (hz : z ∈ demandRows65 lift (fun z => next z q)) :
      ∃ fit : z < 5, lift ≤ z ∧ next ⟨z,fit⟩ q ≠ .empty := by
    obtain ⟨hr,need⟩ := List.mem_filter.mp hz
    have fit := List.mem_range.mp hr
    have test := Bool.and_eq_true_iff.mp need
    exact ⟨fit,of_decide_eq_true test.1,by simpa [row65,fit] using test.2⟩
  apply matchRows65_complete sourceNat (List.pairwise_lt_range.filter _) List.pairwise_lt_range
  · intro z hz
    obtain ⟨fit,above,live⟩ := demand z hz
    have ⟨eq,falls,cap,crystal⟩ := valid ⟨z,fit⟩ q inside above live
    let s := source ⟨z,fit⟩ q
    have hs := s.isLt
    have cr : (next ⟨z,fit⟩ q != .C || decide (z = s.val + lift)) = true := by
      by_cases h : next ⟨z,fit⟩ q = .C
      · have eq : z = s.val + lift := crystal h
        simp [eq]
      · simp [h]
    refine ⟨by simp [sourceNat,fit,hs,s],?_⟩
    have cap' : s.val + lift < 5 := cap
    have falls' : z ≤ s.val + lift := falls
    simp [matchesOrigin65,sourceNat,fit,hs,row65,eq,falls',cap',cr,s]
  · intro a ha b hb ab
    obtain ⟨af,al,an⟩ := demand a ha
    obtain ⟨bf,_,bn⟩ := demand b hb
    simpa only [sourceNat,dite_eq_left af,dite_eq_left bf] using order ⟨a,af⟩ ⟨b,bf⟩ q inside al ab an bn

private def word65 (col : Fin 5 → Role) : List Role := (List.finRange 5).map col

private theorem read_word65 (col : Fin 5 → Role) (z : Fin 5) : (word65 col)[z.val]?.getD .empty = col z := by
  simp [word65,z.isLt]

private def admissibleCodes65 : List Nat :=
  admissibleColumns65.map fun w => packColumn65 (fun z => w[z.val]?.getD .empty)

private theorem admissible_code65 {x : Skeleton sixFive} (rules : A x) (q : Fin 6) :
    packColumn65 (fun z => x z q) ∈ admissibleCodes65 := by
  apply List.mem_map.mpr
  refine ⟨word65 (fun z => x z q),(mem_admissibleColumns65 _).mpr ((admissibleCol65_iff_A x).mpr rules q),?_⟩
  congr 1
  funext z
  exact read_word65 _ z

private theorem proj3_read65 (x : Skeleton sixFive) (start : Fin 6) (z : Fin 5) {q : Fin 6}
    (inside : q.val < 3) : proj3 x start z q = x z (turnCol q start.val) := ite_eq_left inside

private theorem proj3_blank65 (x : Skeleton sixFive) (start : Fin 6) (z : Fin 5) (q : Fin 6)
    (outside : 3 ≤ q.val) : proj3 x start z q = .empty := by simp [proj3,show ¬ q.val < 3 by omega]

private def combineCodes65 (left middle right : List Nat) : List ProjState65 :=
  left.flatMap fun l => middle.flatMap fun m => right.map (packWindow65 l m)

private theorem mem_combineCodes65 {left middle right : List Nat} {l m r : Nat}
    (hl : l ∈ left) (hm : m ∈ middle) (hr : r ∈ right) :
    packWindow65 l m r ∈ combineCodes65 left middle right :=
  List.mem_flatMap.mpr ⟨l,hl,List.mem_flatMap.mpr ⟨m,hm,List.mem_map.mpr ⟨r,hr,rfl⟩⟩⟩

private def rowsOf65 (r : Role) (col : Fin 5 → Role) : List (Fin 5) :=
  (List.finRange 5).filter (fun z => col z == r)

private def pinColumnFeed65 (prev : Fin 5 → Role) (z : Fin 5) : Role :=
  if z.val = 0 then if prev 0 == .empty then .empty else .P
  else prev ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩

private def checkPinStock65 (prev next : Fin 5 → Role) : Bool :=
  (rowsOf65 .N (pinColumnFeed65 prev)).length == (rowsOf65 .N next).length &&
  (rowsOf65 .P (pinColumnFeed65 prev)).length == (rowsOf65 .P next).length

private def originCodes65 (lift : Nat) (next : Fin 5 → Role) : List Nat :=
  admissibleCodes65.filter fun word =>
    let prev := unpackColumn65 word
    (lift == 0 || ((next 0 == .P) == (prev 0 != .empty) && checkPinStock65 prev next)) &&
      checkOriginsColumn65 lift prev next

private def checkStableProj65 (h : Skeleton sixFive) : Bool :=
  let settled := spatialF h
  (List.finRange 5).all fun z => (List.finRange 3).all fun q =>
    let column : Fin 6 := ⟨q.val,by change q.val < 6; omega⟩
    settled z column == h z column

private def checkPrefixColumn65 (cut : Nat) (next : Fin 5 → Role) : Bool :=
  (List.finRange 5).all fun z => next z != .C || decide (z.val < cut)

private def prefixCodes65 (next : Fin 5 → Role) : List Nat :=
  (List.range 6).filterMap fun cut => if checkPrefixColumn65 cut next then
    some (packColumn65 (fun z => if z.val < cut then next z else .empty)) else none

private def lowerRow65 (z : Fin 5) : Fin 5 := ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩

private def checkStackSupport65 (prev next : Skeleton sixFive) : Bool :=
  (List.finRange 5).all fun z =>
    if 0 < z.val then
      ((List.finRange 3).all fun q =>
        let col : Fin 6 := ⟨q.val,by change q.val < 6; omega⟩
        next z col != .P || next (lowerRow65 z) col != .empty) &&
      ((prev z 1 != .empty || next z 1 != .N) || next (lowerRow65 z) 1 != .empty ||
        (prev z 0 == .empty && next z 0 == .N) || (prev z 2 == .empty && next z 2 == .N))
    else true

private def stackCodes65 (next : Skeleton sixFive) : List ProjState65 :=
  (combineCodes65 (prefixCodes65 (fun z => next z 0)) (prefixCodes65 (fun z => next z 1))
    (prefixCodes65 (fun z => next z 2))).filter fun code => checkStackSupport65 (decodeProj65 code) next

private def originWindowCodes65 (lift : Nat) (next : Skeleton sixFive) : List ProjState65 :=
  combineCodes65 (originCodes65 lift (fun z => next z 0)) (originCodes65 lift (fun z => next z 1))
    (originCodes65 lift (fun z => next z 2))

private def pinFloorCheck65 (next : Skeleton sixFive) : Bool :=
  next 0 0 != .C && next 0 1 != .C && next 0 2 != .C

private def cutSites65 : List (Fin 5 × Fin 6) :=
  (List.finRange 5).flatMap fun z => (List.finRange 3).map fun q => (z,⟨q.val,by omega⟩)

private def deleteChoices65 {α : Type} : List α → List (List α)
  | [] => [[]]
  | p :: ps => let tail := deleteChoices65 ps; tail ++ tail.map (p :: ·)

private def cutMaskSites65 (prev next : Skeleton sixFive) : List (Fin 5 × Fin 6) :=
  cutSites65.filter fun (z,q) => prev z q == .C && next z q != .C

private def maskedCutFeed65 (prev : Skeleton sixFive) (removed : List (Fin 5 × Fin 6)) : Skeleton sixFive :=
  fun z q => if removed.contains (z,q) then .empty else prev z q

private def checkWindowEq65 (a b : Skeleton sixFive) : Bool :=
  cutSites65.all fun (z,q) => a z q == b z q

private def checkCutReplay65 (prev next : Skeleton sixFive) : Bool :=
  (deleteChoices65 (cutMaskSites65 prev next)).any fun removed =>
    checkWindowEq65 (spatialF (maskedCutFeed65 prev removed)) next

private def cutCodes65 (next : Skeleton sixFive) : List ProjState65 :=
  (originWindowCodes65 0 next).filter fun code => checkCutReplay65 (decodeProj65 code) next

/-- Enumerate a superset of true reverse edges by filtering individual columns
    before taking their product. Cut permits extra deletion masks and pin
    permits extra placements consistent with ordered origins and material counts. -/
def projPreds65 (state : ProjState65) : List ProjState65 :=
  let next := decodeProj65 state
  encodeProj65 (mirror65 next) :: stackCodes65 next ++
    (if checkStableProj65 next then cutCodes65 next else []) ++
    (if pinFloorCheck65 next then originWindowCodes65 1 next else [])

private theorem originWindow_complete65 {x prev next : Skeleton sixFive} {start : Fin 6} {lift : Nat}
    (rules : A x) (window : prev = proj3 x start) (origins : ProjOrigins65 lift prev next)
    (pinGround : lift ≠ 0 → ∀ q : Fin 6, q.val < 3 →
      (next 0 q = .P ↔ prev 0 q ≠ .empty) ∧ checkPinStock65 (fun z => prev z q) (fun z => next z q) = true) :
    encodeProj65 prev ∈ originWindowCodes65 lift (decodeProj65 (encodeProj65 next)) := by
  have col (q : Fin 6) (inside : q.val < 3) : packColumn65 (fun z => prev z q) ∈
      originCodes65 lift (fun z => decodeProj65 (encodeProj65 next) z q) := by
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · have eq : (fun z => prev z q) = (fun z => x z (turnCol q start.val)) := by
        funext z
        exact (congrFun (congrFun window z) q).trans (proj3_read65 x start z inside)
      rw [eq]
      exact admissible_code65 rules _
    · have readPrev : unpackColumn65 (packColumn65 (fun z => prev z q)) = (fun z => prev z q) :=
        funext (unpack_packColumn65 _)
      have readNext : (fun z => decodeProj65 (encodeProj65 next) z q) = (fun z => next z q) :=
        funext (fun z => decode_encodeProj65 _ z q inside)
      unfold originCodes65 at *
      rw [readPrev,readNext]
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,origins_column_complete65 origins inside⟩
      by_cases h : lift = 0
      · simp [h]
      · obtain ⟨ground,stock⟩ := pinGround h q inside
        apply Bool.or_eq_true_iff.mpr
        right
        refine Bool.and_eq_true_iff.mpr ⟨?_,stock⟩
        apply beq_iff_eq.mpr
        apply Bool.eq_iff_iff.mpr
        simpa only [beq_iff_eq,bne_iff_ne] using ground
  exact mem_combineCodes65 (col 0 (by decide)) (col 1 (by decide)) (col 2 (by decide))

private theorem stackCodes_complete65 {prev next : Skeleton sixFive} (edge : ProjStack65 prev next) :
    encodeProj65 prev ∈ stackCodes65 (decodeProj65 (encodeProj65 next)) := by
  have prefCode (q : Fin 6) (inside : q.val < 3) : packColumn65 (fun z => prev z q) ∈
      prefixCodes65 (fun z => decodeProj65 (encodeProj65 next) z q) := by
    obtain ⟨cut,bound,exactPrefix,crystals⟩ := edge.1 q
    apply List.mem_filterMap.mpr
    refine ⟨cut,List.mem_range.mpr (by change cut ≤ 5 at bound; omega),?_⟩
    have valid : checkPrefixColumn65 cut (fun z => decodeProj65 (encodeProj65 next) z q) = true := by
      apply List.all_eq_true.mpr
      intro z _
      change (decodeProj65 (encodeProj65 next) z q != .C || decide (z.val < cut)) = true
      rw [decode_encodeProj65 next z q inside]
      by_cases h : next z q = .C
      · simp [h,crystals z h]
      · simp [h]
    have eq : (fun z => if z.val < cut then decodeProj65 (encodeProj65 next) z q else .empty) = (fun z => prev z q) := by
      funext z
      rw [decode_encodeProj65 next z q inside,exactPrefix z]
    simp [valid,eq]
  refine List.mem_filter.mpr ⟨mem_combineCodes65 (prefCode 0 (by decide)) (prefCode 1 (by decide)) (prefCode 2 (by decide)),?_⟩
  apply List.all_eq_true.mpr
  intro z _
  by_cases row : 0 < z.val
  · simp only [row,ite_true]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro q _
      have inside : (⟨q.val,by change q.val < 6; omega⟩ : Fin 6).val < 3 := q.isLt
      rw [decode_encodeProj65 next z _ inside,decode_encodeProj65 next (lowerRow65 z) _ inside]
      by_cases pin : next z ⟨q.val,by change q.val < 6; omega⟩ = .P
      · have support := edge.2.1 z ⟨q.val,by change q.val < 6; omega⟩ row pin
        simp [pin,lowerRow65,support]
      · simp [pin]
    · rw [decode_encodeProj65 prev z 1 (by decide),decode_encodeProj65 next z 1 (by decide),
        decode_encodeProj65 next (lowerRow65 z) 1 (by decide),
        decode_encodeProj65 prev z 0 (by decide),decode_encodeProj65 next z 0 (by decide),
        decode_encodeProj65 prev z 2 (by decide),decode_encodeProj65 next z 2 (by decide)]
      by_cases empty : prev z 1 = .empty
      · by_cases normal : next z 1 = .N
        · rcases edge.2.2 z row empty normal with ground | l | r
          · simp [empty,normal,lowerRow65,ground]
          · simp [empty,normal,l.1,l.2]
          · simp [empty,normal,r.1,r.2]
        · simp [normal]
      · simp [empty]
  · simp [row]

private theorem rows_length_le65 {r : Role} {a b : Fin 5 → Role} (rel : Fin 5 → Fin 5 → Prop)
    (total : ∀ z, a z = r → ∃ w, b w = r ∧ rel z w)
    (injection : ∀ z t w, rel z w → rel t w → z = t) :
    (rowsOf65 r a).length ≤ (rowsOf65 r b).length := by
  classical
  let f (z : Fin 5) := if h : a z = r then Classical.choose (total z h) else 0
  have spec {z : Fin 5} (h : z ∈ rowsOf65 r a) : b (f z) = r ∧ rel z (f z) := by
    have atRole := beq_iff_eq.mp (List.mem_filter.mp h).2
    simpa only [f,dite_eq_left atRole] using Classical.choose_spec (total z atRole)
  have nodup : (rowsOf65 r a).Nodup := (List.nodup_finRange 5).filter _
  have mapped : ((rowsOf65 r a).map f).Nodup := List.pairwise_map.mpr (nodup.imp_of_mem fun hz ht ne eq =>
    ne (injection _ _ _ (spec hz).2 (eq ▸ (spec ht).2)))
  have sub : ((rowsOf65 r a).map f) ⊆ rowsOf65 r b := fun _ hw => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr (spec hz).1⟩
  simpa using mapped.length_le_of_subset sub

private theorem collapse_inventory65 (raw : Raw 6 Role) (q : Fin 6) {r : Role}
    (live : r ≠ .empty) (normal : r ≠ .C) :
    (rowsOf65 r (fun z => raw ⟨z.val,q⟩)).length =
      (rowsOf65 r (fun z => collapse sixFive .empty id raw 5 [] z q)).length := by
  let rel := fun (z w : Fin 5) => ((⟨w.val,q⟩ : Site 6),⟨z.val,q⟩) ∈ settlement raw 5 []
  apply Nat.le_antisymm
  · apply rows_length_le65 rel
    · intro z role
      obtain ⟨d,lands⟩ := settlement_noncrystal_origin raw 5 []
        ((occupied_iff raw 5 ⟨z.val,q⟩).mpr ⟨z.isLt,role ▸ live⟩) (role ▸ normal) (by simp)
      have cap := Nat.lt_of_le_of_lt (settlement_nonascending raw 5 [] lands) z.isLt
      have col := settlement_column raw 5 [] lands
      have eq : d = ⟨d.z,q⟩ := by cases d; exact Site.mk.injEq .. |>.mpr ⟨rfl,col⟩
      have pair : rel z ⟨d.z,cap⟩ := by
        change ((⟨d.z,q⟩ : Site 6),⟨z.val,q⟩) ∈ settlement raw 5 []
        rwa [eq] at lands
      have out := (collapse_read_origin sixFive raw 5 pair cap).2.trans role
      exact ⟨⟨d.z,cap⟩,by simpa only [Grid.raw,dite_eq_left cap] using out,pair⟩
    · intro z t w hz ht
      exact Fin.ext (congrArg Site.z (settlement_unique_origin raw 5 [] hz ht))
  · apply rows_length_le65 (fun w z => rel z w)
    · intro w role
      have present : (⟨w.val,q⟩ : Site 6) ∈ occupied (Grid.raw .empty (collapse sixFive .empty id raw 5)) 5 := by
        apply (occupied_iff _ _ _).mpr
        refine ⟨w.isLt,?_⟩
        simpa [Grid.raw,w.isLt,role] using live
      obtain ⟨s,lands⟩ := collapse_has_origin sixFive raw 5 present
      have cap := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 5 lands)).1
      have col := settlement_column raw 5 [] lands
      have eq : s = ⟨s.z,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨rfl,col.symm⟩
      have pair : rel ⟨s.z,cap⟩ w := by
        change ((⟨w.val,q⟩ : Site 6),⟨s.z,q⟩) ∈ settlement raw 5 []
        rwa [eq] at lands
      have out := (collapse_read_origin sixFive raw 5 pair w.isLt).2
      simp only [Grid.raw,dite_eq_left w.isLt] at out
      exact ⟨⟨s.z,cap⟩,out.symm.trans role,pair⟩
    · intro z t w hz ht
      exact Fin.ext (congrArg Site.z (settlement_unique_destination raw 5 [] hz ht))

private theorem pin_inventory65 (x : Skeleton sixFive) (q : Fin 6) :
    checkPinStock65 (fun z => x z q) (fun z => pin spatial x z q) = true := by
  have same (r : Role) (nonnil : r ≠ .empty) (normal : r ≠ .C) :
      rowsOf65 r (pinColumnFeed65 (fun z => x z q)) = rowsOf65 r (fun z => pinInput spatial x ⟨z.val,q⟩) := by
    apply List.filter_congr
    intro z _
    obtain ⟨z,fit⟩ := z
    cases z with
    | zero => cases h : x 0 q <;> simp [pinColumnFeed65,pinInput,Grid.raw,spatial,h]
    | succ z =>
      have room : z < 4 := by change z + 1 < 5 at fit; omega
      have old : z < 5 := by omega
      have reads : pinColumnFeed65 (fun z => x z q) ⟨z+1,fit⟩ = Grid.raw .empty x ⟨z,q⟩ := by
        simp [pinColumnFeed65,Grid.raw,old]
      change (pinColumnFeed65 (fun z => x z q) ⟨z+1,fit⟩ == r) = (_ == r)
      rw [reads]
      change (_ == r) = ((if z < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨z,q⟩)
        then Grid.raw .empty x ⟨z,q⟩ else .empty) == r)
      cases broken : (pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨z,q⟩)
      · simp [room]
      · obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp broken
        have crystal := fusionGroups_sites_crystal (Grid.raw .empty x) 5 (List.mem_filter.mp hg).1
          (List.contains_iff_mem.mp hit)
        have crystallized : (Role.C == r) = false := Bool.eq_false_iff.mpr (fun h => normal (beq_iff_eq.mp h).symm)
        have empty : (Role.empty == r) = false := Bool.eq_false_iff.mpr (fun h => nonnil (beq_iff_eq.mp h).symm)
        simp [crystal,crystallized,empty]
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply beq_iff_eq.mpr
  · rw [same .N (by decide) (by decide)]
    exact collapse_inventory65 _ q (by decide) (by decide)
  · rw [same .P (by decide) (by decide)]
    exact collapse_inventory65 _ q (by decide) (by decide)

private theorem pin_no_ground_crystal65 (x : Skeleton sixFive) (q : Fin 6) : pin spatial x 0 q ≠ .C := by
  intro crystal
  have live : pin spatial x 0 q ≠ .empty := by rw [crystal]; decide
  let input := pinInput spatial x
  change select .empty input (settlement input 5 []) ⟨0,q⟩ ≠ .empty at live
  obtain ⟨src,origin,read⟩ := select_origin .empty input (settlement input 5 []) live
  have value : input src = .C := read.symm.trans crystal
  have same := settlement_crystal_fixed input 5 [] origin value
  have zero : input ⟨0,q⟩ ≠ .C := by
    change (if Grid.raw .empty x ⟨0,q⟩ != Role.empty then Role.P else Role.empty) ≠ Role.C
    split <;> decide
  exact zero (same ▸ value)

private theorem filter_deleteChoices65 {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p ∈ deleteChoices65 xs := by
  induction xs with
  | nil => simp [deleteChoices65]
  | cons a xs ih =>
    simp only [deleteChoices65,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

private theorem mem_cutSites65 (z : Fin 5) (q : Fin 6) : (z,q) ∈ cutSites65 ↔ q.val < 3 := by
  simp only [cutSites65,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨_,a,_,same⟩
    exact (congrArg Fin.val same) ▸ a.isLt
  · intro h
    exact ⟨z,⟨q.val,h⟩,rfl,Fin.ext rfl⟩

private def projectionRelabel65 (start : Fin 6) : ColumnRelabel 6 where
  forward := fun q => turnCol (c := sixFive) q start.val
  backward := fun q => unturnCol (c := sixFive) q start.val
  left q := unturn_turn (c := sixFive) q start.val
  right q := turn_unturn (c := sixFive) q start.val
  adjacent := (by decide +kernel : ∀ (start a b : Fin 6),
    ringAdjacent (turnCol (c := sixFive) a start.val) (turnCol (c := sixFive) b start.val) = ringAdjacent a b) start

private theorem kept_window_iff65 (side : Side) {start : Fin 6}
    (kept : ∀ q : Fin 6, q.val < 3 → side.keeps (turnCol (c := sixFive) q start.val) = true) (q : Fin 6) :
    side.keeps (turnCol (c := sixFive) q start.val) = decide (q.val < 3) := by
  cases side
  · exact (by decide +kernel : ∀ start : Fin 6,
      (∀ q : Fin 6, q.val < 3 → Side.front.keeps (turnCol (c := sixFive) q start.val) = true) →
      ∀ q : Fin 6, Side.front.keeps (turnCol (c := sixFive) q start.val) = decide (q.val < 3)) start kept q
  · exact (by decide +kernel : ∀ start : Fin 6,
      (∀ q : Fin 6, q.val < 3 → Side.back.keeps (turnCol (c := sixFive) q start.val) = true) →
      ∀ q : Fin 6, Side.back.keeps (turnCol (c := sixFive) q start.val) = decide (q.val < 3)) start kept q

private theorem settled_crystal_source65 (input : Skeleton sixFive) (z : Fin 5) (q : Fin 6)
    (crystal : spatialF input z q = .C) : input z q = .C := by
  let raw := Grid.raw Role.empty input
  have live : select .empty raw (settlement raw 5 []) ⟨z.val,q⟩ ≠ .empty := by
    change spatialF input z q ≠ .empty
    rw [crystal]
    decide
  obtain ⟨src,pair,reads⟩ := select_origin .empty raw (settlement raw 5 []) live
  have role : raw src = .C := reads.symm.trans crystal
  have fixed := settlement_crystal_fixed raw 5 [] pair role
  have here : raw ⟨z.val,q⟩ = .C := fixed ▸ role
  simpa [raw,Grid.raw,z.isLt] using here

private theorem cut_replay_complete65 (x : Skeleton sixFive) (start : Fin 6) (side : Side)
    (kept : ∀ q : Fin 6, q.val < 3 → side.keeps (turnCol (c := sixFive) q start.val) = true) :
    checkCutReplay65 (proj3 x start) (proj3 (cut spatial x side) start) = true := by
  let raw := Grid.raw Role.empty x
  let input : Raw 6 Role := fun p => if side.keeps p.q then raw p else .empty
  let prepared := removeBroken input (fusionGroups raw 5)
  let shift := projectionRelabel65 start
  let feed : Skeleton sixFive := fun z q => prepared ⟨z.val,shift.forward q⟩
  let prev := proj3 x start
  let next := proj3 (cut spatial x side) start
  have actual : cut spatial x side = collapse sixFive .empty id prepared 5 :=
    collapse_spatial_prepared sixFive input 5 (fusionGroups raw 5)
  have aligned (p : Site 6) : prepared (shift.site p) = Grid.raw .empty feed p := by
    by_cases fit : p.z < 5
    · simp only [Grid.raw,dite_eq_left fit,feed,ColumnRelabel.site]
    · have none : input (shift.site p) = .empty := by simp [input,raw,Grid.raw,ColumnRelabel.site,fit]
      rcases removeBroken_eq_or_empty input (fusionGroups raw 5) (shift.site p) with same | gone
      · simpa [Grid.raw,fit] using same.trans none
      · simpa [Grid.raw,fit] using gone
  have result (z : Fin 5) (q : Fin 6) (hq : q.val < 3) : spatialF feed z q = next z q := by
    have step := collapse_relabel (c := sixFive) shift (Grid.raw .empty feed) prepared 5 aligned z q
    change collapse sixFive .empty id prepared 5 [] z (turnCol q start.val) = spatialF feed z q at step
    exact step.symm.trans ((congrFun (congrFun actual z) (turnCol q start.val)).symm.trans
      (proj3_read65 (cut spatial x side) start z hq).symm)
  have inputRead (z : Fin 5) (q : Fin 6) : input ⟨z.val,shift.forward q⟩ = prev z q := by
    change input ⟨z.val,turnCol (c := sixFive) q start.val⟩ = prev z q
    have keep := kept_window_iff65 side kept q
    by_cases hq : q.val < 3
    · have yes := kept q hq
      simp only [input,yes,ite_true,raw,Grid.raw,dite_eq_left z.isLt]
      exact (proj3_read65 x start z hq).symm
    · have no : side.keeps (turnCol (c := sixFive) q start.val) = false := keep.trans (decide_eq_false hq)
      simp only [input,no,Bool.false_eq_true,ite_false]
      exact (proj3_blank65 x start z q (by omega)).symm
  have unaffected (z : Fin 5) (q : Fin 6) (notC : prev z q ≠ .C) : feed z q = prev z q := by
    by_cases window : q.val < 3
    · unfold feed prepared
      rw [removeBroken_eq_of_not_member]
      · exact inputRead z q
      · intro g hg member
        have source : raw ⟨z.val,shift.forward q⟩ = .C := fusionGroups_sites_crystal raw 5 hg member
        exact notC ((proj3_read65 x start z window).trans (by simpa [raw,Grid.raw,z.isLt,shift,projectionRelabel65] using source))
    · have blank := proj3_blank65 x start z q (by omega)
      rcases removeBroken_eq_or_empty input (fusionGroups raw 5) (⟨z.val,shift.forward q⟩ : Site 6) with same | gone
      · exact same.trans (inputRead z q)
      · exact gone.trans blank.symm
  let deleted := (cutMaskSites65 prev next).filter fun (z,q) => feed z q == .empty
  have restored : maskedCutFeed65 prev deleted = feed := by
    funext z q
    unfold maskedCutFeed65
    by_cases out : (z,q) ∈ deleted
    · have material := beq_iff_eq.mp (List.mem_filter.mp out).2
      rw [ite_eq_left (List.contains_iff_mem.mpr out)]
      exact material.symm
    · have no : deleted.contains (z,q) = false := Bool.eq_false_iff.mpr (fun e => out (List.contains_iff_mem.mp e))
      rw [no]
      simp only [Bool.false_eq_true,ite_false]
      by_cases old : prev z q = .C
      · have hq : q.val < 3 := by
          apply Classical.byContradiction
          intro outside
          change proj3 x start z q = .C at old
          rw [proj3_blank65 x start z q (by omega)] at old
          cases old
        rcases removeBroken_eq_or_empty input (fusionGroups raw 5) (⟨z.val,shift.forward q⟩ : Site 6) with same | gone
        · exact (same.trans (inputRead z q)).symm
        · have notC : next z q ≠ .C := fun e => Role.noConfusion (gone.symm.trans
            (settled_crystal_source65 feed z q ((result z q hq).trans e)))
          exact (out (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(mem_cutSites65 z q).mpr hq,
            by simp [old,notC]⟩,by change (feed z q == .empty) = true; simp [show feed z q = .empty from gone]⟩)).elim
      · exact (unaffected z q old).symm
  change checkCutReplay65 prev next = true
  apply List.any_eq_true.mpr
  refine ⟨deleted,filter_deleteChoices65 _ _,?_⟩
  rw [restored]
  apply List.all_eq_true.mpr
  rintro ⟨z,q⟩ member
  exact beq_iff_eq.mpr (result z q ((mem_cutSites65 z q).mp member))

/-- Every formal reverse edge is covered by the Boolean search, including edges
    whose hidden columns are used by cut or pin. -/
theorem projPreds65_complete {prev next : Skeleton sixFive} (edge : ProjStep65 prev next) :
    encodeProj65 prev ∈ projPreds65 (encodeProj65 next) := by
  cases edge with
  | mirror half eq =>
    have decoded : decodeProj65 (encodeProj65 next) = next :=
      decode_encode_blank65 next (eq ▸ (half65_mirror half).2)
    have mirror : mirror65 next = prev := by rw [eq,mirror65_twice]
    simp [projPreds65,decoded,mirror]
  | cut x start side previous output kept rules stable origins =>
    have decoded : decodeProj65 (encodeProj65 next) = next :=
      decode_encode_blank65 next (output ▸ proj3_blank65 (cut spatial x side) start)
    have check : checkStableProj65 (decodeProj65 (encodeProj65 next)) = true := by
      rw [decoded]
      simp [checkStableProj65,show spatialF next = next from stable]
    have member0 := originWindow_complete65 rules previous origins (fun impossible => (impossible rfl).elim)
    have decPrev : decodeProj65 (encodeProj65 prev) = prev :=
      decode_encode_blank65 prev (previous ▸ proj3_blank65 x start)
    have member : encodeProj65 prev ∈ cutCodes65 (decodeProj65 (encodeProj65 next)) := by
      apply List.mem_filter.mpr
      refine ⟨member0,?_⟩
      rw [decPrev,decoded,previous,output]
      exact cut_replay_complete65 x start side kept
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (by simpa only [check,ite_true] using member)))
  | stack stack =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (stackCodes_complete65 stack)))
  | pin x start previous output rules floor origins =>
    have noC (q : Fin 6) (inside : q.val < 3) : decodeProj65 (encodeProj65 next) 0 q ≠ .C := by
      rw [decode_encodeProj65 next 0 q inside,output,proj3_read65 _ _ _ inside]
      exact pin_no_ground_crystal65 x _
    have check : pinFloorCheck65 (decodeProj65 (encodeProj65 next)) = true := by
      simp [pinFloorCheck65,noC 0 (by decide),noC 1 (by decide),noC 2 (by decide)]
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (by
        have stock (q : Fin 6) (inside : q.val < 3) :
            checkPinStock65 (fun z => prev z q) (fun z => next z q) = true := by
          have a : (fun z => prev z q) = (fun z => x z (turnCol q start.val)) := by
            funext z; rw [previous,proj3_read65 _ _ _ inside]
          have b : (fun z => next z q) = (fun z => pin spatial x z (turnCol q start.val)) := by
            funext z; rw [output,proj3_read65 _ _ _ inside]
          rw [a,b]
          exact pin_inventory65 x _
        simpa only [check,ite_true] using originWindow_complete65 rules previous origins
          (fun _ q inside => ⟨floor q inside,stock q inside⟩)))

private theorem peels_decoded65 (h : Skeleton sixFive) : peels65 (decodeProj65 (encodeProj65 h)) = peels65 h := by
  have raw (q : Fin 6) (inside : q.val < 3) :
      (fun z : Nat => Grid.raw .empty (decodeProj65 (encodeProj65 h)) ⟨z,q⟩) =
        (fun z : Nat => Grid.raw .empty h ⟨z,q⟩) := by
    funext z
    by_cases fit : z < 5
    · simp only [Grid.raw,dite_eq_left fit]
      exact decode_encodeProj65 h ⟨z,fit⟩ q inside
    · simp [Grid.raw,fit]
  unfold peels65 peelsLeft65 peelsRight65
  congr 1 <;> congr 1 <;> exact raw _ (by decide)

/-- A terminal test on packed states. The second disjunct includes crystal-free windows. -/
def checkProjTerminal65 (state : ProjState65) : Bool :=
  let h := decodeProj65 state
  peels65 h || (List.finRange 5).all fun z =>
    z == 0 || (List.finRange 3).all (fun q => h z ⟨q.val,by change q.val < 6; omega⟩ != .C)

/-- The terminal filter accepts every terminal of the formal graph. -/
theorem checkProjTerminal65_complete {h : Skeleton sixFive} (terminal : ProjTerminal65 h) :
    checkProjTerminal65 (encodeProj65 h) = true := by
  rcases terminal with peel | free | ground
  · simp [checkProjTerminal65,peels_decoded65,peel]
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro z _
    apply Bool.or_eq_true_iff.mpr
    exact Or.inr (List.all_eq_true.mpr fun q _ => by
      rw [decode_encodeProj65 h z _ q.isLt]
      simp [free])
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro z _
    apply Bool.or_eq_true_iff.mpr
    by_cases row : z = 0
    · exact Or.inl (by simp [row])
    · exact Or.inr (List.all_eq_true.mpr fun q _ => by
        rw [decode_encodeProj65 h z _ q.isLt]
        have noC : h z ⟨q.val,by change q.val < 6; omega⟩ ≠ .C := fun c => row (Fin.ext (ground z _ c))
        simp [noC])

private theorem treeContains65 (states : List ProjState65) (s : ProjState65) :
    (Std.TreeSet.ofList states).contains s = true ↔ s ∈ states := by
  simp

/-- Check reverse closure using one balanced membership index for the whole certificate. -/
def checkProjBarrier65 (states : List ProjState65) : Bool :=
  let index := Std.TreeSet.ofList states
  states.all fun state => !checkProjTerminal65 state && (projPreds65 state).all index.contains

private theorem barrier_table_of_fast65 {states : List ProjState65} (check : checkProjBarrier65 states = true) :
    checkProjBarrierTable65 states checkProjTerminal65 projPreds65 = true := by
  apply List.all_eq_true.mpr
  intro state member
  obtain ⟨terminal,closed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check state member)
  refine Bool.and_eq_true_iff.mpr ⟨terminal,List.all_eq_true.mpr ?_⟩
  intro predecessor edge
  exact List.contains_iff_mem.mpr ((treeContains65 states predecessor).mp (List.all_eq_true.mp closed predecessor edge))

/-- A successful finite certificate rules out a reverse path to any terminal. -/
theorem projBarrier65_of_check {h : Skeleton sixFive} {states : List ProjState65}
    (seed : encodeProj65 h ∈ states) (checked : checkProjBarrier65 states = true) : ProjBarrier65 h :=
  projBarrier65_of_checked_table encodeProj65 states checkProjTerminal65 projPreds65 seed
    (barrier_table_of_fast65 checked) (fun _ => checkProjTerminal65_complete) (fun step _ => projPreds65_complete step)

theorem not_projReachable65_of_barrier_check {h : Skeleton sixFive} {states : List ProjState65}
    (seed : encodeProj65 h ∈ states) (checked : checkProjBarrier65 states = true) : ¬ ProjReachable65 h :=
  (projBarrier65_of_check seed checked).blocks

theorem halfKeyResolved65_of_projBarrier {key : HalfKey65} (barrier : ProjBarrier65 (gridOfKey65 key)) :
    HalfKeyResolved65 key := Or.inr (Or.inr (Or.inr barrier.blocks))

/-- Share one closed barrier among any number of queried keys. -/
def checkProjBarrierKeys65 (states : List ProjState65) (keys : List HalfKey65) : Bool :=
  let index := Std.TreeSet.ofList states
  checkProjBarrier65 states && keys.all (fun key => index.contains (encodeProj65 (gridOfKey65 key)))

theorem projBarrier65_keys_of_check {states : List ProjState65} {keys : List HalfKey65}
    (checked : checkProjBarrierKeys65 states keys = true) :
    ∀ key ∈ keys, ¬ ProjReachable65 (gridOfKey65 key) ∧ HalfKeyResolved65 key := by
  intro key member
  obtain ⟨barrier,listed⟩ := Bool.and_eq_true_iff.mp checked
  have seed := (treeContains65 states (encodeProj65 (gridOfKey65 key))).mp (List.all_eq_true.mp listed key member)
  have proof := projBarrier65_of_check seed barrier
  exact ⟨proof.blocks,halfKeyResolved65_of_projBarrier proof⟩

private def projectionSmokeKeys65 : List HalfKey65 :=
  [([.C,.C,.empty,.empty,.empty],pilotMiddle65,[.empty,.empty,.empty,.empty,.empty]),
   ([.empty,.empty,.empty,.empty,.empty],pilotMiddle65,[.C,.C,.empty,.empty,.empty])]

private def projectionSmokeStates65 : List ProjState65 :=
  projectionSmokeKeys65.map (fun key => encodeProj65 (gridOfKey65 key))

private theorem projectionSmoke_checked65 : checkProjBarrierKeys65 projectionSmokeStates65 projectionSmokeKeys65 = true := by
  decide +kernel

private theorem projectionSmoke_resolved65 : ∀ key ∈ projectionSmokeKeys65,
    ¬ ProjReachable65 (gridOfKey65 key) ∧ HalfKeyResolved65 key :=
  projBarrier65_keys_of_check projectionSmoke_checked65

private def projectionPilotKey65 : HalfKey65 :=
  ([.N,.N,.N,.C,.empty],pilotMiddle65,[.P,.P,.P,.N,.C])

private def projectionPilotRelaxed65 : HalfKey65 :=
  ([.N,.N,.N,.C,.empty],[.C,.C,.N,.empty,.N],[.P,.P,.P,.N,.C])

private theorem projectionPilot_relaxed_edge65 :
    encodeProj65 (gridOfKey65 projectionPilotRelaxed65) ∈
      projPreds65 (encodeProj65 (gridOfKey65 projectionPilotKey65)) := by
  let h := decodeProj65 (encodeProj65 (gridOfKey65 projectionPilotKey65))
  let p := encodeProj65 (gridOfKey65 projectionPilotRelaxed65)
  have stable : checkStableProj65 h = true := by decide +kernel
  have rules : A (gridOfKey65 projectionPilotRelaxed65) := (admissibleCol65_iff_A _).mp (by decide +kernel)
  have col (q : Fin 6) (hq : q = 0 ∨ q = 1 ∨ q = 2) :
      packColumn65 (fun z => gridOfKey65 projectionPilotRelaxed65 z q) ∈ originCodes65 0 (fun z => h z q) := by
    refine List.mem_filter.mpr ⟨admissible_code65 rules q,?_⟩
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  have columns : p ∈ originWindowCodes65 0 h :=
    mem_combineCodes65 (col 0 (Or.inl rfl)) (col 1 (Or.inr (Or.inl rfl))) (col 2 (Or.inr (Or.inr rfl)))
  have replay : checkCutReplay65 (decodeProj65 p) h = true := by decide +kernel
  have member : p ∈ cutCodes65 h := List.mem_filter.mpr ⟨columns,replay⟩
  change p ∈ encodeProj65 (mirror65 h) :: stackCodes65 h ++
    (if checkStableProj65 h then cutCodes65 h else []) ++
    (if pinFloorCheck65 h then originWindowCodes65 1 h else [])
  rw [ite_eq_left stable]
  exact List.mem_append_left _ (List.mem_append_right _ member)

private theorem projectionPilot_terminal65 :
    checkProjTerminal65 (encodeProj65 (gridOfKey65 projectionPilotRelaxed65)) = true := by
  decide +kernel

end TMAM
