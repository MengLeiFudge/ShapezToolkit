import TMAM.SixFiveHalfBridge

namespace TMAM

/-- Two suspended ordinary cells, at rows two and four. -/
def pilotMiddle65 : List Role := [.empty,.empty,.N,.empty,.N]

private def readRole65 : Char → Option Role
  | '.' => some .empty
  | 'N' => some .N
  | 'P' => some .P
  | 'C' => some .C
  | _ => none

private def readWord65 (word : List Char) : Option (List Role) :=
  if word.length = 5 then word.mapM readRole65 else none

private def readHeight65 (ch : Char) : Option Nat :=
  if '0' ≤ ch && ch ≤ '5' then some (ch.toNat - '0'.toNat) else none

private def readBaseHint65 : List Char → Option HalfBaseHint65
  | ['p'] => some .peel
  | 'r' :: cols => do
    let l ← readWord65 (cols.take 5)
    let m ← readWord65 ((cols.drop 5).take 5)
    let r ← readWord65 (cols.drop 10)
    pure (.release l m r)
  | _ => none

private def readAppendPrep65 : List Char → Option HalfAppendHint65
  | ['x'] => some .crossSeam
  | chars => return .base (← readBaseHint65 chars)

/-- Replay format: `p`, `r` and three words, `a` and seven heights and a preparation,
    or `i`, its drop bit and a base hint. `m` reflects the target before replay. -/
def decodeHalfHint65 : List Char → Option HalfConstructHint65
  | 'a' :: l :: m :: r :: ls :: rs :: le :: re :: prep => do
    pure (.append (← readHeight65 l) (← readHeight65 m) (← readHeight65 r)
      (← readHeight65 ls) (← readHeight65 rs) (← readHeight65 le) (← readHeight65 re)
      (← readAppendPrep65 prep))
  | 'i' :: dropped :: base => do
    let shift ← if dropped == '0' then some false else if dropped == '1' then some true else none
    pure (.onePin shift (← readBaseHint65 base))
  | chars => return .base (← readBaseHint65 chars)

/-- A packet stores the two flank words and a replay hint. The middle is shared by the batch. -/
def decodeHalfPacket65 (middle : List Role) (packet : String) : Option (HalfKey65 × Bool × HalfConstructHint65) := do
  let chars := packet.toList
  let l ← readWord65 (chars.take 5)
  let r ← readWord65 ((chars.drop 5).take 5)
  let (mirrored,body) := match chars.drop 10 with
    | 'm' :: rest => (true,rest)
    | rest => (false,rest)
  let hint ← decodeHalfHint65 body
  pure ((l,middle,r),mirrored,hint)

private def packetTarget65 (key : HalfKey65) (mirrored : Bool) : Skeleton sixFive :=
  if mirrored then mirror65 (gridOfKey65 key) else gridOfKey65 key

/-- Pull out a packet's key separately so consumers can use their own coverage index. -/
def halfPacketKey65 (middle : List Role) (packet : String) : Option HalfKey65 :=
  (decodeHalfPacket65 middle packet).map Prod.fst

def checkHalfPacket65 (middle : List Role) (packet : String) : Bool :=
  match decodeHalfPacket65 middle packet with
  | none => false
  | some (key,mirrored,hint) => checkHalfConstructHint65 (packetTarget65 key mirrored) hint

theorem halfCert65_of_packet {middle : List Role} {packet : String} {key : HalfKey65}
    (decoded : halfPacketKey65 middle packet = some key) (checked : checkHalfPacket65 middle packet = true) :
    Nonempty (HalfCert65 (gridOfKey65 key)) := by
  unfold halfPacketKey65 at decoded
  unfold checkHalfPacket65 at checked
  cases h : decodeHalfPacket65 middle packet with
  | none => simp [h] at decoded
  | some item =>
    obtain ⟨key',mirrored,hint⟩ := item
    simp only [h,Option.map_some,Option.some.injEq] at decoded
    subst key'
    rw [h] at checked
    cases mirrored
    · exact ⟨.construct hint checked⟩
    · exact ⟨.constructMirror hint checked⟩

/-- The costly check is done on chunks. Joining sound chunks needs only list membership. -/
def checkHalfPacketBatch65 (middle : List Role) (packets : List String) : Bool :=
  packets.all (checkHalfPacket65 middle)

theorem halfCert65_of_packet_batch {middle : List Role} {packets : List String} {key : HalfKey65}
    (checked : checkHalfPacketBatch65 middle packets = true)
    (listed : key ∈ packets.filterMap (halfPacketKey65 middle)) : Nonempty (HalfCert65 (gridOfKey65 key)) := by
  obtain ⟨packet,present,decoded⟩ := List.mem_filterMap.mp listed
  exact halfCert65_of_packet decoded (List.all_eq_true.mp checked packet present)

/-- Check disjointness from terminals and closure under the supplied finite predecessor relation. -/
def checkProjBarrierTable65 (states : List Nat) (terminal : Nat → Bool) (predecessors : Nat → List Nat) : Bool :=
  states.all fun state => !terminal state && (predecessors state).all states.contains

/-- An external enumeration is usable once every Lean reverse edge is represented by its predecessor table. -/
theorem projBarrier65_of_checked_table {h : Skeleton sixFive}
    (encode : Skeleton sixFive → Nat) (states : List Nat) (terminal : Nat → Bool) (predecessors : Nat → List Nat)
    (seed : encode h ∈ states) (checked : checkProjBarrierTable65 states terminal predecessors = true)
    (terminalSound : ∀ v, ProjTerminal65 v → terminal (encode v) = true)
    (edges : ∀ {prev next}, ProjStep65 prev next → encode next ∈ states →
      encode prev ∈ predecessors (encode next)) : ProjBarrier65 h := by
  refine projBarrier65_of_reverse_closed (fun v => encode v ∈ states) seed ?_ ?_
  · intro v inside final
    have reject := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked (encode v) inside)).1
    simp [terminalSound v final] at reject
  · intro prev next edge inside
    have closed := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked (encode next) inside)).2
    exact List.contains_iff_mem.mp (List.all_eq_true.mp closed (encode prev) (edges edge inside))

local macro "pilotDecider%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfDecider 0 |>.str "TMAM") name.getId.toString)

local macro "pilotBridge%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfBridge 0 |>.str "TMAM") name.getId.toString)

local macro "pilotExact%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateExact 0 |>.str "TMAM") name.getId.toString)

private def wordsAdmissible65 (key : HalfKey65) : Bool :=
  admissibleCol65 key.1 && admissibleCol65 key.2.1 && admissibleCol65 key.2.2

private theorem wordsOK_of_test65 {key : HalfKey65} (hit : wordsAdmissible65 key = true) :
    (pilotExact% WordsOK65) key := by
  obtain ⟨lm,r⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp lm
  exact ⟨(mem_admissibleColumns65 _).mpr l,(mem_admissibleColumns65 _).mpr m,(mem_admissibleColumns65 _).mpr r⟩

/-- Stability check on the three column summaries, with no settlement evaluation. -/
def checkHalfWordsStable65 (key : HalfKey65) : Bool :=
  wordsAdmissible65 key && (pilotExact% interfaceSummaries65) key

theorem stable_of_checkHalfWordsStable65 {key : HalfKey65} (hit : checkHalfWordsStable65 key = true) :
    Stable (gridOfKey65 key) := by
  obtain ⟨words,checked⟩ := Bool.and_eq_true_iff.mp hit
  have ok := wordsOK_of_test65 words
  exact (triple65_stable_iff_links ok).mpr (((pilotExact% interfaceSummaries65_iff) ok).mp checked)

private def trimWord65 (word : List Role) : List Role := word.take 4 ++ [.empty]

private def pilotPrefixKey65 (key : HalfKey65) : HalfKey65 :=
  (key.1,trimWord65 key.2.1,trimWord65 key.2.2)

private def pilotCuts65 : Fin 6 → Nat := (pilotDecider% cutVector65) 5 4 4

private theorem pilotScaffold_prefix65 (key : HalfKey65) :
    let pref := prefixGrid (gridOfKey65 key) pilotCuts65
    scaffold65 pref ((pilotDecider% ordinaryPillar65) 0) ((pilotDecider% ordinaryPillar65) 0) = pref := by
  funext z q
  rcases (pilotDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def pilotAppendHint65 : HalfConstructHint65 := .append 5 4 4 0 0 0 0 (.base .peel)

private def pilotBand65 : Raw 6 Role := fun p =>
  if p.z = 4 ∧ (p.q = 1 ∨ p.q = 2) then .N else .empty

private theorem pilotBand_groups65 : adhesionGroups pilotBand65 5 = [[⟨4,1⟩,⟨4,2⟩]] := by
  decide +kernel

private def checkPilotBand65 (h : Skeleton sixFive) : Bool :=
  h 4 1 == .N && h 4 2 == .N && h 3 2 != .empty

private theorem pilotFinish_of_band65 (key : HalfKey65)
    (heights : (pilotDecider% prefixHeightsCheck65) (gridOfKey65 key) pilotCuts65 = true)
    (band : checkPilotBand65 (gridOfKey65 key) = true) :
    (pilotDecider% appendFinish65) (gridOfKey65 key) pilotCuts65 0 0 0 0 = true := by
  let h := gridOfKey65 key
  let pref := prefixGrid h pilotCuts65
  let blank := (pilotDecider% ordinaryPillar65) 0
  obtain ⟨tops,foot⟩ := Bool.and_eq_true_iff.mp band
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp tops
  have leftNN : h 4 1 = .N := beq_iff_eq.mp first
  have rightNN : h 4 2 = .N := beq_iff_eq.mp second
  have equal : scaffold65 h blank blank = h := by
    funext z q
    rcases (pilotDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have sameCuts : (pilotDecider% scaffoldCuts65) pilotCuts65 0 0 = pilotCuts65 := by
    funext q
    rcases (pilotDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have delta : deltaRaw pref h = pilotBand65 := by
    funext p
    obtain ⟨z,q⟩ := p
    by_cases inside : z < 5
    · rcases (pilotDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
      · have height : pilotCuts65 0 = 5 := rfl
        simp [deltaRaw,Grid.raw,inside,pref,prefixGrid,height,pilotBand65]
      · by_cases below : z < 4
        · have height : pilotCuts65 1 = 4 := rfl
          simp [deltaRaw,Grid.raw,inside,pref,prefixGrid,height,pilotBand65,below,show z ≠ 4 by omega]
        · have top : z = 4 := by omega
          subst z
          change h 4 1 = .N
          exact leftNN
      · by_cases below : z < 4
        · have height : pilotCuts65 2 = 4 := rfl
          simp [deltaRaw,Grid.raw,inside,pref,prefixGrid,height,pilotBand65,below,show z ≠ 4 by omega]
        · have top : z = 4 := by omega
          subst z
          change h 4 2 = .N
          exact rightNN
      · simp [deltaRaw,Grid.raw,inside,show h ⟨z,inside⟩ 3 = .empty from rfl,pilotBand65]
      · simp [deltaRaw,Grid.raw,inside,show h ⟨z,inside⟩ 4 = .empty from rfl,pilotBand65]
      · simp [deltaRaw,Grid.raw,inside,show h ⟨z,inside⟩ 5 = .empty from rfl,pilotBand65]
    · simp [deltaRaw,Grid.raw,inside,pilotBand65,show z ≠ 4 by omega]
  have adds : additionsSupported pref h = true := by
    rw [additionsSupported,delta,pilotBand_groups65]
    apply List.all_eq_true.mpr
    intro group member
    have eq := List.mem_singleton.mp member
    subst group
    exact List.any_eq_true.mpr ⟨⟨4,2⟩,by simp,by simpa [Grid.raw] using foot⟩
  change (0 ≤ 0 && 0 ≤ 0 && (pilotDecider% prefixHeightsCheck65) (scaffold65 h blank blank)
    ((pilotDecider% scaffoldCuts65) pilotCuts65 0 0) && additionsSupported (scaffold65 pref blank blank)
      (scaffold65 h blank blank)) = true
  rw [equal,sameCuts,pilotScaffold_prefix65 key,heights,adds]
  rfl

/-- Common top-strip append with both helpers empty. Stability is checked on column summaries. -/
def checkPilotAppend65 (key : HalfKey65) : Bool :=
  let h := gridOfKey65 key
  let pref := prefixGrid h pilotCuts65
  ((pilotDecider% halfRules65) h && checkHalfWordsStable65 key) &&
    (sameGrid pref (gridOfKey65 (pilotPrefixKey65 key)) && checkHalfWordsStable65 (pilotPrefixKey65 key)) &&
    ((pilotDecider% prefixHeightsCheck65) h pilotCuts65 && (hasMaterial pref && !sameGrid pref h)) &&
    (((pilotDecider% halfRules65) pref && peels65 pref) &&
      checkPilotBand65 h)

theorem halfCert65_of_checkPilotAppend65 {key : HalfKey65} (hit : checkPilotAppend65 key = true) :
    Nonempty (HalfCert65 (gridOfKey65 key)) := by
  obtain ⟨checks,finish⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨checks,prefixChecks⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨target,prefFixed⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨rules,steady⟩ := Bool.and_eq_true_iff.mp target
  obtain ⟨eq,prefFixed⟩ := Bool.and_eq_true_iff.mp prefFixed
  obtain ⟨heights,live⟩ := Bool.and_eq_true_iff.mp prefixChecks
  obtain ⟨prep,done⟩ := Bool.and_eq_true_iff.mp finish
  obtain ⟨prefA,peels⟩ := Bool.and_eq_true_iff.mp prep
  have prefStable : Stable (prefixGrid (gridOfKey65 key) pilotCuts65) :=
    (sameGrid_iff _ _).mp eq ▸ stable_of_checkHalfWordsStable65 prefFixed
  have prefCheck := ((pilotDecider% halfStable65_iff) _).mpr prefStable
  have onScaffold := ((pilotDecider% halfStable65_iff) _).mpr ((pilotScaffold_prefix65 key).symm ▸ prefStable)
  refine ⟨.construct pilotAppendHint65 (Bool.and_eq_true_iff.mpr ⟨?_,?_⟩)⟩
  · exact Bool.and_eq_true_iff.mpr ⟨rules,((pilotDecider% halfStable65_iff) _).mpr (stable_of_checkHalfWordsStable65 steady)⟩
  · have base : (pilotBridge% checkBaseHint65) (prefixGrid (gridOfKey65 key) pilotCuts65) .peel = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp live).1,prefA⟩,prefCheck⟩,peels⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,heights⟩,live⟩,onScaffold⟩,base⟩,
      pilotFinish_of_band65 key heights done⟩

local macro "pilotCount%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)

private def checkPilotOrientation65 (key : HalfKey65) : Bool :=
  key.2.1 == pilotMiddle65 && (pilotCount% only65) pilotMiddle65 key.1 2 4 &&
    (pilotCount% only65) pilotMiddle65 key.2.2 4 2

private theorem pilot_member_of_checks65 {key : HalfKey65}
    (oriented : checkPilotOrientation65 key = true) (fixed : checkHalfWordsStable65 key = true) :
    key ∈ interfaceCandidates65 := by
  obtain ⟨midLeft,r⟩ := Bool.and_eq_true_iff.mp oriented
  obtain ⟨mid,l⟩ := Bool.and_eq_true_iff.mp midLeft
  have ⟨left,middle,right⟩ := wordsOK_of_test65 (Bool.and_eq_true_iff.mp fixed).1
  have same := beq_iff_eq.mp mid
  exact (halfKeyCoverage65_exact_domain.2.2 _ _ _).mpr
    ⟨left,middle,right,⟨2,4,same.symm ▸ (by decide : (pilotCount% gaps65) pilotMiddle65 = [2,4]),
      same.symm ▸ l,same.symm ▸ r⟩,stable_of_checkHalfWordsStable65 fixed⟩

private def pilotReleasePackets65 : List String :=
  ["NNN..PPPNCrNNN.C..N.NPPPNC", "NNN..PPPPCr.NNN....NNPPPPC"]

private def pilotReleaseKeys65 := pilotReleasePackets65.filterMap (halfPacketKey65 pilotMiddle65)

private theorem pilotRelease_checked65 : checkHalfPacketBatch65 pilotMiddle65 pilotReleasePackets65 = true := by
  decide +kernel

theorem pilotRelease_certs65 : ∀ key ∈ pilotReleaseKeys65, Nonempty (HalfCert65 (gridOfKey65 key)) :=
  fun _ listed => halfCert65_of_packet_batch pilotRelease_checked65 listed

private def pilotAppendKeys65 (packets : List String) : List HalfKey65 :=
  packets.filterMap fun packet =>
    halfPacketKey65 pilotMiddle65 (packet ++ "a5440000p")

private def pilotAppendSample65 : List String :=
  let rights := ["NNPNN", "NNPPN", "NPPNN", "NPPPN", "NCPNN", "NCPPN", "PNPNN", "PNPPN", "PPPNN",
    "PPPPN", "PPPCN", "PCPNN", "PCPPN", "CNPNN", "CNPPN", "CPPNN", "CPPPN", "CCPNN", "CCPPN"]
  (["NNN..", "NNNN."].flatMap fun left => rights.map (left ++ ·)) ++
    (rights.take 10).map ("NNNNP" ++ ·)

private theorem pilotAppendSample_checked65 :
    ((pilotAppendKeys65 pilotAppendSample65).all checkPilotAppend65) = true := by
  decide +kernel

theorem pilotAppendSample_certs65 : ∀ key ∈ pilotAppendKeys65 pilotAppendSample65,
    Nonempty (HalfCert65 (gridOfKey65 key)) :=
  fun key member => halfCert65_of_checkPilotAppend65 (List.all_eq_true.mp pilotAppendSample_checked65 key member)

/-- The pilot batch contains distinct normalized keys validated by the kernel. -/
def pilotCertifiedKeys65 : List HalfKey65 := pilotAppendKeys65 pilotAppendSample65 ++ pilotReleaseKeys65

theorem pilotCertifiedKeys65_length : pilotCertifiedKeys65.length = 50 ∧ pilotCertifiedKeys65.Nodup := by
  decide +kernel

private theorem pilotCertified_oriented65 : pilotCertifiedKeys65.all checkPilotOrientation65 = true := by
  decide +kernel

private theorem pilotRelease_stable65 : pilotReleaseKeys65.all checkHalfWordsStable65 = true := by
  decide +kernel

theorem pilotCertifiedKeys65_sound (key : HalfKey65) (mem : key ∈ pilotCertifiedKeys65) :
    key ∈ interfaceCandidates65 ∧ Nonempty (HalfCert65 (gridOfKey65 key)) := by
  have oriented := List.all_eq_true.mp pilotCertified_oriented65 key mem
  rcases List.mem_append.mp mem with appended | released
  · have append := List.all_eq_true.mp pilotAppendSample_checked65 key appended
    have fixed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp append).1).1).1).2
    exact ⟨pilot_member_of_checks65 oriented fixed,halfCert65_of_checkPilotAppend65 append⟩
  · exact ⟨pilot_member_of_checks65 oriented (List.all_eq_true.mp pilotRelease_stable65 key released),
      pilotRelease_certs65 key released⟩

end TMAM
