import TMAM.ColorLift
import TMAM.Erasure
import TMAM.FourFiveSpecReplay00
import TMAM.FourFiveSpecReplay01
import TMAM.FourFiveSpecReplay02
import TMAM.FourFiveSpecReplay03
import TMAM.FourFiveSpecReplay04
import TMAM.FourFiveSpecReplay05
import TMAM.FourFiveSpecReplay06
import TMAM.FourFiveSpecReplay07
import TMAM.FourFiveSpecReplay07Last
import TMAM.FourFiveSpecReplay08
import TMAM.FourFiveSpecReplay08Last
import TMAM.FourFiveSpecReplay09
import TMAM.FourFiveSpecReplay09Last
import TMAM.FourFiveSpecReplay10
import TMAM.FourFiveSpecReplay10Last
import TMAM.FourFiveSpecReplay11
import TMAM.FourFiveSpecReplay11Last
import TMAM.FourFiveSpecSources
import TMAM.HalfFourFive
import TMAM.PinBoundFourFive
import TMAM.PrefixClosure
import TMAM.Solver4

/-! # 四象限五层特化求解的语义接口

半形、零针闭包和尾针上界沿用原有模型。有限 ROM 的展开与表项合法性
见 `FourFiveSpecTables`。`guarded_iff` 给出将压缩入口与物理搜索对接所需的条件。
`replayCases_checked` 汇总各批的内核复演，逐步物理等式由 `replayCertificate_iff` 给出。
-/

namespace TMAM
namespace FourFiveSpec

/-! ## Bounded decisions as data -/

/-- A `Bool` test with a soundness and a completeness proof for `P`. -/
structure Decision (α : Type) (P : α → Prop) where
  test : α → Bool
  sound : ∀ a, test a = true → P a
  complete : ∀ a, P a → test a = true

namespace Decision

variable {α : Type} {P Q : α → Prop}

theorem iff (d : Decision α P) (a : α) : d.test a = true ↔ P a :=
  ⟨d.sound a, d.complete a⟩

def decidable (d : Decision α P) (a : α) : Decidable (P a) :=
  if h : d.test a = true then Decidable.isTrue (d.sound a h)
  else Decidable.isFalse fun p => h (d.complete a p)

/-- Transport a decision along a pointwise equivalence of specifications. -/
def ofIff (d : Decision α P) (h : ∀ a, P a ↔ Q a) : Decision α Q where
  test := d.test
  sound := fun a hh => (h a).mp (d.sound a hh)
  complete := fun a q => d.complete a ((h a).mpr q)

end Decision

/-! ## The instance -/

/-- The instance parameters: four quadrants and a bounded height. -/
structure Model where
  H : Nat
  positive : 0 < H
  le5 : H ≤ 5

/-- The underlying configuration of an instance. -/
def Model.config (m : Model) : Config := FourConfig m.H m.positive

/-! ## 无晶体目标与两切向零针闭包 -/

/-- Crystal-free `4q ≤ 5l`: manufacture is exactly stability plus a nonempty grid.
Support's unconditional `crystal_free_spatialMake_iff` is used, so the height
bound only enters through the instance. -/
theorem crystalFree_iff {m : Model} (x : Skeleton (FourConfig m.H m.positive))
    (noCrystal : ∀ z q, x z q ≠ .C) :
    SpatialMake x ↔ Stable x ∧ NonemptyGrid spatial x :=
  crystal_free_spatialMake_iff x noCrystal

/-- Zero-pin route with crystals: the minimal start test decides the existence of
a zero-pin tail. Both directions are the tracked minimal-start characterisation. -/
theorem zeroPin_iff_minimalStart {m : Model} (T : Skeleton (FourConfig m.H m.positive))
    (accepted : A T) (crystal : ∃ z q, T z q = .C) :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r T 0) ↔
      (minimalStart T 0).isSome = true ∨ (minimalStart T 1).isSome = true :=
  zeroPin_iff_minimalStart_le5 T m.le5 accepted crystal

/-! ## 标准半形 -/

/-- Theory II, Theorems 1.2 and 2.2 at the instance: a standard half is makeable
exactly when it is stable and satisfies rule A. -/
theorem half_iff {m : Model} (T : Skeleton (FourConfig m.H m.positive))
    (half : StandardHalf T) : SpatialMake T ↔ Stable T ∧ A T :=
  four_half_make_iff_le5 rfl m.le5 T half

/-- The labelled form of `half_iff`, through erasure. -/
theorem half_labelled_iff {m : Model} (T : Shape (FourConfig m.H m.positive))
    (half : StandardHalf (erase T)) :
    Make T ↔ Stable (erase T) ∧ A (erase T) :=
  make_four_half_iff_le5 rfl m.le5 T half

/-! ## 高度有界逆向求解 -/

/-- `solveFour` is a sound and complete decision procedure for the instance. -/
def boundedDecision (m : Model) : Decision (Skeleton (FourConfig m.H m.positive)) SpatialMake where
  test := fun x => solveFour x
  sound := fun x h => solveFour_sound_le5 m.le5 x h
  complete := fun x made => solveFour_complete_le5 m.le5 x made

/-- The specification of `boundedDecision` in iff form. -/
theorem solveFour_iff {m : Model} (x : Skeleton (FourConfig m.H m.positive)) :
    solveFour x = true ↔ SpatialMake x :=
  (boundedDecision m).iff x

def decidableSpatialMake (m : Model) (x : Skeleton (FourConfig m.H m.positive)) :
    Decidable (SpatialMake x) :=
  (boundedDecision m).decidable x

def decidableMake (m : Model) (x : Shape (FourConfig m.H m.positive)) : Decidable (Make x) :=
  decidableMake_four_le5 m.le5 x

/-! ## 四层与五层尾针上界 -/

/-- The crystal-height budget `pinBoundFourFive` is exact at four layers. -/
def fastDecisionFour : Decision (Skeleton (FourConfig 4 (by decide))) SpatialMake where
  test := fun x => solveFourFast x
  sound := fun x h => solveFourFast_sound_le5 (by decide) x h
  complete := fun x made => (solveFourFast_iff_spatialMake_4l x).mpr made

/-- The crystal-height budget `pinBoundFourFive` is exact at five layers. -/
def fastDecisionFive : Decision (Skeleton (FourConfig 5 (by decide))) SpatialMake where
  test := fun x => solveFourFast x
  sound := fun x h => solveFourFast_sound_le5 (by decide) x h
  complete := fun x made => (solveFourFast_iff_spatialMake_5l x).mpr made

/-! ## Bridge lemmas

These transfer facts between the interfaces and the reusable model lemmas:
closure, first-order necessary conditions, erasure, halves, prefix and
symmetry. -/

/-- Bounded manufacture implies controllability. -/
theorem makes_K {m : Model} {x : Skeleton (FourConfig m.H m.positive)}
    (made : SpatialMake x) : K x :=
  four_closure_K rfl x made

/-- Bounded manufacture of a labelled shape implies controllability of its skeleton. -/
theorem labelled_makes_K {m : Model} {x : Shape (FourConfig m.H m.positive)}
    (made : Make x) : K (erase x) :=
  make_four_K rfl x made

/-- Controllability gives stability. -/
theorem makes_stable {m : Model} {x : Skeleton (FourConfig m.H m.positive)}
    (made : SpatialMake x) : Stable x :=
  controllable_stable x (makes_K made)

/-- Bounded manufacture satisfies rule A. -/
theorem makes_A {m : Model} {x : Skeleton (FourConfig m.H m.positive)}
    (made : SpatialMake x) : A x :=
  spatialMake_implies_A x made

/-- Erasure of a labelled target is the skeleton the interfaces reason about. -/
theorem make_iff_erase {c : Config} (x : Shape c) : Make x ↔ SpatialMake (erase x) :=
  make_iff_spatialMake x

/-- The labelled target is solvable exactly when its skeleton solves. -/
theorem solvable_iff_make {m : Model} (x : Shape (FourConfig m.H m.positive)) :
    solveFour (erase x) = true ↔ Make x :=
  ((boundedDecision m).iff (erase x)).trans (make_iff_spatialMake x).symm

/-- A preserving-crystal column prefix keeps rule A. -/
theorem prefix_A {c : Config} {D T : Skeleton c} (accepted : A T)
    (pref : ColumnPrefix D T) : A D :=
  columnPrefix_preserves_A accepted pref

/-- Every tail step preserves manufacture. -/
theorem tail_makes {m : Model} {r x : Skeleton (FourConfig m.H m.positive)} {n : Nat}
    (made : SpatialMake r) (tail : TailForm r x n) : SpatialMake x :=
  tailForm_preserves_spatialMake rfl made tail

/-- Horizontal mirror symmetry of the instance. -/
theorem mirror_makes {H : Nat} {positive : 0 < H} {x : Skeleton (FourConfig H positive)}
    (made : SpatialMake x) : SpatialMake (mirror4 x) :=
  spatialMake_mirror4 x made

private theorem rotate_makes {c : Config} {x : Skeleton c}
    (made : SpatialMake x) (turns : Nat) : SpatialMake (rotate x turns) := by
  apply MakeWith.unary (.rotate turns) made
  obtain ⟨z, q, present⟩ := made_nonempty made
  refine ⟨z, turnCol q turns, ?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]

abbrev FiveGrid := Skeleton (FourConfig 5 (by decide))

/-- 每个 C4 旋转代表与原目标可制作性一致。 -/
theorem rotate_iff {x : FiveGrid} (turns : Fin 4) :
    SpatialMake (rotate x turns.val) ↔ SpatialMake x := by
  refine ⟨fun made => ?_, fun made => rotate_makes made turns.val⟩
  have back := rotate_makes made (4 - turns.val % 4)
  rwa [rotate_cancel] at back

/-- 零针证书及一、两针的正向重复使用同一个尾部关系。 -/
def Route (target : FiveGrid) (pins : Nat) : Prop :=
  ∃ root, RootFamily root ∧ SpatialMake root ∧ TailForm root target pins

/-- 制作可达的前态出现在精确逆像表中，当且仅当物理顶针到达该目标。 -/
theorem pin_predecessor_iff {source pushed : FiveGrid} (built : SpatialMake source) :
    source ∈ pinPreds pushed ↔ pin spatial source = pushed :=
  ⟨fun found => (mem_pinPreds_sound found).2, mem_pinPreds_complete built⟩

theorem route_step {source pushed target : FiveGrid} {pins : Nat}
    (prior : Route source pins) (image : pin spatial source = pushed)
    (append : StackAppend pushed target) : Route target (pins + 1) := by
  obtain ⟨root, family, built, tail⟩ := prior
  exact ⟨root, family, built, .step tail (by rwa [image])⟩

theorem routes_iff (target : FiveGrid) :
    SpatialMake target ↔ Route target 0 ∨ Route target 1 ∨ Route target 2 := by
  constructor
  · intro made
    obtain ⟨root, k, family, built, tail, bounded⟩ := four_5l_tail_pin_le_two target made
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact Or.inl ⟨root, family, built, tail⟩
    · exact Or.inr (Or.inl ⟨root, family, built, tail⟩)
    · exact Or.inr (Or.inr ⟨root, family, built, tail⟩)
  · rintro (⟨_, _, built, tail⟩ | ⟨_, _, built, tail⟩ | ⟨_, _, built, tail⟩) <;>
      exact tailForm_preserves_spatialMake rfl built tail

/-- 守卫必须覆盖所有既无零针解又无单针解的双针目标。 -/
theorem guarded_iff (target : FiveGrid) (guard : Bool)
    (covers : Route target 2 → ¬ Route target 0 → ¬ Route target 1 → guard = true)
    (onlyDouble : guard = true → ¬ Route target 1) :
    SpatialMake target ↔ Route target 0 ∨ (if guard then Route target 2 else Route target 1) := by
  rw [routes_iff]
  cases eq : guard
  · change (Route target 0 ∨ Route target 1 ∨ Route target 2) ↔
        (Route target 0 ∨ Route target 1)
    constructor
    · rintro (zero | one | two)
      · exact Or.inl zero
      · exact Or.inr one
      · by_cases zero : Route target 0
        · exact Or.inl zero
        by_cases one : Route target 1
        · exact Or.inr one
        · exact False.elim (Bool.false_ne_true (eq.symm.trans (covers two zero one)))
    · rintro (zero | one)
      · exact Or.inl zero
      · exact Or.inr (Or.inl one)
  · change (Route target 0 ∨ Route target 1 ∨ Route target 2) ↔
        (Route target 0 ∨ Route target 2)
    constructor
    · rintro (zero | one | two)
      · exact Or.inl zero
      · exact False.elim (onlyDouble eq one)
      · exact Or.inr two
    · rintro (zero | two)
      · exact Or.inl zero
      · exact Or.inr (Or.inr two)

/-! ## 双针证书物理复演 -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem replayCases_count : replayBatches.map List.length = List.replicate 12 24 ∧
    replayBatches.flatten.length = 288 ∧
    (replayBatches.flatten.map ReplayCase.target).Nodup := by
  decide +kernel

private theorem replayBatch_join {batch : List ReplayCase}
    (first : (batch.take 12).all ReplayCase.check = true)
    (last : (batch.drop 12).all ReplayCase.check = true) :
    batch.all ReplayCase.check = true := by
  rw [← List.take_append_drop 12 batch, List.all_append, first, last]
  rfl

/-- 每份归档证书均通过交换、三段 Stack 追加与两次 Pin 的物理等式检查。 -/
theorem replayCases_checked {c : ReplayCase} (mem : c ∈ replayBatches.flatten) :
    c.check = true := by
  obtain ⟨batch, batchMem, caseMem⟩ := List.mem_flatten.mp mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp batchMem
  have bounded : i < 12 := hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  apply List.all_eq_true.mp _ c caseMem
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replayBatch00_checked
  · exact replayBatch01_checked
  · exact replayBatch02_checked
  · exact replayBatch03_checked
  · exact replayBatch04_checked
  · exact replayBatch05_checked
  · exact replayBatch06_checked
  · exact replayBatch_join replayBatch07_first_checked replayBatch07_last_checked
  · exact replayBatch_join replayBatch08_first_checked replayBatch08_last_checked
  · exact replayBatch_join replayBatch09_first_checked replayBatch09_last_checked
  · exact replayBatch_join replayBatch10_first_checked replayBatch10_last_checked
  · exact replayBatch_join replayBatch11_first_checked replayBatch11_last_checked

end FourFiveSpec
end TMAM
