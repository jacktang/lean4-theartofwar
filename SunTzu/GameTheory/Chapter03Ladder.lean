import SunTzu.GameTheory.Extensive

/-!
# Chapter 3 on a genuine game tree

(a) The deterrence game of `Chapter03Games`, re-stated as an extensive-form
    `Tree` and solved by backward induction (`Tree.val`).
(b) A three-rung escalation ladder 謀 → 交 → 兵 (attack the plan, the
    alliances, the army): at each rung the aggressor may stop or press, and the
    defender may yield or hold.  Two defender types (weak / resolute) differ
    only in the payoff of the final battle.
-/
namespace SunTzu.GameTheory.Extensive

inductive Mv | peace | fight | yield | resist | stop | press | hold
  deriving DecidableEq

instance : Inhabited Mv := ⟨.peace⟩

/-! ## (a) Deterrence as a tree -/

def deterrence (r : Int) : Tree Mv :=
  .node .one [.peace, .fight] fun a =>
    match a with
    | .peace => .leaf 2 3
    | _ => .node .two [.yield, .resist] fun b =>
        match b with
        | .yield => .leaf 4 0
        | _ => .leaf (-1) r

theorem deterrence_wf (r : Int) : (deterrence r).WF := by
  refine ⟨by simp, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact ⟨by simp, fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> trivial⟩

/-- A credible threat (`0 < r`): backward induction gives peace, value `(2,3)`. -/
theorem deterrence_val_credible (r : Int) (h : 0 < r) : (deterrence r).val = (2, 3) := by
  simp [deterrence, Tree.val, pick, argmaxBy, Player.pay, h, Int.le_of_lt h]

/-- An empty threat (`r < 0`): the aggressor attacks and the defender yields. -/
theorem deterrence_val_empty (r : Int) (h : r < 0) : (deterrence r).val = (4, 0) := by
  have : ¬ (0:Int) ≤ r := by omega
  simp [deterrence, Tree.val, pick, argmaxBy, Player.pay, this]

/-- The subgame-perfect profile is the one found by backward induction. -/
theorem deterrence_bi_spe (r : Int) : (deterrence r).IsSPE (deterrence r).bi :=
  bi_isSPE _ (deterrence_wf r)

/-! ## (b) The escalation ladder -/

/-- Final battle after the defender holds at rung 3. -/
def battle (weak : Bool) : Tree Mv :=
  if weak then .leaf 6 (-12) else .leaf (-12) (-3)

/-- One rung: aggressor stops (paying `stopPay`) or presses; the defender then
yields (paying `yieldPay`) or holds and the game continues with `next`. -/
def rung (stopPay : Int × Int) (yieldPay : Int × Int) (next : Tree Mv) : Tree Mv :=
  .node .one [.stop, .press] fun a =>
    match a with
    | .stop => .leaf stopPay.1 stopPay.2
    | _ => .node .two [.yield, .hold] fun b =>
        match b with
        | .yield => .leaf yieldPay.1 yieldPay.2
        | _ => next

/-- Prize 10; pressing costs 1, 2, 4; yielding costs the defender 7, 8, 9. -/
def ladder (weak : Bool) : Tree Mv :=
  rung (0, 0) (9, -7) <|
  rung (-1, 0) (7, -8) <|
  rung (-3, 0) (3, -9) <|
  battle weak

/-- A weak defender caves at the first push; the aggressor wins cheaply. -/
theorem ladder_weak_val : (ladder true).val = (9, -7) := by decide

/-- A resolute defender is never attacked: the aggressor stops at rung 1. -/
theorem ladder_resolute_val : (ladder false).val = (0, 0) := by decide

theorem ladder_weak_path :
    (ladder true).bi [] = .press ∧ (ladder true).bi [.press] = .yield := by
  constructor <;> simp [ladder, rung, battle, Tree.bi, Tree.val, pick, argmaxBy, Player.pay]

theorem ladder_resolute_path : (ladder false).bi [] = .stop := by
  simp [ladder, rung, battle, Tree.bi, Tree.val, pick, argmaxBy, Player.pay]

/-- The aggressor's prize shrinks at every rung: the earlier the victory, the
better (上兵伐謀 — the cheapest win is the highest). -/
theorem prize_decreases : (9 : Int) > 7 ∧ (7 : Int) > 3 := by decide

theorem ladder_wf (weak : Bool) : (ladder weak).WF := by
  cases weak <;> simp [ladder, rung, battle, Tree.WF]

end SunTzu.GameTheory.Extensive
