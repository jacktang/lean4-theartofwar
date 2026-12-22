namespace SunTzu.Chapter02

/-!
# Chapter 2 — 作戰 (Waging War)

Source: 兵貴勝，不貴久 … 久暴師則國用不足 … 故兵聞拙速，未睹巧之久也。

Question: how do cost, duration and resource consumption affect success?

Model: an operation lasting `t` periods costs `c` per period. Part 1 proves what
a fixed budget and fixed benefit imply (the claim holds). Part 2 shows the
claim "shorter is better" fails once the benefit grows with duration, and
gives the exact condition for extending. Part 3 shows that cost comparisons
mislead when upfront investment and success probability differ.

Scope: integer arithmetic, constant per-period cost, hand-picked numbers.
-/

/-! ## 1. Fixed budget, fixed benefit: shorter is better -/

/-- The operation fits the budget when `t` periods at cost `c` do not exceed it. -/
def WithinBudget (budget c t : Nat) : Prop :=
  c * t ≤ budget

/-- The longest affordable operation lasts `budget / c` periods. -/
theorem max_duration (budget c t : Nat) (hc : 0 < c) :
    WithinBudget budget c t ↔ t ≤ budget / c := by
  unfold WithinBudget
  rw [Nat.le_div_iff_mul_le hc, Nat.mul_comm]

/-- 久暴師則國用不足: an operation longer than the budget allows exhausts it. -/
theorem prolonged_campaign_exhausts_budget (budget c t : Nat) (hc : 0 < c)
    (h : budget / c < t) : ¬ WithinBudget budget c t := by
  intro hw
  have := (max_duration budget c t hc).1 hw
  omega

/-- Net utility of a fixed benefit `B` after `t` periods at cost `c`. -/
def net (B c : Int) (t : Nat) : Int :=
  B - c * (t : Int)

/-- If the benefit is fixed and costs accumulate, extending an operation
never raises net utility. -/
theorem net_antitone (B c : Int) (hc : 0 ≤ c) {t1 t2 : Nat} (h : t1 ≤ t2) :
    net B c t2 ≤ net B c t1 := by
  have h' : (t1 : Int) ≤ (t2 : Int) := Int.ofNat_le.mpr h
  have := Int.mul_le_mul_of_nonneg_left h' hc
  unfold net
  omega

/-- Conditional result: with a fixed benefit, the shortest operation maximises
net utility. -/
theorem shortest_is_best_when_benefit_fixed (B c : Int) (hc : 0 ≤ c)
    (tmin : Nat) : ∀ t, tmin ≤ t → net B c t ≤ net B c tmin :=
  fun _ h => net_antitone B c hc h

/-! ## 2. Challenge: longer can be better when benefit grows with time -/

/-- Success probability in percent after `t` periods: information and position
accumulate, with diminishing returns. -/
def succ : Nat → Int
  | 0 => 0
  | 1 => 20
  | 2 => 50
  | 3 => 80
  | 4 => 90
  | _ => 95

/-- Expected net utility (scaled by 100): prize 1000, cost 120 per period. -/
def enet (t : Nat) : Int :=
  succ t * 1000 - 12000 * (t : Int)

/-- A three-period operation beats a one-period one: "shorter is always better"
is refuted. -/
theorem longer_can_beat_shorter : enet 1 < enet 3 := by
  decide

/-- The optimum is interior: three periods is best among all durations. -/
theorem optimum_is_interior : ∀ t, enet t ≤ enet 3 := by
  intro t
  match t with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | n + 5 =>
    simp only [enet, succ]
    omega

/-- Exact condition for extending: one more period pays exactly when the
marginal gain in success probability (times the prize) exceeds the per-period
cost. -/
theorem extend_iff_marginal_gain_exceeds_cost (t : Nat) :
    enet t < enet (t + 1) ↔ 12000 < (succ (t + 1) - succ t) * 1000 := by
  unfold enet
  push_cast
  omega

/-! ## 3. Challenge: cheaper is not better, and upfront cost is not total cost -/

/-- An operation with an upfront investment, a per-period cost and a duration. -/
structure Operation where
  upfront : Nat
  perPeriod : Nat
  duration : Nat
deriving DecidableEq, Repr

def Operation.totalCost (o : Operation) : Nat :=
  o.upfront + o.perPeriod * o.duration

def heavy : Operation := ⟨12, 2, 2⟩
def light : Operation := ⟨2, 3, 8⟩

/-- Investing more upfront can cost less in total (16 against 26). -/
theorem heavier_investment_can_be_cheaper_overall :
    light.upfront < heavy.upfront ∧ heavy.totalCost < light.totalCost := by
  decide

/-- Expected utility (scaled by 100) of success probability `p` percent, prize
`V` and cost. -/
def eu (p V cost : Int) : Int :=
  p * V - 100 * cost

/-- The cheapest plan (cost 5, success 20%) is not the best: a plan costing 15
with 90% success is better (prize 100). -/
theorem cheapest_is_not_best :
    eu 20 100 5 < eu 90 100 15 ∧ (5 : Int) < 15 := by
  decide

end SunTzu.Chapter02
