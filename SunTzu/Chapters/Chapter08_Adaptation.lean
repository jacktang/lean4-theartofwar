namespace SunTzu.Chapter08

/-!
# Chapter 8 — 九變 (Variation in Tactics)

Source: 將通於九變之利者，知用兵矣 … 智者之慮，必雜於利害。

Question: when does adapting to a changing environment beat holding a fixed
strategy, and when does changing course cost more than it gains?

This file is the part that needs no probability (core Lean only):

1. No single action is best in every environment (a statement about
   *adaptation being useful at all*).
2. Switching costs: the value of a plan is payoff minus `c` per change of
   action. Following the environment pays only below an exact cost threshold.
3. Dynamic programming over the environment sequence: the optimal plan is
   computed exactly and is proved optimal.
4. The three regimes of the alternating example: follow when switching is
   cheap, adapt partially at intermediate cost, hold still when it is dear.

The noisy-observation part is in `SunTzuProb.Chapter08_NoisySignals`.

Scope: two environments, two actions, a *known* environment sequence,
payoff 10 for matching the environment and 0 otherwise. The numbers are
illustrative.
-/

abbrev Env := Bool
abbrev Act := Bool

/-- Matching the action to the environment pays 10. -/
def payoff (e : Env) (a : Act) : Int :=
  if e = a then 10 else 0

/-! ## 1. Adaptation is useful: no action is best everywhere -/

/-- If every action that is best in environment `s1` is strictly beaten in
environment `s2`, then no action is best in both. -/
theorem no_common_optimal_action {S A : Type} (P : S → A → Int) (s1 s2 : S)
    (h : ∀ a, (∀ b, P s1 b ≤ P s1 a) → ∃ b, P s2 a < P s2 b) :
    ¬ ∃ a, (∀ b, P s1 b ≤ P s1 a) ∧ (∀ b, P s2 b ≤ P s2 a) := by
  rintro ⟨a, ha1, ha2⟩
  obtain ⟨b, hb⟩ := h a ha1
  exact absurd (ha2 b) (Int.not_le.mpr hb)

/-- In the two-environment example no single action is best in both. -/
theorem no_fixed_action_best_in_both :
    ¬ ∃ a : Act, (∀ b, payoff true b ≤ payoff true a) ∧
                 (∀ b, payoff false b ≤ payoff false a) := by
  refine no_common_optimal_action payoff true false ?_
  intro a hopt
  cases a
  · exact absurd (hopt true) (by decide)
  · exact ⟨false, by decide⟩

/-- Following the environment earns 10 in each environment. -/
theorem adaptive_policy_succeeds_in_each_environment (e : Env) :
    payoff e e = 10 := by
  simp [payoff]

/-- No fixed action earns 10 in both environments. -/
theorem no_fixed_policy_succeeds_in_both_environments (a : Act) :
    ¬ (payoff false a = 10 ∧ payoff true a = 10) := by
  cases a <;> simp [payoff]

/-! ## 2. Switching costs -/

/-- Changing the action costs `c`; the first action is free. -/
def switchCost (c : Int) : Option Act → Act → Int
  | none, _ => 0
  | some b, a => if b = a then 0 else c

/-- Value of executing `plan` against the environment sequence `envs`, starting
from previous action `prev`: payoff minus switching costs. -/
def valueFrom (c : Int) : Option Act → List Env → List Act → Int
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | prev, e :: es, a :: as =>
      payoff e a - switchCost c prev a + valueFrom c (some a) es as

/-- Total payoff of a plan, ignoring switching costs. -/
def paySum : List Env → List Act → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | e :: es, a :: as => payoff e a + paySum es as

/-- Number of changes of action. -/
def switchCount : Option Act → List Env → List Act → Int
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | prev, _ :: es, a :: as =>
      (match prev with
        | none => 0
        | some b => if b = a then 0 else 1) + switchCount (some a) es as

/-- Value is payoff minus `c` per change of action. -/
theorem value_decomposition (c : Int) :
    ∀ (envs : List Env) (prev : Option Act) (plan : List Act),
      valueFrom c prev envs plan =
        paySum envs plan - c * switchCount prev envs plan := by
  intro envs
  induction envs with
  | nil => intro prev plan; simp [valueFrom, paySum, switchCount]
  | cons e es ih =>
    intro prev plan
    cases plan with
    | nil => simp [valueFrom, paySum, switchCount]
    | cons a as =>
      have := ih (some a) as
      cases prev with
      | none =>
        simp only [valueFrom, paySum, switchCount, switchCost] at this ⊢
        rw [this]
        rw [Int.mul_add]
        omega
      | some b =>
        simp only [valueFrom, paySum, switchCount, switchCost] at this ⊢
        by_cases hb : b = a
        · simp [hb, this]
          omega
        · simp only [hb, if_false]
          rw [this, Int.mul_add]
          omega

/-- Frequent changes reduce performance: for equal total payoff, a plan with
strictly more changes of action is strictly worse whenever switching costs
something. -/
theorem more_switches_lower_value (c : Int) (hc : 0 < c)
    (envs : List Env) (prev : Option Act) (p q : List Act)
    (hpay : paySum envs p = paySum envs q)
    (hsw : switchCount prev envs p < switchCount prev envs q) :
    valueFrom c prev envs q < valueFrom c prev envs p := by
  rw [value_decomposition, value_decomposition, hpay]
  have := Int.mul_lt_mul_of_pos_left hsw hc
  omega

/-- Six periods in which the environment alternates. -/
def alt : List Env := [true, false, true, false, true, false]

/-- Following the environment exactly. -/
def follow : List Act := alt

/-- Never changing the action. -/
def holdTrue : List Act := List.replicate 6 true

theorem follow_pays_60_with_5_switches :
    paySum alt follow = 60 ∧ switchCount none alt follow = 5 := by
  decide

theorem hold_pays_30_with_0_switches :
    paySum alt holdTrue = 30 ∧ switchCount none alt holdTrue = 0 := by
  decide

/-- Exact threshold: following the environment beats holding still if and only
if the cost of one change is below 6 (a gain of 30 spread over 5 changes). -/
theorem follow_beats_hold_iff (c : Int) :
    valueFrom c none alt holdTrue < valueFrom c none alt follow ↔ c < 6 := by
  rw [value_decomposition, value_decomposition]
  have h1 := follow_pays_60_with_5_switches
  have h2 := hold_pays_30_with_0_switches
  rw [h1.1, h1.2, h2.1, h2.2]
  omega

/-! ## 3. Dynamic programming over the environment sequence -/

/-- Optimal value from `prev` against `envs`, by backward induction: try both
actions, pay the switching cost, continue optimally. -/
def dp (c : Int) : Option Act → List Env → Int
  | _, [] => 0
  | prev, e :: es =>
      max (payoff e true - switchCost c prev true + dp c (some true) es)
          (payoff e false - switchCost c prev false + dp c (some false) es)

/-- Optimality: no plan of the right length beats the dynamic-programming
value. -/
theorem dp_upper (c : Int) :
    ∀ (envs : List Env) (prev : Option Act) (plan : List Act),
      plan.length = envs.length → valueFrom c prev envs plan ≤ dp c prev envs := by
  intro envs
  induction envs with
  | nil => intro prev plan _; simp [valueFrom, dp]
  | cons e es ih =>
    intro prev plan h
    cases plan with
    | nil => simp at h
    | cons a as =>
      have hl : as.length = es.length := by simpa using h
      have := ih (some a) as hl
      cases a <;> simp only [valueFrom, dp] <;> omega

/-- Achievability: some plan of the right length attains the
dynamic-programming value, so `dp` is exactly the best value. -/
theorem dp_achievable (c : Int) :
    ∀ (envs : List Env) (prev : Option Act),
      ∃ plan : List Act, plan.length = envs.length ∧
        valueFrom c prev envs plan = dp c prev envs := by
  intro envs
  induction envs with
  | nil => intro prev; exact ⟨[], rfl, by simp [valueFrom, dp]⟩
  | cons e es ih =>
    intro prev
    obtain ⟨pt, hpt, vt⟩ := ih (some true)
    obtain ⟨pf, hpf, vf⟩ := ih (some false)
    by_cases h : payoff e false - switchCost c prev false + dp c (some false) es ≤
        payoff e true - switchCost c prev true + dp c (some true) es
    · refine ⟨true :: pt, by simp [hpt], ?_⟩
      simp only [valueFrom, dp]
      rw [vt]
      omega
    · refine ⟨false :: pf, by simp [hpf], ?_⟩
      simp only [valueFrom, dp]
      rw [vf]
      omega

theorem switchCost_mono {c1 c2 : Int} (h : c1 ≤ c2) (prev : Option Act) (a : Act) :
    switchCost c1 prev a ≤ switchCost c2 prev a := by
  cases prev with
  | none => simp [switchCost]
  | some b => by_cases hb : b = a <;> simp [switchCost, hb, h]

/-- Dearer switching can only lower the optimal value. -/
theorem dp_antitone_in_cost {c1 c2 : Int} (h : c1 ≤ c2) :
    ∀ (envs : List Env) (prev : Option Act), dp c2 prev envs ≤ dp c1 prev envs := by
  intro envs
  induction envs with
  | nil => intro prev; simp [dp]
  | cons e es ih =>
    intro prev
    have h1 := ih (some true)
    have h2 := ih (some false)
    have m1 := switchCost_mono h prev true
    have m2 := switchCost_mono h prev false
    simp only [dp]
    omega

/-! ## 4. The three regimes of the alternating example -/

/-- Cheap switching (cost 0 to 5): following the environment is optimal. -/
theorem cheap_switching_follow_is_optimal (c : Int) (h0 : 0 ≤ c) (h5 : c ≤ 5) :
    dp c none alt = valueFrom c none alt follow := by
  rw [value_decomposition]
  rw [follow_pays_60_with_5_switches.1, follow_pays_60_with_5_switches.2]
  simp only [alt, dp, switchCost, payoff]
  simp
  omega

/-- Dear switching (cost 10 or more): holding still is optimal. -/
theorem dear_switching_hold_is_optimal (c : Int) (h : 10 ≤ c) :
    dp c none alt = valueFrom c none alt holdTrue := by
  rw [value_decomposition]
  rw [hold_pays_30_with_0_switches.1, hold_pays_30_with_0_switches.2]
  simp only [alt, dp, switchCost, payoff]
  simp
  omega

/-- Intermediate cost (6 to 9): the optimal value is `40 - c`. -/
theorem intermediate_switching_value (c : Int) (h6 : 6 ≤ c) (h9 : c ≤ 9) :
    dp c none alt = 40 - c := by
  simp only [alt, dp, switchCost, payoff]
  simp
  omega

/-- Intermediate cost (6 to 9): a plan that adapts only partly strictly beats
both extremes, so "always follow" and "never change" are both suboptimal. -/
theorem partial_adaptation_beats_both_extremes (c : Int) (h6 : 6 ≤ c) (h9 : c ≤ 9) :
    valueFrom c none alt follow < dp c none alt ∧
    valueFrom c none alt holdTrue < dp c none alt := by
  rw [intermediate_switching_value c h6 h9, value_decomposition, value_decomposition]
  rw [follow_pays_60_with_5_switches.1, follow_pays_60_with_5_switches.2,
    hold_pays_30_with_0_switches.1, hold_pays_30_with_0_switches.2]
  omega

end SunTzu.Chapter08
