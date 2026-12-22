import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace SunTzuProb.Chapter08

/-!
# Chapter 8 — 九變 (Variation in Tactics)

Source: 將通於九變之利者，知用兵矣 … 智者之慮，必雜於利害。

Question: when does adapting to a changing environment beat holding a fixed
strategy, and when does changing course cost more than it gains?

The chapter has two parts, in separate namespaces so that names do not clash.

## `Known`: the environment sequence is known (integer arithmetic)

1. No single action is best in every environment.
2. Switching costs: the value of a plan is payoff minus `c` per change of
   action. Following the environment pays only below an exact cost threshold.
3. Dynamic programming over the environment sequence: the optimal plan is
   computed exactly and is proved optimal.
4. The three regimes of the alternating example: follow when switching is
   cheap, adapt partially at intermediate cost, hold still when it is dear.

Scope: two environments, two actions, a known environment sequence, payoff 10
for matching the environment and 0 otherwise. The numbers are illustrative.

## `Noisy`: only a noisy signal of the environment is seen (rational probabilities)

The agent sees a signal that equals the environment with probability `ρ`.
When is it worth reacting to it, and when does reacting make things worse?

* The environment is `true` with probability `p`, independently each period.
* A policy maps the signal to an action; it scores 1 when the action matches
  the environment. Its *accuracy* is the probability of matching.
* Changing the action between periods costs `c` (same units as accuracy).

Identities hold as algebra for any `p` and `ρ`; they have a probability reading
when both lie in `[0, 1]`. Not modelled: learning the reliability, richer
signals, a reacting opponent.
-/

namespace Known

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

end Known

namespace Noisy

open Finset

structure Setup where
  p : ℚ
  rho : ℚ

/-- Joint probability of environment `e` and signal `o`. -/
def jp (S : Setup) (e o : Bool) : ℚ :=
  (if e then S.p else 1 - S.p) * (if e = o then S.rho else 1 - S.rho)

/-- Probability that the policy `π : signal → action` matches the environment. -/
def accuracy (S : Setup) (π : Bool → Bool) : ℚ :=
  ∑ e : Bool, ∑ o : Bool, jp S e o * (if π o = e then 1 else 0)

/-- Follow the signal. -/
def follow : Bool → Bool := fun o => o
/-- Do the opposite of the signal. -/
def invert : Bool → Bool := fun o => !o
def alwaysTrue : Bool → Bool := fun _ => true
def alwaysFalse : Bool → Bool := fun _ => false

theorem accuracy_follow (S : Setup) : accuracy S follow = S.rho := by
  simp [accuracy, jp, follow, Fintype.sum_bool]
  ring

theorem accuracy_invert (S : Setup) : accuracy S invert = 1 - S.rho := by
  simp [accuracy, jp, invert, Fintype.sum_bool]
  ring

theorem accuracy_alwaysTrue (S : Setup) : accuracy S alwaysTrue = S.p := by
  simp [accuracy, jp, alwaysTrue, Fintype.sum_bool]
  ring

theorem accuracy_alwaysFalse (S : Setup) : accuracy S alwaysFalse = 1 - S.p := by
  simp [accuracy, jp, alwaysFalse, Fintype.sum_bool]
  ring

/-- A fixed action ignores the signal, so its accuracy does not depend on the
signal's reliability. -/
theorem fixed_accuracy_independent_of_reliability (p r1 r2 : ℚ) :
    accuracy ⟨p, r1⟩ alwaysTrue = accuracy ⟨p, r2⟩ alwaysTrue := by
  rw [accuracy_alwaysTrue, accuracy_alwaysTrue]

/-- Every policy is one of the four: follow, invert, always true, always false. -/
theorem policy_cases (π : Bool → Bool) :
    π = follow ∨ π = invert ∨ π = alwaysTrue ∨ π = alwaysFalse := by
  cases h1 : π true <;> cases h2 : π false
  · right; right; right; funext o; cases o <;> simp [alwaysFalse, h1, h2]
  · right; left; funext o; cases o <;> simp [invert, h1, h2]
  · left; funext o; cases o <;> simp [follow, h1, h2]
  · right; right; left; funext o; cases o <;> simp [alwaysTrue, h1, h2]

/-- The best any signal-based policy can do. -/
def bestAccuracy (S : Setup) : ℚ :=
  max (max S.p (1 - S.p)) (max S.rho (1 - S.rho))

/-- No policy beats `bestAccuracy`, and some policy attains it. -/
theorem best_policy_value (S : Setup) :
    (∀ π, accuracy S π ≤ bestAccuracy S) ∧ ∃ π, accuracy S π = bestAccuracy S := by
  constructor
  · intro π
    rcases policy_cases π with h | h | h | h <;> subst h
    · rw [accuracy_follow]; unfold bestAccuracy; simp
    · rw [accuracy_invert]; unfold bestAccuracy; simp
    · rw [accuracy_alwaysTrue]; unfold bestAccuracy; simp
    · rw [accuracy_alwaysFalse]; unfold bestAccuracy; simp
  · rcases max_choice (max S.p (1 - S.p)) (max S.rho (1 - S.rho)) with h | h
    · rcases max_choice S.p (1 - S.p) with h' | h'
      · exact ⟨alwaysTrue, by rw [accuracy_alwaysTrue]; unfold bestAccuracy; rw [h, h']⟩
      · exact ⟨alwaysFalse, by rw [accuracy_alwaysFalse]; unfold bestAccuracy; rw [h, h']⟩
    · rcases max_choice S.rho (1 - S.rho) with h' | h'
      · exact ⟨follow, by rw [accuracy_follow]; unfold bestAccuracy; rw [h, h']⟩
      · exact ⟨invert, by rw [accuracy_invert]; unfold bestAccuracy; rw [h, h']⟩

/-! ## When is a signal worth following? -/

/-- Following the signal beats every fixed action if and only if the signal is
more reliable than the prior is lopsided: `ρ > max p (1 - p)`. -/
theorem follow_beats_fixed_iff (S : Setup) :
    (accuracy S alwaysTrue < accuracy S follow ∧
     accuracy S alwaysFalse < accuracy S follow) ↔
    max S.p (1 - S.p) < S.rho := by
  rw [accuracy_alwaysTrue, accuracy_alwaysFalse, accuracy_follow, max_lt_iff]

/-- Overreaction: if the signal is no more reliable than the prior is lopsided,
following it is no better than the best fixed action. -/
theorem following_no_better_when_signal_weak (S : Setup)
    (h : S.rho ≤ max S.p (1 - S.p)) :
    accuracy S follow ≤ max (accuracy S alwaysTrue) (accuracy S alwaysFalse) := by
  rw [accuracy_alwaysTrue, accuracy_alwaysFalse, accuracy_follow]
  exact h

/-- Example: the prior favours `true` three to one and the signal is right 60%
of the time. Following it (60%) is worse than ignoring it (75%). -/
theorem overreaction_example :
    accuracy ⟨3 / 4, 3 / 5⟩ follow < accuracy ⟨3 / 4, 3 / 5⟩ alwaysTrue := by
  rw [accuracy_follow, accuracy_alwaysTrue]
  norm_num

/-- Robustness: a fixed action's accuracy does not depend on the signal's
reliability, but following the signal is worse than the best fixed action
whenever the reliability is below the prior's lopsidedness. So if the
reliability is unknown, only the fixed action has a guarantee. -/
theorem fixed_is_robust_to_unreliable_signal (p r0 : ℚ)
    (h : r0 < max p (1 - p)) :
    accuracy ⟨p, r0⟩ follow <
      max (accuracy ⟨p, r0⟩ alwaysTrue) (accuracy ⟨p, r0⟩ alwaysFalse) := by
  rw [accuracy_follow, accuracy_alwaysTrue, accuracy_alwaysFalse]
  exact h

/-! ## Switching costs with a noisy signal -/

/-- Probability that the signal is `true` in a period. -/
def sigProb (S : Setup) : ℚ :=
  S.p * S.rho + (1 - S.p) * (1 - S.rho)

/-- With independent periods, the probability that the signal differs between
two consecutive periods, so that following it changes the action. -/
def switchProb (S : Setup) : ℚ :=
  2 * sigProb S * (1 - sigProb S)

/-- Expected net accuracy per period of following the signal, after paying `c`
for each change of action. -/
def netFollow (S : Setup) (c : ℚ) : ℚ :=
  S.rho - c * switchProb S

/-- The best fixed action never changes, so it pays no switching cost. -/
def netFixed (S : Setup) : ℚ :=
  max S.p (1 - S.p)

/-- Exact threshold: following the signal beats the best fixed action iff the
switching cost is below the accuracy gain per expected change. -/
theorem net_follow_beats_fixed_iff (S : Setup) (c : ℚ) (hs : 0 < switchProb S) :
    netFixed S < netFollow S c ↔ c < (S.rho - netFixed S) / switchProb S := by
  rw [lt_div_iff₀ hs]
  unfold netFollow
  constructor <;> intro h <;> linarith

/-- Even prior, signal reliability 0.7. -/
def evenPrior : Setup := ⟨1 / 2, 7 / 10⟩

/-- A signal can be informative yet not worth following: with an even prior and
reliability 0.7 the signal beats the best fixed action (0.7 against 0.5), and
that is worth following if a change costs 0.2 (net 0.6) but not if it costs 0.5
(net 0.45). The exact threshold is 0.4. -/
theorem informative_signal_not_always_worth_following :
    netFixed evenPrior < evenPrior.rho ∧
    netFixed evenPrior < netFollow evenPrior (1 / 5) ∧
    netFollow evenPrior (1 / 2) < netFixed evenPrior := by
  norm_num [evenPrior, netFixed, netFollow, switchProb, sigProb]

end Noisy

end SunTzuProb.Chapter08
