import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace SunTzuProb.Chapter08

open Finset

/-!
# Chapter 8 — 九變, the noisy-signal part

The core file `SunTzu.Chapter08_Adaptation` assumes the environment is
*known*. Here the agent only sees a noisy signal about it. Question: when is it
worth reacting to a signal, and when does reacting make things worse?

Model (one period, repeated independently):

* The environment is `true` with probability `p`.
* A signal equals the environment with probability `ρ` (its reliability).
* A policy maps the signal to an action; it scores 1 when the action matches
  the environment, otherwise 0. Its *accuracy* is the probability of matching.
* Changing the action between periods costs `c` (same units as accuracy).

Identities below hold as algebra for any `p` and `ρ`; they have a probability
reading when both lie in `[0, 1]`.

Scope: two environments, one binary signal, environments and signals
independent across periods. Not modelled: learning the reliability, richer
signals, a reacting opponent.
-/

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

end SunTzuProb.Chapter08
