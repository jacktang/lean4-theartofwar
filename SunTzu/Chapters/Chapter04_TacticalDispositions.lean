import SunTzu.Optimization.Robust

namespace SunTzu.Chapter04

open SunTzu.Decision SunTzu.Optimization

/-!
# Chapter 4 — 軍形 (Tactical Dispositions)

Source: 昔之善戰者，先為不可勝，以待敵之可勝。不可勝在己，可勝在敵。故善戰者，
能為不可勝，不能使敵之必可勝。故曰：勝可知，而不可為。

The text itself separates being unbeatable (in our control) from winning (in the
enemy's). The question is how far robustness gets us:

* Does a defensive posture bound loss? (yes, proved)
* Does it imply victory? (no, proved, matching 勝可知而不可為)
* Is the maximin choice also the best in expectation, or in regret? (not
  necessarily, proved)
* How does buying more robustness trade off against upside? (proved, under a
  linear cost assumption)

Scope: one decision, three scenarios, hand-picked integer payoffs. The
scenarios are not probabilities of real events.
-/

inductive Scenario where
  | adverse
  | neutral
  | favorable
deriving DecidableEq

inductive Posture where
  | defend
  | attack
deriving DecidableEq

/-- Defending: small loss in the worst case, small gain in the best. Attacking:
large loss in the worst case, large gain in the best. -/
def stance : Problem Scenario Posture where
  payoff := fun s p =>
    match p, s with
    | .defend, .adverse => -1
    | .defend, .neutral => 0
    | .defend, .favorable => 1
    | .attack, .adverse => -6
    | .attack, .neutral => 1
    | .attack, .favorable => 9

/-- "Victory" means a payoff of at least 3. -/
def Victory (x : Int) : Prop := 3 ≤ x

instance (x : Int) : Decidable (Victory x) :=
  inferInstanceAs (Decidable (3 ≤ x))

/-! ## What defence does establish: bounded loss -/

theorem defense_bounds_loss : Guarantees stance .defend (-1) := by
  intro s
  cases s <;> decide

theorem attack_does_not_bound_loss : ¬ Guarantees stance .attack (-1) := by
  intro h
  exact absurd (h .adverse) (by decide)

/-- Defence is the maximin posture: its security level (-1) is the best any
posture can guarantee. -/
theorem defend_is_maximin : IsMaximin stance .defend (-1) := by
  refine ⟨defense_bounds_loss, ?_⟩
  intro a v h
  have := h .adverse
  cases a <;> simp [stance] at this <;> omega

/-! ## What it does not establish: victory (勝可知，而不可為) -/

/-- Being unbeatable is not winning: the defensive posture never reaches
victory in any scenario. -/
theorem defense_never_wins : ∀ s, ¬ Victory (stance.payoff s .defend) := by
  intro s
  cases s <;> decide

/-- Victory is available, but only in a scenario we do not control. -/
theorem attack_can_win : ∃ s, Victory (stance.payoff s .attack) :=
  ⟨.favorable, by decide⟩

/-! ## Maximin versus expectation and regret -/

def scenarios : List Scenario := [.adverse, .neutral, .favorable]

/-- Prior weights favouring the favourable scenario. -/
def optimistic : Scenario → Nat
  | .adverse => 1
  | .neutral => 1
  | .favorable => 3

/-- Prior weights favouring the adverse scenario. -/
def pessimistic : Scenario → Nat
  | .adverse => 4
  | .neutral => 1
  | .favorable => 1

/-- Maximin picks defence, yet under an optimistic prior attacking has the higher
expected value: robustness is not always the best choice. -/
theorem maximin_and_expected_value_can_disagree :
    IsMaximin stance .defend (-1) ∧
    value stance scenarios optimistic (fun _ : Scenario => ()) (fun _ => Posture.defend) <
    value stance scenarios optimistic (fun _ : Scenario => ()) (fun _ => Posture.attack) := by
  exact ⟨defend_is_maximin, by decide⟩

/-- ...but under a pessimistic prior, defence is also best in expectation: the
robust choice is right when the adverse scenario is likely. -/
theorem pessimistic_prior_prefers_defense :
    value stance scenarios pessimistic (fun _ : Scenario => ()) (fun _ => Posture.attack) <
    value stance scenarios pessimistic (fun _ : Scenario => ()) (fun _ => Posture.defend) := by
  decide

/-- Defence bounds loss but has large regret (8): in the favourable scenario
attacking is 8 better. Attacking has lower maximum regret (5). Minimising
worst-case loss and minimising regret pick different postures. -/
theorem defense_regret : MaxRegretAtMost stance .defend 8 ∧
    ¬ MaxRegretAtMost stance .defend 7 := by
  refine ⟨?_, ?_⟩
  · intro s a'
    cases s <;> cases a' <;> decide
  · intro h
    exact absurd (h .favorable .attack) (by decide)

theorem attack_regret : MaxRegretAtMost stance .attack 5 ∧
    ¬ MaxRegretAtMost stance .attack 4 := by
  refine ⟨?_, ?_⟩
  · intro s a'
    cases s <;> cases a' <;> decide
  · intro h
    exact absurd (h .adverse .defend) (by decide)

/-! ## Buying robustness: a linear trade-off -/

/-- Worst-case payoff after investing `d` units in defence. -/
def floor (d : Nat) : Int := -6 + (d : Int)

/-- Best-case payoff after investing `d` units in defence: each unit of
robustness costs one unit of upside. This linear cost is an assumption. -/
def ceiling (d : Nat) : Int := 9 - (d : Int)

/-- Under that assumption, more defensive investment strictly raises the floor
and strictly lowers the ceiling. -/
theorem defense_trade_off {d1 d2 : Nat} (h : d1 < d2) :
    floor d1 < floor d2 ∧ ceiling d2 < ceiling d1 := by
  unfold floor ceiling
  omega

end SunTzu.Chapter04
