import SunTzu.GameTheory.Basic
import SunTzu.GameTheory.Sequential

namespace SunTzu.GameTheory

/-- The two actions available to each side in the Chapter 3 examples. -/
inductive Action where
  | peace
  | fight
  deriving DecidableEq

/--
Mutual peace is a Nash equilibrium exactly when neither player gains by
unilaterally escalating.
-/
theorem mutual_peace_nash_iff (G : NormalFormGame Action Action) :
    Nash G .peace .peace ↔
      G.payoff1 .fight .peace ≤ G.payoff1 .peace .peace ∧
      G.payoff2 .peace .fight ≤ G.payoff2 .peace .peace := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1 .fight, h2 .fight⟩
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro alternative1
      cases alternative1
      · exact Int.le_refl _
      · exact h1
    · intro alternative2
      cases alternative2
      · exact Int.le_refl _
      · exact h2

/-- Game A: escalation incentives (a Prisoner's Dilemma). -/
def GameA : NormalFormGame Action Action where
  payoff1 := fun a1 a2 =>
    match a1, a2 with
    | .peace, .peace => 3
    | .fight, .peace => 4
    | .peace, .fight => 0
    | .fight, .fight => 1

  payoff2 := fun a1 a2 =>
    match a1, a2 with
    | .peace, .peace => 3
    | .fight, .peace => 0
    | .peace, .fight => 4
    | .fight, .fight => 1

/-- Game B: unilateral escalation is costly. -/
def GameB : NormalFormGame Action Action where
  payoff1 := fun a1 a2 =>
    match a1, a2 with
    | .peace, .peace => 3
    | .fight, .peace => 0
    | .peace, .fight => 2
    | .fight, .fight => 1

  payoff2 := fun a1 a2 =>
    match a1, a2 with
    | .peace, .peace => 3
    | .fight, .peace => 2
    | .peace, .fight => 0
    | .fight, .fight => 1

/-- Game C: an assurance game (stag hunt). Peace is best if mutual, but
fighting is the safer choice when the other side's intentions are unknown. -/
def GameC : NormalFormGame Action Action where
  payoff1 := fun a1 a2 =>
    match a1, a2 with
    | .peace, .peace => 4
    | .fight, .peace => 3
    | .peace, .fight => 0
    | .fight, .fight => 2

  payoff2 := fun a1 a2 =>
    match a1, a2 with
    | .peace, .peace => 4
    | .fight, .peace => 0
    | .peace, .fight => 3
    | .fight, .fight => 2

/-! ### The payoff tables are encoded exactly as specified -/

theorem gameA_table :
    GameA.payoff1 .peace .peace = 3 ∧ GameA.payoff2 .peace .peace = 3 ∧
    GameA.payoff1 .fight .peace = 4 ∧ GameA.payoff2 .fight .peace = 0 ∧
    GameA.payoff1 .peace .fight = 0 ∧ GameA.payoff2 .peace .fight = 4 ∧
    GameA.payoff1 .fight .fight = 1 ∧ GameA.payoff2 .fight .fight = 1 := by
  decide

theorem gameB_table :
    GameB.payoff1 .peace .peace = 3 ∧ GameB.payoff2 .peace .peace = 3 ∧
    GameB.payoff1 .fight .peace = 0 ∧ GameB.payoff2 .fight .peace = 2 ∧
    GameB.payoff1 .peace .fight = 2 ∧ GameB.payoff2 .peace .fight = 0 ∧
    GameB.payoff1 .fight .fight = 1 ∧ GameB.payoff2 .fight .fight = 1 := by
  decide

/-! ### Game A -/

/-- Peace is not a best response in Game A when the opponent chooses Peace. -/
theorem peace_not_best_response_in_A :
    ¬ BestResponse1 GameA .peace .peace := by
  intro h
  have hdev : GameA.payoff1 .fight .peace ≤ GameA.payoff1 .peace .peace :=
    h .fight
  exact absurd hdev (by decide)

/-- Both players have a profitable deviation from mutual peace in Game A. -/
theorem both_deviate_from_peace_in_A :
    ¬ BestResponse1 GameA .peace .peace ∧
    ¬ BestResponse2 GameA .peace .peace := by
  refine ⟨peace_not_best_response_in_A, ?_⟩
  intro h
  have hdev : GameA.payoff2 .peace .fight ≤ GameA.payoff2 .peace .peace :=
    h .fight
  exact absurd hdev (by decide)

/-- Mutual peace is not a Nash equilibrium in Game A. -/
theorem mutual_peace_not_nash_in_A :
    ¬ Nash GameA .peace .peace := by
  intro h
  exact peace_not_best_response_in_A h.1

/-- Mutual fighting is a Nash equilibrium in Game A. -/
theorem mutual_fighting_is_nash_in_A :
    Nash GameA .fight .fight := by
  constructor
  · intro alternative1
    cases alternative1 <;> decide
  · intro alternative2
    cases alternative2 <;> decide

/-- Fighting is strictly dominant for Player 1 in Game A. -/
theorem fight_strictly_dominant_player1_in_A :
    StrictlyDominant1 GameA .fight := by
  intro a2 alternative1 hne
  cases a2 <;> cases alternative1 <;> first | exact absurd rfl hne | decide

/-- Fighting is strictly dominant for Player 2 in Game A. -/
theorem fight_strictly_dominant_player2_in_A :
    StrictlyDominant2 GameA .fight := by
  intro a1 alternative2 hne
  cases a1 <;> cases alternative2 <;> first | exact absurd rfl hne | decide

/-- Mutual fighting is the unique Nash equilibrium of Game A. -/
theorem unique_nash_in_A :
    ∀ a1 a2, Nash GameA a1 a2 → a1 = .fight ∧ a2 = .fight :=
  (strictly_dominant_actions_unique_nash GameA .fight .fight
    fight_strictly_dominant_player1_in_A
    fight_strictly_dominant_player2_in_A).2

/-- In Game A, mutual peace Pareto-dominates the unique equilibrium:
the stable outcome is not the best one. -/
theorem peace_pareto_dominates_nash_in_A :
    ParetoDominates GameA .peace .peace .fight .fight :=
  ⟨by decide, by decide, Or.inl (by decide)⟩

/-! ### Game B -/

/-- Peace is weakly dominant for Player 1 in Game B. -/
theorem peace_dominant_player1_in_B :
    WeaklyDominant1 GameB .peace := by
  intro a2 alternative1
  cases a2 <;> cases alternative1 <;> decide

/-- Peace is weakly dominant for Player 2 in Game B. -/
theorem peace_dominant_player2_in_B :
    WeaklyDominant2 GameB .peace := by
  intro a1 alternative2
  cases a1 <;> cases alternative2 <;> decide

/-- Mutual peace is a Nash equilibrium in Game B. -/
theorem mutual_peace_is_nash_in_B :
    Nash GameB .peace .peace :=
  dominant_actions_form_nash
    GameB .peace .peace
    peace_dominant_player1_in_B
    peace_dominant_player2_in_B

/-- Peace is strictly dominant for Player 1 in Game B. -/
theorem peace_strictly_dominant_player1_in_B :
    StrictlyDominant1 GameB .peace := by
  intro a2 alternative1 hne
  cases a2 <;> cases alternative1 <;> first | exact absurd rfl hne | decide

/-- Peace is strictly dominant for Player 2 in Game B. -/
theorem peace_strictly_dominant_player2_in_B :
    StrictlyDominant2 GameB .peace := by
  intro a1 alternative2 hne
  cases a1 <;> cases alternative2 <;> first | exact absurd rfl hne | decide

/-- Mutual peace is the unique Nash equilibrium of Game B. -/
theorem unique_nash_in_B :
    ∀ a1 a2, Nash GameB a1 a2 → a1 = .peace ∧ a2 = .peace :=
  (strictly_dominant_actions_unique_nash GameB .peace .peace
    peace_strictly_dominant_player1_in_B
    peace_strictly_dominant_player2_in_B).2

/-! ### Game C: both peace and fighting are stable -/

theorem mutual_peace_is_nash_in_C :
    Nash GameC .peace .peace := by
  rw [mutual_peace_nash_iff]
  decide

theorem mutual_fighting_is_nash_in_C :
    Nash GameC .fight .fight := by
  constructor
  · intro alternative1
    cases alternative1 <;> decide
  · intro alternative2
    cases alternative2 <;> decide

/-- In Game C peace is stable and Pareto-dominates the other equilibrium, yet
fighting is also stable: equilibrium selection, not incentives alone, decides
the outcome. -/
theorem peace_pareto_dominates_fighting_in_C :
    ParetoDominates GameC .peace .peace .fight .fight :=
  ⟨by decide, by decide, Or.inl (by decide)⟩

/-! ### Sequential deterrence -/

/--
A sequential deterrence game. Player 1 (the potential aggressor) moves first:
`peace` keeps the status quo, `fight` attacks. Player 2 (the defender) then
replies: against an attack, `peace` means yielding and `fight` means resisting.
`r` is the defender's payoff from resisting an attack; yielding to an attack
pays the defender `0`, and the status quo pays the defender `3` whatever it
"replies".
-/
def deterrence (r : Int) : NormalFormGame Action Action where
  payoff1 := fun a1 a2 =>
    match a1, a2 with
    | .peace, _ => 2
    | .fight, .peace => 4
    | .fight, .fight => -1

  payoff2 := fun a1 a2 =>
    match a1, a2 with
    | .peace, _ => 3
    | .fight, .peace => 0
    | .fight, .fight => r

/-- The defender's strategy "resist if attacked". -/
def resistIfAttacked : Action → Action
  | .peace => .peace
  | .fight => .fight

/-- The defender's strategy "always yield". -/
def alwaysYield : Action → Action := fun _ => .peace

/-- With a credible threat (resisting beats yielding), every subgame-perfect
equilibrium has the aggressor keeping the peace and the defender resisting
if attacked: no fighting happens, yet the threat is what keeps it that way. -/
theorem credible_threat_deters
    (r : Int) (hr : 0 < r) :
    ∀ a1 s2, SubgamePerfect (deterrence r) a1 s2 →
      a1 = .peace ∧ s2 .fight = .fight := by
  intro a1 s2 ⟨⟨h1, _⟩, hs2⟩
  have hresist : s2 .fight = .fight := by
    have hbr := hs2 .fight .fight
    cases hs : s2 .fight
    · rw [hs] at hbr
      simp [deterrence] at hbr
      omega
    · rfl
  refine ⟨?_, hresist⟩
  cases a1
  · rfl
  · have hdev := h1 .peace
    simp [toNormalForm, deterrence, hresist] at hdev

/-- With a non-credible threat (resisting costs more than yielding), the
unique subgame-perfect outcome is that the aggressor attacks and the defender
yields: deterrence fails. -/
theorem empty_threat_fails
    (r : Int) (hr : r < 0) :
    ∀ a1 s2, SubgamePerfect (deterrence r) a1 s2 →
      a1 = .fight ∧ s2 .fight = .peace := by
  intro a1 s2 ⟨⟨h1, _⟩, hs2⟩
  have hyield : s2 .fight = .peace := by
    have hbr := hs2 .fight .peace
    cases hs : s2 .fight
    · rfl
    · rw [hs] at hbr
      simp [deterrence] at hbr
      omega
  refine ⟨?_, hyield⟩
  cases a1
  · have hdev := h1 .fight
    simp [toNormalForm, deterrence, hyield] at hdev
  · rfl

/-- "Peace, resist if attacked" is a Nash equilibrium of the sequential game
for every `r`, including when the threat is empty... -/
theorem empty_threat_is_nash (r : Int) :
    Nash (toNormalForm (deterrence r)) .peace resistIfAttacked := by
  constructor
  · intro alternative1
    cases alternative1
    · exact Int.le_refl _
    · simp [toNormalForm, deterrence, resistIfAttacked]
  · intro alternative2
    simp [toNormalForm, deterrence, resistIfAttacked]

/-- ...but it is not subgame perfect, because the threat is not credible.
So `SubgamePerfect` is strictly stronger than `Nash`. -/
theorem empty_threat_not_subgame_perfect
    (r : Int) (hr : r < 0) :
    ¬ SubgamePerfect (deterrence r) .peace resistIfAttacked := by
  intro ⟨_, hs2⟩
  have hbr := hs2 .fight .peace
  simp [deterrence, resistIfAttacked] at hbr
  omega

/-- Nash does not imply subgame perfect. -/
theorem nash_not_subgame_perfect :
    ∃ G : NormalFormGame Action Action, ∃ a1 s2,
      Nash (toNormalForm G) a1 s2 ∧ ¬ SubgamePerfect G a1 s2 :=
  ⟨deterrence (-1), .peace, resistIfAttacked,
    empty_threat_is_nash (-1),
    empty_threat_not_subgame_perfect (-1) (by decide)⟩


/-! ### Non-vacuity and the exact threshold

The two deterrence theorems above quantify over *all* subgame-perfect
equilibria. The results below show such equilibria exist, and that `r = 0` is
the exact knife-edge. -/

/-- With a credible threat (`r > 0`), "peace, resist if attacked" is subgame
perfect, so `credible_threat_deters` is not vacuous. -/
theorem credible_threat_equilibrium_exists (r : Int) (hr : 0 < r) :
    SubgamePerfect (deterrence r) .peace resistIfAttacked := by
  refine ⟨empty_threat_is_nash r, ?_⟩
  intro b1 alt
  cases b1
  · simp [deterrence]
  · cases alt <;> simp [deterrence, resistIfAttacked] <;> omega

/-- If resisting is no better than yielding (`r ≤ 0`), "attack, always yield"
is subgame perfect. For `r < 0` this makes `empty_threat_fails` non-vacuous. -/
theorem empty_threat_equilibrium_exists (r : Int) (hr : r ≤ 0) :
    SubgamePerfect (deterrence r) .fight alwaysYield := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro alt
    cases alt <;> simp [toNormalForm, deterrence, alwaysYield]
  · intro alt
    cases h : alt .fight <;> simp [toNormalForm, deterrence, alwaysYield, h] <;> omega
  · intro b1 alt
    cases b1
    · simp [deterrence, alwaysYield]
    · cases alt <;> simp [deterrence, alwaysYield] <;> omega

/-- Exact threshold: peace is the outcome of *every* subgame-perfect
equilibrium if and only if the threat is strictly credible, `r > 0`. At
`r = 0` the defender is indifferent and the attack equilibrium reappears. -/
theorem deterrence_iff (r : Int) :
    (∀ a1 s2, SubgamePerfect (deterrence r) a1 s2 → a1 = .peace) ↔ 0 < r := by
  constructor
  · intro h
    refine Classical.byContradiction fun hr => ?_
    have hr' : r ≤ 0 := by omega
    have := h _ _ (empty_threat_equilibrium_exists r hr')
    cases this
  · intro hr a1 s2 hsp
    exact (credible_threat_deters r hr a1 s2 hsp).1

/-- At the knife-edge `r = 0` both outcomes are subgame perfect. -/
theorem knife_edge_both_outcomes :
    SubgamePerfect (deterrence 0) .peace resistIfAttacked ∧
    SubgamePerfect (deterrence 0) .fight alwaysYield := by
  refine ⟨?_, empty_threat_equilibrium_exists 0 (by decide)⟩
  refine ⟨empty_threat_is_nash 0, ?_⟩
  intro b1 alt
  cases b1
  · simp [deterrence]
  · cases alt <;> simp [deterrence, resistIfAttacked]

end SunTzu.GameTheory
