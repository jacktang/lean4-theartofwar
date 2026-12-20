namespace SunTzu.GameTheory

/-- Game A: escalation incentives. -/
def GameA : NormalFormGame Bool Bool where
  payoff1 := fun a1 a2 =>
    match a1, a2 with
    | false, false => 3
    | true,  false => 4
    | false, true  => 0
    | true,  true  => 1

  payoff2 := fun a1 a2 =>
    match a1, a2 with
    | false, false => 3
    | true,  false => 0
    | false, true  => 4
    | true,  true  => 1

/-- Game B: unilateral escalation is costly. -/
def GameB : NormalFormGame Bool Bool where
  payoff1 := fun a1 a2 =>
    match a1, a2 with
    | false, false => 3
    | true,  false => 0
    | false, true  => 2
    | true,  true  => 1

  payoff2 := fun a1 a2 =>
    match a1, a2 with
    | false, false => 3
    | true,  false => 2
    | false, true  => 0
    | true,  true  => 1

/-- Peace is not a best response in Game A when the opponent chooses Peace. -/
theorem peace_not_best_response_in_A :
    ¬ BestResponse1 GameA false false := by
  intro h
  have hdev : 4 ≤ 3 := h true
  exact (by decide : ¬ 4 ≤ 3) hdev

/-- Mutual peace is not a Nash equilibrium in Game A. -/
theorem mutual_peace_not_nash_in_A :
    ¬ Nash GameA false false := by
  intro h
  exact peace_not_best_response_in_A h.1

/-- Mutual fighting is a Nash equilibrium in Game A. -/
theorem mutual_fighting_is_nash_in_A :
    Nash GameA true true := by
  constructor
  · intro alternative1
    cases alternative1 <;> decide
  · intro alternative2
    cases alternative2 <;> decide

/-- Peace is weakly dominant for Player 1 in Game B. -/
theorem peace_dominant_player1_in_B :
    WeaklyDominant1 GameB false := by
  intro a2 alternative1
  cases a2 <;> cases alternative1 <;> decide

/-- Peace is weakly dominant for Player 2 in Game B. -/
theorem peace_dominant_player2_in_B :
    WeaklyDominant2 GameB false := by
  intro a1 alternative2
  cases a1 <;> cases alternative2 <;> decide

/-- Mutual peace is a Nash equilibrium in Game B. -/
theorem mutual_peace_is_nash_in_B :
    Nash GameB false false :=
  dominant_actions_form_nash
    GameB false false
    peace_dominant_player1_in_B
    peace_dominant_player2_in_B

end SunTzu.GameTheory