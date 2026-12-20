namespace SunTzu.GameTheory

/-!
Conventions used throughout this library:

* Two players, pure strategies only.
* Payoffs are integers, so costs (negative payoffs) are expressible.
* Best responses and Nash equilibria use *weak* improvement: a deviation
  only breaks an equilibrium if it is strictly profitable.
* `WeaklyDominant` uses `≤`; `StrictlyDominant` requires strict improvement
  over every other action.
-/

/-- A two-player normal-form game. -/
structure NormalFormGame (Action1 Action2 : Type) where
  payoff1 : Action1 → Action2 → Int
  payoff2 : Action1 → Action2 → Int

/-- Player 1's action is a best response to Player 2's action. -/
def BestResponse1
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (a2 : Action2) : Prop :=
  ∀ alternative1,
    G.payoff1 alternative1 a2 ≤ G.payoff1 a1 a2

/-- Player 2's action is a best response to Player 1's action. -/
def BestResponse2
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (a2 : Action2) : Prop :=
  ∀ alternative2,
    G.payoff2 a1 alternative2 ≤ G.payoff2 a1 a2

/-- A pure-strategy Nash equilibrium. -/
def Nash
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (a2 : Action2) : Prop :=
  BestResponse1 G a1 a2 ∧ BestResponse2 G a1 a2

/-- A weakly dominant action for Player 1. -/
def WeaklyDominant1
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) : Prop :=
  ∀ a2 alternative1,
    G.payoff1 alternative1 a2 ≤ G.payoff1 a1 a2

/-- A weakly dominant action for Player 2. -/
def WeaklyDominant2
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a2 : Action2) : Prop :=
  ∀ a1 alternative2,
    G.payoff2 a1 alternative2 ≤ G.payoff2 a1 a2

/-- A strictly dominant action for Player 1: strictly better than every other
action against every action of Player 2. -/
def StrictlyDominant1
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) : Prop :=
  ∀ a2 alternative1, alternative1 ≠ a1 →
    G.payoff1 alternative1 a2 < G.payoff1 a1 a2

/-- A strictly dominant action for Player 2. -/
def StrictlyDominant2
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a2 : Action2) : Prop :=
  ∀ a1 alternative2, alternative2 ≠ a2 →
    G.payoff2 a1 alternative2 < G.payoff2 a1 a2

/--
Profile `(a1, a2)` Pareto-dominates profile `(b1, b2)`: both players are at
least as well off, and at least one is strictly better off.
-/
def ParetoDominates
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (a2 : Action2)
    (b1 : Action1) (b2 : Action2) : Prop :=
  G.payoff1 b1 b2 ≤ G.payoff1 a1 a2 ∧
  G.payoff2 b1 b2 ≤ G.payoff2 a1 a2 ∧
  (G.payoff1 b1 b2 < G.payoff1 a1 a2 ∨
   G.payoff2 b1 b2 < G.payoff2 a1 a2)

/-- Strict dominance implies weak dominance for Player 1. -/
theorem StrictlyDominant1.weak
    {Action1 Action2 : Type}
    {G : NormalFormGame Action1 Action2} {a1 : Action1}
    (h : StrictlyDominant1 G a1) :
    WeaklyDominant1 G a1 := by
  intro a2 alternative1
  by_cases hne : alternative1 = a1
  · subst hne
    exact Int.le_refl _
  · exact Int.le_of_lt (h a2 alternative1 hne)

/-- Strict dominance implies weak dominance for Player 2. -/
theorem StrictlyDominant2.weak
    {Action1 Action2 : Type}
    {G : NormalFormGame Action1 Action2} {a2 : Action2}
    (h : StrictlyDominant2 G a2) :
    WeaklyDominant2 G a2 := by
  intro a1 alternative2
  by_cases hne : alternative2 = a2
  · subst hne
    exact Int.le_refl _
  · exact Int.le_of_lt (h a1 alternative2 hne)

/--
If both players choose weakly dominant actions,
the resulting profile is a Nash equilibrium.
-/
theorem dominant_actions_form_nash
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (a2 : Action2)
    (h1 : WeaklyDominant1 G a1)
    (h2 : WeaklyDominant2 G a2) :
    Nash G a1 a2 := by
  constructor
  · intro alternative1
    exact h1 a2 alternative1
  · intro alternative2
    exact h2 a1 alternative2

/--
If both players have strictly dominant actions, their profile is the
*unique* Nash equilibrium.
-/
theorem strictly_dominant_actions_unique_nash
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (a2 : Action2)
    (h1 : StrictlyDominant1 G a1)
    (h2 : StrictlyDominant2 G a2) :
    Nash G a1 a2 ∧
      ∀ b1 b2, Nash G b1 b2 → b1 = a1 ∧ b2 = a2 := by
  refine ⟨dominant_actions_form_nash G a1 a2 h1.weak h2.weak, ?_⟩
  intro b1 b2 ⟨hb1, hb2⟩
  constructor
  · by_cases hne : b1 = a1
    · exact hne
    · have hlt := h1 b2 b1 hne
      have hle := hb1 a1
      omega
  · by_cases hne : b2 = a2
    · exact hne
    · have hlt := h2 b1 b2 hne
      have hle := hb2 a2
      omega

end SunTzu.GameTheory
