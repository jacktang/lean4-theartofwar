namespace SunTzu.GameTheory

/-- A two-player normal-form game. -/
structure NormalFormGame (Action1 Action2 : Type) where
  payoff1 : Action1 → Action2 → Nat
  payoff2 : Action1 → Action2 → Nat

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

end SunTzu.GameTheory