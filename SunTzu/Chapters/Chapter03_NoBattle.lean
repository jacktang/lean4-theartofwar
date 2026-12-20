namespace SunTzu.Chapter03

/-- A minimal payoff model: larger natural-number payoff is preferred. -/
def PeacePreferred (peacePayoff conflictPayoff : Nat) : Prop :=
  conflictPayoff < peacePayoff

/-- Under this payoff model, peace is preferred exactly when its payoff
    is strictly greater than the payoff of conflict. -/
theorem peace_is_preferred_when_its_payoff_is_higher
    (peacePayoff conflictPayoff : Nat)
    (h : conflictPayoff < peacePayoff) :
    PeacePreferred peacePayoff conflictPayoff := by
  exact h

/-- Counterexample to an unconditional reading of "winning without fighting":
    if the modeled peaceful outcome has lower payoff, it is not preferred. -/
theorem peace_is_not_always_the_best_option :
    ¬ PeacePreferred 2 5 := by
  decide

end SunTzu.Chapter03
