namespace SunTzu.Chapter08

/-- Two possible environments and two possible actions.
    Matching the action to the environment yields payoff 1; otherwise 0. -/
def Payoff (environment action : Bool) : Nat :=
  if environment = action then 1 else 0

/-- An adaptive policy observes the environment and chooses the matching
    action. -/
def AdaptivePolicy (environment : Bool) : Bool :=
  environment

/-- A fixed policy always chooses the same action, regardless of context. -/
def FixedPolicy (chosenAction : Bool) (_environment : Bool) : Bool :=
  chosenAction

theorem adaptive_policy_succeeds_in_each_environment
    (environment : Bool) :
    Payoff environment (AdaptivePolicy environment) = 1 := by
  simp [Payoff, AdaptivePolicy]

/-- No single fixed action succeeds in both possible environments.
    This is a tiny formal example of why context-sensitive adaptation can
    outperform a rigid policy. -/
theorem no_fixed_policy_succeeds_in_both_environments
    (chosenAction : Bool) :
    ¬ (Payoff false (FixedPolicy chosenAction false) = 1 ∧
       Payoff true (FixedPolicy chosenAction true) = 1) := by
  cases chosenAction <;> simp [Payoff, FixedPolicy]

end SunTzu.Chapter08
