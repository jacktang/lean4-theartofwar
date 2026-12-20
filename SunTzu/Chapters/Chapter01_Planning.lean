import SunTzu.Foundations.Knowledge

namespace SunTzu.Chapter01

/-- A plan is feasible when its resource cost fits the available budget. -/
def Feasible (budget cost : Nat) : Prop :=
  cost ≤ budget

/-- If a plan is feasible, its cost is within the stated budget.
    This is a specification theorem, not an empirical claim about warfare. -/
theorem feasible_plan_respects_budget
    (budget cost : Nat)
    (h : Feasible budget cost) :
    cost ≤ budget := by
  exact h

/-- A concrete counterexample to the claim that every attractive plan
    is feasible: a plan costing 8 exceeds a budget of 5. -/
theorem an_over_budget_plan_is_not_feasible :
    ¬ Feasible 5 8 := by
  unfold Feasible
  decide

end SunTzu.Chapter01
