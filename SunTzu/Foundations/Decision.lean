namespace SunTzu.Decision

/-!
A minimal single-agent decision model, used to ask what information is worth.

* A world has a *state*; the agent picks an *action*; payoffs are integers.
* Information is a *signal function* `State → Signal`: the agent sees only the
  signal, so a policy is a function `Signal → Action`.
* The prior is a list of states with natural-number weights (an unnormalised
  prior), so no rationals or Mathlib are needed.

Single-agent scope: nothing here involves an opponent who reacts to what the
agent knows. See `SunTzu.Chapter06` for why that matters.
-/

/-- A one-shot decision problem: the payoff of an action in a state. -/
structure Problem (State Action : Type) where
  payoff : State → Action → Int

/-- Weighted value of acting on a signal with a policy: the sum over states of
`weight × payoff`. -/
def value {State Action Signal : Type}
    (P : Problem State Action) (states : List State) (weight : State → Nat)
    (signal : State → Signal) (policy : Signal → Action) : Int :=
  (states.map fun s => (weight s : Int) * P.payoff s (policy (signal s))).sum

/-- A policy is optimal for a signal when no other policy has higher value. -/
def IsOptimal {State Action Signal : Type}
    (P : Problem State Action) (states : List State) (weight : State → Nat)
    (signal : State → Signal) (policy : Signal → Action) : Prop :=
  ∀ policy', value P states weight signal policy' ≤
    value P states weight signal policy

/--
Information never hurts a single decision-maker: if `coarse` can be computed
from `fine` (`coarse s = f (fine s)`), every policy on the coarse signal is
matched in value by some policy on the fine signal.
-/
theorem refinement_never_hurts
    {State Action Signal Signal' : Type}
    (P : Problem State Action) (states : List State) (weight : State → Nat)
    (coarse : State → Signal) (fine : State → Signal')
    (f : Signal' → Signal) (h : ∀ s, coarse s = f (fine s))
    (policy : Signal → Action) :
    ∃ policy' : Signal' → Action,
      value P states weight fine policy' =
        value P states weight coarse policy := by
  refine ⟨fun x => policy (f x), ?_⟩
  simp [value, h]

/-- Knowing the state exactly is at least as good as any other signal. -/
theorem full_information_never_hurts
    {State Action Signal : Type}
    (P : Problem State Action) (states : List State) (weight : State → Nat)
    (signal : State → Signal) (policy : Signal → Action) :
    ∃ policy' : State → Action,
      value P states weight (fun s => s) policy' =
        value P states weight signal policy :=
  refinement_never_hurts P states weight signal (fun s => s) signal
    (fun _ => rfl) policy

/-- Optimal value is monotone in information. -/
theorem optimal_value_monotone
    {State Action Signal Signal' : Type}
    (P : Problem State Action) (states : List State) (weight : State → Nat)
    (coarse : State → Signal) (fine : State → Signal')
    (f : Signal' → Signal) (h : ∀ s, coarse s = f (fine s))
    (πc : Signal → Action) (πf : Signal' → Action)
    (hf : IsOptimal P states weight fine πf) :
    value P states weight coarse πc ≤ value P states weight fine πf := by
  obtain ⟨π', hπ'⟩ :=
    refinement_never_hurts P states weight coarse fine f h πc
  rw [← hπ']
  exact hf π'

end SunTzu.Decision
