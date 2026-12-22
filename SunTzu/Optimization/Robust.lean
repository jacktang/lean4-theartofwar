import SunTzu.Foundations.Decision

namespace SunTzu.Optimization

open SunTzu.Decision

/-!
Robust decision criteria for a `Decision.Problem`, stated without a prior:

* `Guarantees`: an action's payoff is at least `v` in every state (a security
  level).
* `IsMaximin`: the best security level.
* `MaxRegretAtMost`: in every state, no alternative beats the action by more
  than `r`.

Convention: payoffs are integers and larger is better; "loss" means a negative
payoff.
-/

/-- Action `a` yields at least `v` in every state. -/
def Guarantees {State Action : Type}
    (P : Problem State Action) (a : Action) (v : Int) : Prop :=
  ∀ s, v ≤ P.payoff s a

/-- `a` is a maximin action with security level `v`: it guarantees `v`, and no
action guarantees more. -/
def IsMaximin {State Action : Type}
    (P : Problem State Action) (a : Action) (v : Int) : Prop :=
  Guarantees P a v ∧ ∀ a' v', Guarantees P a' v' → v' ≤ v

/-- In every state, every alternative is at most `r` better than `a`. -/
def MaxRegretAtMost {State Action : Type}
    (P : Problem State Action) (a : Action) (r : Int) : Prop :=
  ∀ s a', P.payoff s a' ≤ P.payoff s a + r

/-- A guarantee can be weakened. -/
theorem Guarantees.mono {State Action : Type}
    {P : Problem State Action} {a : Action} {v w : Int}
    (h : Guarantees P a v) (hw : w ≤ v) : Guarantees P a w :=
  fun s => Int.le_trans hw (h s)

end SunTzu.Optimization
