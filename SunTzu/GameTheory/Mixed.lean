import SunTzu.GameTheory.Basic

namespace SunTzu.GameTheory

/-!
Mixed strategies for two-player finite games, without rationals.

A mixed strategy is an *unnormalised* weight function `A → Nat`; its
probabilities are `weight / mass`. All comparisons are cross-multiplied, so
only integer arithmetic is needed.

* `pure1 G a1 m2` is Player 1's payoff from the pure action `a1` against `m2`,
  scaled by `mass m2`.
* `mixed1 G m1 m2` is Player 1's expected payoff, scaled by `mass m1 * mass m2`.

`MixedNash` only checks deviations to *pure* actions. That is sufficient: the
expected payoff of any mixed deviation is a weighted average of the pure ones,
so it cannot beat the best pure deviation.
-/

/-- A game's action type with an explicit complete list of actions. -/
class FiniteActions (A : Type) where
  all : List A
  complete : ∀ a, a ∈ all

/-- Unnormalised mixed strategy: non-negative integer weights. -/
abbrev Mix (A : Type) := A → Nat

variable {A1 A2 : Type} [FiniteActions A1] [FiniteActions A2]

/-- Total weight of a mixed strategy. -/
def mass {A : Type} [FiniteActions A] (m : Mix A) : Nat :=
  ((FiniteActions.all : List A).map m).sum

/-- Player 1's payoff from pure `a1` against `m2`, scaled by `mass m2`. -/
def pure1 (G : NormalFormGame A1 A2) (a1 : A1) (m2 : Mix A2) : Int :=
  ((FiniteActions.all : List A2).map
    fun a2 => (m2 a2 : Int) * G.payoff1 a1 a2).sum

/-- Player 2's payoff from pure `a2` against `m1`, scaled by `mass m1`. -/
def pure2 (G : NormalFormGame A1 A2) (m1 : Mix A1) (a2 : A2) : Int :=
  ((FiniteActions.all : List A1).map
    fun a1 => (m1 a1 : Int) * G.payoff2 a1 a2).sum

/-- Player 1's expected payoff, scaled by `mass m1 * mass m2`. -/
def mixed1 (G : NormalFormGame A1 A2) (m1 : Mix A1) (m2 : Mix A2) : Int :=
  ((FiniteActions.all : List A1).map
    fun a1 => (m1 a1 : Int) * pure1 G a1 m2).sum

/-- Player 2's expected payoff, scaled by `mass m1 * mass m2`. -/
def mixed2 (G : NormalFormGame A1 A2) (m1 : Mix A1) (m2 : Mix A2) : Int :=
  ((FiniteActions.all : List A2).map
    fun a2 => (m2 a2 : Int) * pure2 G m1 a2).sum

/-- A mixed-strategy Nash equilibrium: both mixtures have positive mass, and no
pure deviation is strictly profitable. -/
structure MixedNash (G : NormalFormGame A1 A2) (m1 : Mix A1) (m2 : Mix A2) :
    Prop where
  pos1 : 0 < mass m1
  pos2 : 0 < mass m2
  br1 : ∀ a1, (mass m1 : Int) * pure1 G a1 m2 ≤ mixed1 G m1 m2
  br2 : ∀ a2, (mass m2 : Int) * pure2 G m1 a2 ≤ mixed2 G m1 m2

end SunTzu.GameTheory
