import SunTzu.GameTheory.Basic

namespace SunTzu.GameTheory

/-!
Sequential games are modelled on top of `NormalFormGame` without a second game
type.

Player 1 moves first. Player 2 observes Player 1's action and then replies.
The outcome payoffs are the payoffs of an ordinary `NormalFormGame`; only the
information structure differs. In the induced normal form, a strategy for
Player 2 is a function `Action1 → Action2` (a reply to every possible first
move), so `Nash`, best responses and dominance apply unchanged.

Scope: one move per player. Multi-stage and repeated games would need a game
tree and are not covered here.
-/

/-- The strategic form of the sequential game in which Player 1 moves first and
Player 2 observes that move. -/
def toNormalForm
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2) :
    NormalFormGame Action1 (Action1 → Action2) where
  payoff1 := fun a1 s2 => G.payoff1 a1 (s2 a1)
  payoff2 := fun a1 s2 => G.payoff2 a1 (s2 a1)

/--
Subgame-perfect equilibrium of the sequential game: a Nash equilibrium of the
induced normal form in which Player 2 also replies optimally to *every* first
move, including those that are never played. This rules out non-credible
threats.
-/
def SubgamePerfect
    {Action1 Action2 : Type}
    (G : NormalFormGame Action1 Action2)
    (a1 : Action1) (s2 : Action1 → Action2) : Prop :=
  Nash (toNormalForm G) a1 s2 ∧
  ∀ b1, BestResponse2 G b1 (s2 b1)

/-- Every subgame-perfect equilibrium is a Nash equilibrium of the induced
normal form. The converse is false; see the deterrence example in
`Chapter03Games`. -/
theorem SubgamePerfect.nash
    {Action1 Action2 : Type}
    {G : NormalFormGame Action1 Action2}
    {a1 : Action1} {s2 : Action1 → Action2}
    (h : SubgamePerfect G a1 s2) :
    Nash (toNormalForm G) a1 s2 :=
  h.1

end SunTzu.GameTheory
