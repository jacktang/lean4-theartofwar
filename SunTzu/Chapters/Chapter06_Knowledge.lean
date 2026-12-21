import SunTzu.GameTheory.Basic
import SunTzu.GameTheory.Sequential

namespace SunTzu.Chapter06

open SunTzu.GameTheory

/-!
# Chapter 6 — 虛實 (Weak Points and Strong)

The knowledge ladder 知彼知己 lives in `SunTzu.Knowledge`. This chapter models
what 虛實 is actually about:

* 我專為一，敵分為十，是以十攻其一 — concentration beats dispersion.
* 形人而我無形 — make the enemy visible while staying formless.
* 兵之形，避實而擊虛 — avoid the strong, strike the weak.

Scope: pure strategies, one move per player. Mixed strategies are *not*
implemented; where unpredictability matters, we prove that no pure equilibrium
exists and give an explicit equal-mix guarantee instead.
-/

/-! ## 1. 我專敵分: concentration beats dispersion -/

/-- A battle at one front: the attacker wins only with strictly more force. -/
def AttackerWins (attackers defenders : Nat) : Prop :=
  defenders < attackers

/-- A force `F`, concentrated on one front, beats an enemy of total strength
`eL + eR` split over two fronts whenever `F` exceeds half the enemy total, even
if `F` is smaller than the enemy total: attack the weaker front. -/
theorem concentration_beats_dispersion
    (F eL eR : Nat) (h : eL + eR < 2 * F) :
    AttackerWins F eL ∨ AttackerWins F eR := by
  unfold AttackerWins
  omega

/-- Outnumbered 6 to 8, the concentrated side still beats any split of the
larger force over two fronts. -/
theorem outnumbered_but_wins :
    6 < 8 ∧ ∀ eL eR, eL + eR = 8 → AttackerWins 6 eL ∨ AttackerWins 6 eR := by
  refine ⟨by decide, ?_⟩
  intro eL eR h
  exact concentration_beats_dispersion 6 eL eR (by omega)

/-- Boundary: the enemy can still hold if it splits evenly and the attacker
has no more than half of its total. -/
theorem even_split_holds_against_half_strength
    (F eL eR : Nat) (hsplit : eL = eR) (h : 2 * F ≤ eL + eR) :
    ¬ AttackerWins F eL ∧ ¬ AttackerWins F eR := by
  unfold AttackerWins
  omega

/-- Boundary: concentration does not help if the enemy has concentrated at
the point of attack. -/
theorem concentrated_defence_holds (F E : Nat) (h : F ≤ E) :
    ¬ AttackerWins F E := by
  unfold AttackerWins
  omega

/-! ## 2. 形人而我無形: why the attacker must be unpredictable -/

inductive Front where
  | left
  | right
deriving DecidableEq

/-- The attacker concentrates 6 units on one front. -/
def attackerForce : Nat := 6

/-- The defender has 8 units and concentrates them all on one front. (By
`concentration_beats_dispersion`, splitting them would lose.) -/
def defenderForce : Nat := 8

/-- Defenders present at front `f` when the defender concentrates on `d`. -/
def defendersAt (d f : Front) : Nat :=
  if f = d then defenderForce else 0

/-- The front game. The attacker picks a front to hit; the defender picks a
front to hold. Payoffs are derived from the battle rule. -/
def FrontGame : NormalFormGame Front Front where
  payoff1 := fun a d => if defendersAt d a < attackerForce then 1 else -1
  payoff2 := fun a d => if defendersAt d a < attackerForce then -1 else 1

theorem frontGame_table :
    FrontGame.payoff1 .left .left = -1 ∧ FrontGame.payoff1 .left .right = 1 ∧
    FrontGame.payoff1 .right .left = 1 ∧ FrontGame.payoff1 .right .right = -1 := by
  decide

/-- No pure-strategy equilibrium exists: whatever front the attacker commits to,
the defender wants to meet it, and whatever front the defender holds, the
attacker wants to hit the other. -/
theorem no_pure_equilibrium : ∀ a d, ¬ Nash FrontGame a d := by
  intro a d ⟨h1, h2⟩
  cases a <;> cases d <;>
    first
    | exact absurd (h1 .left) (by decide)
    | exact absurd (h1 .right) (by decide)
    | exact absurd (h2 .left) (by decide)
    | exact absurd (h2 .right) (by decide)

/-- Visible commitment loses: if the defender observes the attacker's front,
every subgame-perfect outcome costs the attacker the battle. -/
theorem visible_attack_loses :
    ∀ a s2, SubgamePerfect FrontGame a s2 →
      FrontGame.payoff1 a (s2 a) = -1 := by
  intro a s2 h
  have hbr := h.2 a
  cases a
  · cases hd : s2 .left
    · decide
    · rw [hd] at hbr; exact absurd (hbr .left) (by decide)
  · cases hd : s2 .right
    · rw [hd] at hbr; exact absurd (hbr .right) (by decide)
    · decide

/-- Non-vacuity: a subgame-perfect equilibrium of the visible game exists (the
defender meets the attack wherever it lands). -/
theorem visible_attack_equilibrium_exists :
    ∃ a s2, SubgamePerfect FrontGame a s2 := by
  refine ⟨.left, fun f => f, ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro alt
    cases alt <;> decide
  · intro alt
    cases h : alt .left <;> simp [toNormalForm, h] <;> decide
  · intro b1 alt
    cases b1 <;> cases alt <;> decide

/-- Concealment has a value. Equal mixing is a certificate: for every opposing
choice, the attacker's two payoffs cancel, so a 50/50 mix has expected payoff
0, and the same holds for the defender. Seen attacks get -1; unseen, mixed
attacks guarantee 0. -/
theorem equal_mix_guarantee :
    (∀ d, FrontGame.payoff1 .left d + FrontGame.payoff1 .right d = 0) ∧
    (∀ a, FrontGame.payoff2 a .left + FrontGame.payoff2 a .right = 0) := by
  constructor <;> intro x <;> cases x <;> decide

/-! ## 3. 避實而擊虛: an apparent weakness can be bait -/

inductive Strike where
  | attack
  | hold

inductive Posture where
  | genuine   -- the weakness is real
  | bait      -- the weakness is displayed to draw the attacker in

/-- Attacking a genuine weakness pays 2; attacking bait costs 3 (ambush);
holding pays nothing. The defender's payoffs are the negation (zero-sum). -/
def BaitGame : NormalFormGame Strike Posture where
  payoff1 := fun s p =>
    match s, p with
    | .attack, .genuine => 2
    | .attack, .bait => -3
    | .hold, _ => 0
  payoff2 := fun s p =>
    match s, p with
    | .attack, .genuine => -2
    | .attack, .bait => 3
    | .hold, _ => 0

/-- Against a genuine weakness, attacking is the best response: 避實擊虛 works
when the weakness is real. -/
theorem attack_best_against_genuine :
    BestResponse1 BaitGame .attack .genuine := by
  intro alt
  cases alt <;> decide

/-- ...but attacking the apparent weakness is not dominant. -/
theorem attack_not_dominant : ¬ WeaklyDominant1 BaitGame .attack := by
  intro h
  exact absurd (h .bait .hold) (by decide)

/-- Attacking the apparent weakness is never part of a pure equilibrium: a
defender who can bait makes the attack unprofitable. -/
theorem attack_never_in_equilibrium : ∀ p, ¬ Nash BaitGame .attack p := by
  intro p ⟨h1, h2⟩
  cases p
  · exact absurd (h2 .bait) (by decide)
  · exact absurd (h1 .hold) (by decide)

/-- The equilibrium is: the weakness is bait and the attacker holds. -/
theorem hold_bait_is_nash : Nash BaitGame .hold .bait := by
  constructor
  · intro alt
    cases alt <;> decide
  · intro alt
    cases alt <;> decide

end SunTzu.Chapter06
