import SunTzu.GameTheory.Basic
import SunTzu.GameTheory.Sequential
import SunTzu.GameTheory.Mixed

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

/-- Helper: a non-negative factor times a positive factor is non-positive only if it is 0. -/
theorem nz (x y : Int) (hx : 0 ≤ x) (hy : 0 < y) (h : x * y ≤ 0) : x = 0 := by
  by_cases h0 : x = 0
  · exact h0
  · have hpos : 0 < x := by omega
    have := Int.mul_pos hpos hy
    omega

/-- Algebra behind `mixed_equilibrium_unique`: the four equilibrium inequalities force equal weights. -/
theorem front_key (a b c d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm1 : 0 < a + b) (hm2 : 0 < c + d)
    (h1l : (a + b) * (-c + d) ≤ a * (-c + d) + b * (c + -d))
    (h1r : (a + b) * (c + -d) ≤ a * (-c + d) + b * (c + -d))
    (h2l : (c + d) * (a + -b) ≤ c * (a + -b) + d * (-a + b))
    (h2r : (c + d) * (-a + b) ≤ c * (a + -b) + d * (-a + b)) :
    a = b ∧ c = d := by
  simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm] at h1l h1r h2l h2r
  have k1 : 0 ≤ b * c - b * d := by omega
  have k2 : a * c - a * d ≤ 0 := by omega
  have k3 : a * d - b * d ≤ 0 := by omega
  have k4 : 0 ≤ a * c - b * c := by omega
  have ms : ∀ x y z : Int, x * (y - z) = x * y - x * z := fun x y z => Int.mul_sub x y z
  have hcd : c = d := by
    rcases Int.lt_trichotomy c d with hlt | heq | hgt
    · have hb0 : b = 0 :=
        nz b (d - c) hb (by omega) (by have := ms b d c; omega)
      have ha0 : 0 < a := by omega
      rw [hb0] at k3
      have hd0 : d = 0 := nz d a hd ha0 (by have := Int.mul_comm d a; omega)
      omega
    · exact heq
    · have ha0 : a = 0 :=
        nz a (c - d) ha (by omega) (by have := ms a c d; omega)
      have hb0 : 0 < b := by omega
      rw [ha0] at k4
      have hc0 : c = 0 := nz c b hc hb0 (by have := Int.mul_comm c b; omega)
      omega
  refine ⟨?_, hcd⟩
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · have hc0 : c = 0 :=
      nz c (b - a) hc (by omega)
        (by have h1 := ms c b a; have h2 := Int.mul_comm c b
            have h3 := Int.mul_comm c a; omega)
    omega
  · exact heq
  · have hd0 : d = 0 :=
      nz d (a - b) hd (by omega)
        (by have h1 := ms d a b; have h2 := Int.mul_comm d a
            have h3 := Int.mul_comm d b; omega)
    omega

/-! ## 4. The mixed equilibrium of the front game

By `no_pure_equilibrium` there is no pure equilibrium. With mixed strategies
(`SunTzu.GameTheory.Mixed`) there is exactly one: both sides choose each front
with equal weight. This is 無形 made precise: the only stable way to attack is
to be unpredictable. -/

instance : FiniteActions Front where
  all := [.left, .right]
  complete := by
    intro a
    cases a <;> simp

/-- Both sides choosing each front with equal weight is a mixed equilibrium. -/
theorem equal_mix_is_mixed_equilibrium :
    MixedNash FrontGame (fun _ => 1) (fun _ => 1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro a1
    cases a1 <;> decide
  · intro a2
    cases a2 <;> decide

/-- Its value is 0 for both players: concealment turns the visible-attack
outcome (-1 for the attacker, `visible_attack_loses`) into a fair game. -/
theorem equal_mix_value_is_zero :
    mixed1 FrontGame (fun _ => 1) (fun _ => 1) = 0 ∧
    mixed2 FrontGame (fun _ => 1) (fun _ => 1) = 0 := by
  decide

/-- Uniqueness: in every mixed equilibrium each side chooses both fronts with
equal weight. Any bias is exploitable, so predictability has a price. -/
theorem mixed_equilibrium_unique (m1 m2 : Mix Front)
    (h : MixedNash FrontGame m1 m2) :
    m1 .left = m1 .right ∧ m2 .left = m2 .right := by
  have hp1 := h.pos1
  have hp2 := h.pos2
  have h1l := h.br1 .left
  have h1r := h.br1 .right
  have h2l := h.br2 .left
  have h2r := h.br2 .right
  simp [mass, pure1, pure2, mixed1, mixed2, FiniteActions.all, FrontGame,
    defendersAt, attackerForce, defenderForce] at hp1 hp2 h1l h1r h2l h2r
  have := front_key (m1 .left) (m1 .right) (m2 .left) (m2 .right)
    (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
    (Int.ofNat_nonneg _) (by omega) (by omega) h1l h1r h2l h2r
  omega

end SunTzu.Chapter06
