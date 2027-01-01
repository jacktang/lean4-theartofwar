/-!
# Chapter 9 — 行軍 (The Army on the March)

Reading signs: "birds rising from the trees means an ambush; startled beasts
mean an attack."  Hidden state: hostile (`H`) or calm (`C`), with prior weights
`a : n`.  A sign (a "signal") appears with weight `t` when hostile and weight
`c` when calm, out of a common total `D` (so `t/D` is the hit rate and `c/D`
the false-positive rate).  All arithmetic is on integer weights; no division.

Proven: independent signs accumulate (`evidence_accumulates`, `odds_grow`);
a sign is useful exactly when `n*c*w < a*t*(L-w)` (`follow_beats_ignore_iff`).
Challenged: perfectly correlated signs counted as independent flip the
decision (`correlated_overcount`); a manipulable sign is worthless or reversed
(`manipulated_sign_useless`, `reversed_sign_lowers_belief`); false positives
can make following a sign worse than ignoring it (`false_positives_hurt`).
-/
namespace SunTzu.Chapter09

/-! ## Belief update from independent signs -/

/-- Unnormalised posterior weight of "hostile" after `k` independent signs. -/
def postH (a t k : Nat) : Nat := a * t ^ k

/-- Unnormalised posterior weight of "calm" after `k` independent signs. -/
def postC (n c k : Nat) : Nat := n * c ^ k

/-- A sign that is more likely under hostility than calm (`c < t`) moves belief
towards hostility: after `k ≥ 1` signs, hostile outweighs calm by more than the
prior ratio does.  (Cross-multiplied form of the odds comparison.) -/
theorem evidence_accumulates (a n t c k : Nat) (hc : c < t) (ha : 0 < a) (hn : 0 < n)
    (hk : k ≠ 0) : postC n c k * a < postH a t k * n := by
  unfold postC postH
  have h1 : c ^ k < t ^ k := Nat.pow_lt_pow_left hc hk
  have h2 : 0 < a * n := Nat.mul_pos ha hn
  calc n * c ^ k * a = (a * n) * c ^ k := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ < (a * n) * t ^ k := Nat.mul_lt_mul_of_pos_left h1 h2
    _ = a * t ^ k * n := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Each further independent sign strengthens the case for hostility: the
likelihood ratio `(t/c)^k` is increasing in `k` (cross-multiplied). -/
theorem odds_grow (t c k : Nat) (hc : c < t) (hc0 : 0 < c) :
    t ^ k * c ^ (k + 1) < t ^ (k + 1) * c ^ k := by
  have hp : 0 < t ^ k * c ^ k := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hc0)
  have h := Nat.mul_lt_mul_of_pos_left hc hp
  calc t ^ k * c ^ (k + 1) = (t ^ k * c ^ k) * c := by
        rw [Nat.pow_succ]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ < (t ^ k * c ^ k) * t := h
    _ = t ^ (k + 1) * c ^ k := by
        rw [Nat.pow_succ]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-! ## Challenge 1: correlated signs -/

/-- Prior 1 : 9 for hostility; each sign has likelihood weights 3 : 1.  One
sign is not enough to believe in an ambush. -/
theorem one_sign_not_enough : postH 1 3 1 < postC 9 1 1 := by decide

/-- But three signs that are all caused by the same thing (one deer startling
the birds, the dust and the noise) and are counted as independent *are* enough
to flip the belief.  The commander "sees" three signs, but holds only one piece
of evidence. -/
theorem correlated_overcount :
    postC 9 1 3 < postH 1 3 3 ∧ postH 1 3 1 < postC 9 1 1 := by decide

/-! ## Challenge 2: manipulated signs (兵者，詭道也)

The enemy controls the sign.  If it can show the sign as readily when calm as
when hostile (`c = t`), the sign carries no evidence; if it shows it more
readily when calm (`t < c`, a decoy or feint), seeing it lowers the belief in
hostility. -/

theorem manipulated_sign_useless (a n t : Nat) :
    postH a t 1 * n = a * postC n t 1 := by
  unfold postH postC
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.pow_one]

theorem reversed_sign_lowers_belief (a n t c : Nat) (ha : 0 < a) (hn : 0 < n)
    (h : t < c) : postH a t 1 * n < a * postC n c 1 := by
  unfold postH postC
  have h2 : 0 < a * n := Nat.mul_pos ha hn
  have := Nat.mul_lt_mul_of_pos_left h h2
  simp only [Nat.pow_one] at *
  calc a * t * n = a * n * t := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ < a * n * c := this
    _ = a * (n * c) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-! ## Challenge 3: false positives

Reacting to a sign costs `w` (a needless withdrawal); not reacting to a real
ambush costs `L`.  `D` is the common total weight, so hostile shows the sign
with weight `t` and calm with weight `c`.  Losses are scaled by the weights. -/

def followLoss (a n t c w L D : Int) : Int := a * (t * w + (D - t) * L) + n * c * w

def ignoreLoss (a _n _t _c _w L D : Int) : Int := a * D * L

/-- Exact condition for a sign to be worth following: the expected cost of
needless alarms, `n·c·w`, must be below the expected gain from catching real
ambushes, `a·t·(L − w)`. -/
theorem follow_beats_ignore_iff (a n t c w L D : Int) :
    followLoss a n t c w L D < ignoreLoss a n t c w L D ↔ n * c * w < a * t * (L - w) := by
  unfold followLoss ignoreLoss
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega

/-- Prior 1 : 9, `w = 3`, `L = 10`, `D = 10`.  A sign with 8/10 hits and 1/10
false alarms is worth following … -/
theorem good_sign_helps :
    followLoss 1 9 8 1 3 10 10 < ignoreLoss 1 9 8 1 3 10 10 := by decide

/-- … but the same hit rate with 5/10 false alarms is worse than ignoring the
sign altogether (loss 179 against 100): a noisy sign is worse than none. -/
theorem false_positives_hurt :
    ignoreLoss 1 9 8 5 3 10 10 < followLoss 1 9 8 5 3 10 10 := by decide

end SunTzu.Chapter09
