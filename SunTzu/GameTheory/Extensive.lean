import Mathlib.Tactic

/-!
# Extensive-form games (perfect information)

A game tree where players move in turn; strategies are history-based, and
`IsSPE` is subgame perfection.  Backward induction (`Tree.bi`) is proved to
produce a subgame-perfect profile whose outcome is the computed value.
Ties are broken in favour of the later action in the list.
-/
namespace SunTzu.GameTheory.Extensive

inductive Player | one | two

def Player.pay : Player → Int × Int → Int
  | .one, p => p.1
  | .two, p => p.2

inductive Tree (A : Type) where
  | leaf : Int → Int → Tree A
  | node : Player → List A → (A → Tree A) → Tree A

variable {A : Type}

/-- A (pure) strategy profile reads the history of actions played so far in the
current subgame (head = first action). -/
abbrev Profile (A : Type) := List A → A

def shift (σ : Profile A) (b : A) : Profile A := fun h => σ (b :: h)

def Tree.outcome : Tree A → Profile A → Int × Int
  | .leaf u1 u2, _ => (u1, u2)
  | .node _ _ next, σ => (next (σ [])).outcome (shift σ (σ []))

def Tree.WF : Tree A → Prop
  | .leaf _ _ => True
  | .node _ acts next => acts ≠ [] ∧ ∀ a ∈ acts, (next a).WF

def Tree.IsSPE : Tree A → Profile A → Prop
  | .leaf _ _, _ => True
  | .node p acts next, σ =>
      σ [] ∈ acts ∧
      (∀ b ∈ acts, p.pay ((next b).outcome (shift σ b)) ≤
          p.pay ((next (σ [])).outcome (shift σ (σ [])))) ∧
      ∀ b ∈ acts, (next b).IsSPE (shift σ b)

/-- Maximiser over a list; the later element wins ties. -/
def argmaxBy (f : A → Int) : A → List A → A
  | best, [] => best
  | best, a :: as => if f best ≤ f a then argmaxBy f a as else argmaxBy f best as

theorem argmaxBy_mem (f : A → Int) :
    ∀ (as : List A) (best : A), argmaxBy f best as ∈ best :: as := by
  intro as
  induction as with
  | nil => intro best; simp [argmaxBy]
  | cons a as ih =>
    intro best
    by_cases h : f best ≤ f a
    · simp only [argmaxBy, if_pos h]
      have := ih a
      simp only [List.mem_cons] at this ⊢
      tauto
    · simp only [argmaxBy, if_neg h]
      have := ih best
      simp only [List.mem_cons] at this ⊢
      tauto

theorem argmaxBy_max (f : A → Int) :
    ∀ (as : List A) (best : A), ∀ b ∈ best :: as, f b ≤ f (argmaxBy f best as) := by
  intro as
  induction as with
  | nil => intro best b hb; simp at hb; subst hb; simp [argmaxBy]
  | cons a as ih =>
    intro best b hb
    by_cases h : f best ≤ f a
    · simp only [argmaxBy, if_pos h]
      simp only [List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · subst hb; exact Int.le_trans h (ih a a (by simp))
      · subst hb; exact ih b b (by simp)
      · exact ih a b (by simp [hb])
    · simp only [argmaxBy, if_neg h]
      simp only [List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · subst hb; exact ih b b (by simp)
      · subst hb; exact Int.le_trans (Int.le_of_lt (Int.not_le.mp h)) (ih best best (by simp))
      · exact ih best b (by simp [hb])

variable [Inhabited A]

def pick (p : Player) (acts : List A) (v : A → Int × Int) : A :=
  argmaxBy (fun a => p.pay (v a)) (acts.headD default) acts

def Tree.val : Tree A → Int × Int
  | .leaf u1 u2 => (u1, u2)
  | .node p acts next => (next (pick p acts (fun a => (next a).val))).val

def Tree.bi : Tree A → Profile A
  | .leaf _ _ => fun _ => default
  | .node p acts next => fun h =>
      match h with
      | [] => pick p acts (fun a => (next a).val)
      | a :: h' => (next a).bi h'

theorem pick_mem (p : Player) (acts : List A) (v : A → Int × Int) (h : acts ≠ []) :
    pick p acts v ∈ acts := by
  unfold pick
  have := argmaxBy_mem (fun a => p.pay (v a)) acts (acts.headD default)
  cases acts with
  | nil => exact absurd rfl h
  | cons x xs =>
    simp only [List.headD_cons, List.mem_cons] at this ⊢
    tauto

theorem pick_max (p : Player) (acts : List A) (v : A → Int × Int) (h : acts ≠ []) :
    ∀ b ∈ acts, p.pay (v b) ≤ p.pay (v (pick p acts v)) := by
  unfold pick
  intro b hb
  have := argmaxBy_max (fun a => p.pay (v a)) acts (acts.headD default) b
  cases acts with
  | nil => exact absurd rfl h
  | cons x xs => exact this (by simpa using hb)

theorem outcome_bi : ∀ t : Tree A, t.WF → t.outcome t.bi = t.val := by
  intro t
  induction t with
  | leaf u1 u2 => intro _; rfl
  | node p acts next ih =>
    intro hwf
    have hshift : shift (Tree.node p acts next).bi (pick p acts (fun a => (next a).val))
        = (next (pick p acts (fun a => (next a).val))).bi := by
      funext h; simp [shift, Tree.bi]
    have hroot : (Tree.node p acts next).bi [] = pick p acts (fun a => (next a).val) := by
      simp [Tree.bi]
    simp only [Tree.outcome, Tree.val, hroot]
    rw [hshift]
    exact ih _ (hwf.2 _ (pick_mem p acts _ hwf.1))

theorem bi_isSPE : ∀ t : Tree A, t.WF → t.IsSPE t.bi := by
  intro t
  induction t with
  | leaf u1 u2 => intro _; trivial
  | node p acts next ih =>
    intro hwf
    have hs : ∀ b, shift (Tree.node p acts next).bi b = (next b).bi := fun b => by
      funext h; simp [shift, Tree.bi]
    have hroot : (Tree.node p acts next).bi [] = pick p acts (fun a => (next a).val) := by
      simp [Tree.bi]
    refine ⟨?_, ?_, ?_⟩
    · rw [hroot]; exact pick_mem p acts _ hwf.1
    · intro b hb
      rw [hs, hs, hroot, outcome_bi _ (hwf.2 _ hb),
        outcome_bi _ (hwf.2 _ (pick_mem p acts _ hwf.1))]
      exact pick_max p acts (fun a => (next a).val) hwf.1 b hb
    · intro b hb
      rw [hs]; exact ih b (hwf.2 b hb)

end SunTzu.GameTheory.Extensive
