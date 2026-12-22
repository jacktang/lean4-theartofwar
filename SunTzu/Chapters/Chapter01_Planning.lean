namespace SunTzu.Chapter01

/-!
# Chapter 1 — 始計 (Laying Plans)

Source: 兵者，國之大事 … 經之以五事，校之以七計，而索其情。
Five factors: 道, 天, 地, 將, 法.

Question: can success be evaluated before action begins?

Model: a plan is scored on the five factors with a weighted sum. We prove what
that evaluation does guarantee, and exhibit where it fails: weights, hard
constraints, factor interaction, and a changing environment.

Scope: integer scores, additive evaluation, hand-picked numbers. Nothing here
estimates real factors.
-/

/-- Scores for the five factors 道 天 地 將 法. -/
structure Factors where
  dao : Int
  tian : Int
  di : Int
  jiang : Int
  fa : Int
deriving DecidableEq, Repr

/-- Non-negative weights on the five factors. -/
structure Weights where
  dao : Nat
  tian : Nat
  di : Nat
  jiang : Nat
  fa : Nat
deriving DecidableEq, Repr

/-- Weighted additive evaluation of a plan before action. -/
def score (w : Weights) (f : Factors) : Int :=
  (w.dao : Int) * f.dao + (w.tian : Int) * f.tian + (w.di : Int) * f.di +
  (w.jiang : Int) * f.jiang + (w.fa : Int) * f.fa

/-- `p` is at least as good as `q` on every factor. -/
def Factors.Le (q p : Factors) : Prop :=
  q.dao ≤ p.dao ∧ q.tian ≤ p.tian ∧ q.di ≤ p.di ∧
  q.jiang ≤ p.jiang ∧ q.fa ≤ p.fa

/-- Weakest-link reading of the same factors: success is limited by the worst
factor rather than the sum. -/
def weakest (f : Factors) : Int :=
  min (min (min (min f.dao f.tian) f.di) f.jiang) f.fa

/-! ## What the evaluation does guarantee -/

/-- Improving a plan on every factor never lowers its score, for any
non-negative weights. -/
theorem score_monotone (w : Weights) (q p : Factors) (h : q.Le p) :
    score w q ≤ score w p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a1 := Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_nonneg w.dao)
  have a2 := Int.mul_le_mul_of_nonneg_left h2 (Int.ofNat_nonneg w.tian)
  have a3 := Int.mul_le_mul_of_nonneg_left h3 (Int.ofNat_nonneg w.di)
  have a4 := Int.mul_le_mul_of_nonneg_left h4 (Int.ofNat_nonneg w.jiang)
  have a5 := Int.mul_le_mul_of_nonneg_left h5 (Int.ofNat_nonneg w.fa)
  unfold score
  omega

/-- Specification theorem: if the true objective *is* the weighted score,
maximising the score maximises the objective. True by definition; the content
of the chapter is in what follows, when the model is not the world. -/
theorem correct_model_maximizes_objective
    (w : Weights) (outcome : Factors → Int)
    (hmodel : ∀ f, outcome f = score w f) (p q : Factors)
    (h : score w q ≤ score w p) : outcome q ≤ outcome p := by
  rw [hmodel, hmodel]
  exact h

/-! ## Challenge 1 — the ranking depends on the weights -/

def planDao : Factors := ⟨5, 1, 1, 1, 1⟩
def planBalanced : Factors := ⟨1, 3, 3, 3, 3⟩
def daoHeavy : Weights := ⟨3, 1, 1, 1, 1⟩
def equalWeights : Weights := ⟨1, 1, 1, 1, 1⟩

theorem ranking_depends_on_weights :
    score daoHeavy planBalanced < score daoHeavy planDao ∧
    score equalWeights planDao < score equalWeights planBalanced := by
  decide

/-! ## Challenge 2 — feasibility eliminates attractive plans -/

/-- A plan is feasible when its cost fits the budget. -/
def Feasible (budget cost : Nat) : Prop :=
  cost ≤ budget

/-- A concrete over-budget plan: cost 8 against a budget of 5. -/
theorem an_over_budget_plan_is_not_feasible : ¬ Feasible 5 8 := by
  unfold Feasible
  decide

/-- The best-scoring plan (`planDao`, cost 8) is infeasible at budget 5, while a
lower-scoring plan (`planBalanced`, cost 4) is feasible: the best feasible plan
is not the best plan. -/
theorem best_score_can_be_infeasible :
    score daoHeavy planBalanced < score daoHeavy planDao ∧
    ¬ Feasible 5 8 ∧ Feasible 5 4 := by
  refine ⟨by decide, an_over_budget_plan_is_not_feasible, ?_⟩
  unfold Feasible
  decide

/-! ## Challenge 3 — factors interact: the additive score can misrank -/

def lopsided : Factors := ⟨9, 9, 9, 9, 0⟩
def even : Factors := ⟨5, 5, 5, 5, 5⟩

/-- Additively `lopsided` (sum 36) beats `even` (sum 25). If success is limited
by the weakest factor, `even` is better (5 against 0): an additive evaluation
can systematically prefer the wrong plan when factors are not independent. -/
theorem additive_score_misranks_under_weakest_link :
    score equalWeights even < score equalWeights lopsided ∧
    weakest lopsided < weakest even := by
  decide

/-! ## Challenge 4 — the evaluation is not stable over time -/

/-- Evaluated before action, plan `A` scores higher than plan `B`; after the
environment changes (the 天 and 地 factors move), the ranking reverses. "The
highest initial score wins" is not a theorem. -/
theorem initial_ranking_can_reverse :
    ∃ a0 a1 b0 b1 : Factors,
      score equalWeights b0 < score equalWeights a0 ∧
      score equalWeights a1 < score equalWeights b1 :=
  ⟨⟨4, 4, 4, 4, 4⟩, ⟨4, 0, 0, 4, 4⟩, ⟨3, 3, 3, 3, 3⟩, ⟨3, 6, 6, 3, 3⟩,
    by decide, by decide⟩

end SunTzu.Chapter01
