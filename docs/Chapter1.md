# Chapter 1 — 始計 (Laying Plans): Can Success Be Evaluated Before Action?

**Status:** Conditionally proven; the strong readings are refuted. Checked by `lake build` (Lean v4.19.0), no `sorry`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice` via `omega`).
Code: `SunTzu/Chapters/Chapter01_Planning.lean`.

**Source:** 經之以五事，校之以七計，而索其情。 Five factors: 道 天 地 將 法.

**Model.** A plan has an integer score on each of the five factors. Evaluation is a weighted sum with non-negative weights. A plan also has a cost and a budget.

| Claim | Outcome | Lean |
|---|---|---|
| Improving a plan on every factor never lowers its score | Proven | `score_monotone` |
| If the objective *is* the score, maximizing the score maximizes the objective | Proven, but true by definition | `correct_model_maximizes_objective` |
| The better plan is the same under any weights | Refuted | `ranking_depends_on_weights` |
| The highest-scoring plan can be chosen | Refuted: it can be infeasible | `best_score_can_be_infeasible` |
| Additive scoring ranks plans correctly | Refuted when factors interact (weakest-link) | `additive_score_misranks_under_weakest_link` |
| The highest initial score wins | Refuted: the ranking can reverse after the environment changes | `initial_ranking_can_reverse` |

**Refined conclusion.** Planning is valuable, but the quality of a plan evaluation depends on four things that the evaluation cannot check by itself: the weights, hard feasibility constraints, whether the factors really add, and whether the environment holds still. The one unconditional result is monotonicity, which needs no model of the world.

**Not established.** That five factors are sufficient (no sixth factor is modeled); the realism of the numbers; probabilistic uncertainty in the scores; how weights should be chosen.

**Open questions.** How large can weight error be before a ranking flips (needs a robust margin theorem)? Does a weakest-link evaluation ever agree with an additive one? How should the seven calculations (七計) differ from the five factors?
