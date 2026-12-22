# Chapter 4 — 軍形 (Tactical Dispositions): Is Being Unbeatable Enough?

**Status:** Conditionally proven; "defence implies victory" and "robust is always best" are refuted. Checked by `lake build` (Lean v4.19.0), no `sorry`, standard axioms only.
Code: `SunTzu/Optimization/Robust.lean` (generic), `SunTzu/Chapters/Chapter04_TacticalDispositions.lean`.

**Source:** 不可勝在己，可勝在敵 … 能為不可勝，不能使敵之必可勝。故曰：勝可知，而不可為。
The text itself says unbeatability is in our control and victory is not. The formal question is how far robustness goes.

**Model.** One decision, three scenarios (adverse, neutral, favorable), two postures. Defending pays -1, 0, 1; attacking pays -6, 1, 9. "Victory" means a payoff of at least 3. The generic library defines `Guarantees`, `IsMaximin` and `MaxRegretAtMost`.

| Claim | Outcome | Lean |
|---|---|---|
| Defence bounds loss; attacking does not | Proven | `defense_bounds_loss`, `attack_does_not_bound_loss` |
| Defence is the maximin posture | Proven | `defend_is_maximin` |
| Defence implies victory | Refuted: it never wins in any scenario (勝可知而不可為) | `defense_never_wins`, `attack_can_win` |
| Robust choice is best in expectation | Prior-dependent: attack wins under an optimistic prior, defence under a pessimistic one | `maximin_and_expected_value_can_disagree`, `pessimistic_prior_prefers_defense` |
| Minimizing worst-case loss minimizes regret | Refuted: defence has max regret 8, attacking 5 | `defense_regret`, `attack_regret` |
| More robustness lowers the worst case | Proven under a linear cost assumption, at the price of upside | `defense_trade_off` |

**Refined conclusion.** Defence establishes resilience, a bound on loss. It does not establish victory, which depends on the opponent. Excessive defence has a measurable price: large regret in favorable scenarios and a lower ceiling. Whether to pay it depends on the prior over scenarios, which the maximin criterion ignores by design.

**Not established.** Real scenario probabilities; the linear cost of robustness is an assumption; one-shot decision only (no dynamics, no opponent who reacts); "rigidity" is modeled only as regret.

**Open questions.** A game-theoretic version in which the opponent chooses the scenario (links to Chapter 6). When does a dynamic defender regain the opportunity it forfeits? Can 先為不可勝 be a sequential commitment?
