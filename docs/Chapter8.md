# Chapter 8 — 九變 (Variation in Tactics): When Does Adaptation Pay?

**Status:** Conditionally proven; "adaptation always beats a fixed strategy" is refuted, with exact thresholds. Checked by `lake build` (Lean v4.19.0 and Mathlib v4.19.0), no `sorry`, standard axioms only.
Code: `SunTzuProb/Chapters/Chapter08_Adaptation.lean`, one file in two namespaces: `Known` (integer arithmetic, the environment sequence is known) and `Noisy` (rational probabilities, only a noisy signal is seen). Theorem names below are in those namespaces under `SunTzuProb.Chapter08`.

**Source:** 將通於九變之利者，知用兵矣 … 智者之慮，必雜於利害。

**Model.** Two environments, two actions; matching the environment pays 10 (core file) or 1 (probability file). Part A knows the environment sequence and charges a cost per change of action. Part B sees only a noisy signal of the environment, so the environment is independent each period and the signal is correct with probability `ρ`.

## Part A: switching costs and dynamic programming (`Known`)

| Claim | Outcome | Lean |
|---|---|---|
| No single action is best in every environment, so adaptation can matter | Proven | `no_common_optimal_action`, `no_fixed_action_best_in_both` |
| Following the environment earns 10 each period; no fixed action does | Proven | `adaptive_policy_succeeds_in_each_environment`, `no_fixed_policy_succeeds_in_both_environments` |
| Value is payoff minus `c` per change of action | Proven (general) | `value_decomposition` |
| Frequent changes reduce performance: equal payoff, more changes, strictly lower value | Proven (general, `c > 0`) | `more_switches_lower_value` |
| Always following the environment is best | Refuted: following beats holding still **iff** `c < 6` (six alternating periods) | `follow_beats_hold_iff` |
| The dynamic-programming plan is optimal and attained | Proven (general) | `dp_upper`, `dp_achievable` |
| Dearer switching can only lower the optimal value | Proven (general) | `dp_antitone_in_cost` |
| Three regimes in the alternating example: follow for `0 ≤ c ≤ 5`, adapt only partly for `6 ≤ c ≤ 9`, hold still for `c ≥ 10` | Proven | `cheap_switching_follow_is_optimal`, `intermediate_switching_value`, `partial_adaptation_beats_both_extremes`, `dear_switching_hold_is_optimal` |

The middle regime matters: "always adapt" and "never change" are both wrong there, and the best plan switches some of the time.

## Part B: noisy signals (`Noisy`)

| Claim | Outcome | Lean |
|---|---|---|
| Best any signal-based policy can do is `max(p, 1−p, ρ, 1−ρ)`, and it is attained | Proven | `best_policy_value` |
| Following the signal beats every fixed action **iff** `ρ > max(p, 1−p)` | Proven (exact) | `follow_beats_fixed_iff` |
| Overreaction: a weak signal is worse than ignoring it | Proven; example prior 3/4, reliability 3/5: follow 0.60 against fixed 0.75 | `following_no_better_when_signal_weak`, `overreaction_example` |
| A fixed strategy is more robust when the signal's reliability is unknown | Proven: fixed accuracy does not depend on `ρ`, while following is worse whenever `ρ` is below the prior's lopsidedness | `fixed_accuracy_independent_of_reliability`, `fixed_is_robust_to_unreliable_signal` |
| A useful signal is not always worth following once switching costs | Exact threshold: follow iff `c < (ρ − max(p,1−p)) / switchProb`. Example (even prior, `ρ = 0.7`): worth it at `c = 0.2`, not at `c = 0.5`, threshold 0.4 | `net_follow_beats_fixed_iff`, `informative_signal_not_always_worth_following` |

## Refined conclusion

Adaptation is valuable only when three things line up: the environment really changes the best action, the signal is informative enough relative to the prior, and the gain exceeds the cost of changing course. Each of these is an exact inequality in the model, not a slogan. Sun Tzu's 智者之慮，必雜於利害 ("the wise weigh gain and loss together") reads as the statement that adaptation must be priced.

## Not established

- The core part assumes the environment sequence is **known**; the uncertainty is handled only in Part B, and Part B uses a one-period steady-state with independent periods. Learning the reliability and a persistent (Markov) environment are not modelled.
- `switchProb` and `netFollow` are model definitions (per-period expected switches and net accuracy under independence); the content is the threshold, not the definitions.
- The payoffs (10, 1), the six-period sequence and the thresholds 6, 5, 10, 0.4 are properties of these tables, not of warfare.
- No opponent reacts. If the opponent exploits predictable adaptation, switching behaves differently (links to Chapter 6's mixed equilibrium).
- The text's emphasis on **principled exceptions to rules** (roads not to take, armies not to strike, commands not to obey: 君命有所不受) is a different reading of 九變 and is not formalized here.

## Open questions

1. A Markov environment: how does persistence change the switching threshold?
2. Learn the reliability while acting: when is exploring the signal worth its cost?
3. Rules with exceptions: model a default policy plus override conditions and ask when exceptions pay.
4. An adaptive opponent: does the optimal switching rule become randomized?
