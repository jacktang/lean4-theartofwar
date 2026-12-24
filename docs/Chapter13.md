# Chapter 13 — 用間 (The Use of Spies)

Module: `SunTzu/Chapters/Chapter13_Intelligence.lean`.

## Text and claims

- 先知: "foreknowledge … cannot be obtained from spirits or by analogy, but only from men who know the enemy."
- 反間: the double agent is to be turned and used (因其間而用之).

Claims examined: (1) intelligence helps; (2) a spy is only as good as the commander's knowledge of him; (3) the cost of a spy is worth paying only up to his gain.

## Model

Prior weights `a : n` for attack / no attack. A spy reports the truth with weight `h` and errs with weight `f`. Two actions, defend or relax, with a payoff table (`Payoffs`). Values are scaled by the weights (integer arithmetic; no division). Payoff numbers in the example are illustrative.

## Results

| Statement | Result type | Lean |
|---|---|---|
| An informed commander never does worse than with no spy | Proven (general, any prior, payoffs, reliabilities) | `bayes_ge_no_spy` |
| Using the report optimally never does worse than believing it blindly | Proven (general) | `bayes_ge_naive` |
| A known double agent is exactly as valuable as a truthful spy (swap `h`, `f`) | Proven (general) | `value_symm` |
| Believing an unrecognised double agent is worse than having no spy | Proven for the example (−146 < −80) | `naive_follows_double_agent_loses` |
| A reliable spy gains 46 weight-units over none in the example | Proven for the example | `ex_spy_gain` |

## Reading

The danger of 反間 is not the lie but not knowing it is a lie: the same information is worth −34 if the commander knows the spy's type and −146 if he does not. This matches the text's emphasis on judging the spy, and it is the seed of Phase 4b (deception as an incomplete-information game). Because the spy's type is here a known parameter, the model does not yet show how a commander learns that a spy is a double agent; that needs the belief layer over spy types.

## Limits

One decision, one report, two states, payoffs invented for the example. The general theorems hold for any parameters; the example only shows the effect is not vacuous.
