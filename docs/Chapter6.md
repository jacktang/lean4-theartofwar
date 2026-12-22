# Chapter 6 (and 知彼知己): Knowledge, Concentration and Bait

**Status:** Conditionally proven; the over-strong readings are refuted. Machine-checked by `lake build` with Lean v4.19.0, no `sorry`, only the standard axioms `propext` and `Quot.sound`.

Code: `SunTzu/Foundations/Decision.lean`, `SunTzu/Foundations/Knowledge.lean`, `SunTzu/Chapters/Chapter06_Knowledge.lean`.

## Summary: proved, challenged, concluded

**Proved**
- Information never hurts a single decision-maker (`refinement_never_hurts`, `optimal_value_monotone`).
- A fully informed agent is never in peril and has no regret (`informed_never_in_peril`, `informed_never_regrets`).
- Peril or a lost win arises whenever a signal cannot separate a winnable world from an unwinnable one (`indistinguishable_dilemma`).
- The value of knowledge is graded: both sides known (2) > one side (1) > neither (0) under a uniform prior (`knowledge_ladder`).
- A concentrated force beats a two-front enemy of total strength below twice its own, even when outnumbered (`concentration_beats_dispersion`, `outnumbered_but_wins`).
- In the front game there is no pure equilibrium (`no_pure_equilibrium`), and equal mixing guarantees 0 (`equal_mix_guarantee`).

**Challenged (over-strong readings refuted)**
- "Knowledge guarantees victory": refuted in a model where knowledge matters (`informed_does_not_always_win`). The source never claimed it; 不殆 means "not in peril".
- "More information is always better": true for one agent, false in a game. If the defender sees the attacker's front, every subgame-perfect outcome costs the attacker the battle (`visible_attack_loses`).
- "每戰必殆" (every battle perilous), read literally: a blind forced engager loses in 3 of 4 worlds, not all (`forced_blind_engagement_loses_in_three_of_four`). Under an optimistic prior a blind gamble even has positive value (`blind_gamble_can_pay_under_optimistic_prior`).
- "Strike the apparent weakness": not dominant, and in no pure equilibrium once the defender can bait (`attack_not_dominant`, `attack_never_in_equilibrium`).

**Final conclusions**
1. 知彼知己 is best read as a safety property, not a winning property: knowing both sides removes *losing engagements*, it does not create victories the world does not offer.
2. The value of knowledge is graded and depends on the prior and on what the agent can tell apart, so it is not a fixed rule.
3. Knowledge helps unconditionally only when nobody reacts to it. Against a thinking opponent, concealment (形人而我無形) has real value, and acting on an apparent weakness is conditional on the weakness being genuine.
4. Concentration (我專敵分) is a conditional result: it works against dispersion, and fails against a concentrated defence at the point of attack.

All of this holds inside small, hand-chosen models. See §5 for what is not established.

## 1. Source and a correction

The earlier `Chapter06_Knowledge` refuted "knowledge ⇒ victory". The text never says that:

> 知彼知己者，百戰不殆；不知彼而知己，一勝一負；不知彼，不知己，每戰必殆。

- 不殆 means "not in peril", not "wins". The passage is already graded.
- The passage is in 謀攻 (Ch3) and 地形 (Ch10), not 虛實. So the ladder lives in `Foundations/Knowledge`, and `Chapter06_Knowledge` models 虛實 itself.
- The old countermodel was vacuous: `Ready` and `Victory` were never connected, so it held whatever `Ready` meant.

## 2. Part 0 — value of information (`Foundations/Decision`)

States, actions, integer payoffs; information is a signal function; the prior is natural-number weights.

| Result | Lean |
|---|---|
| A finer signal matches any policy on a coarser one | `refinement_never_hurts` |
| Full information is at least as good as any signal | `full_information_never_hurts` |
| Optimal value is monotone in information | `optimal_value_monotone` |

Scope: single agent. The opponent does not react to what the agent knows (see §4).

## 3. Part A — the knowledge ladder (`Foundations/Knowledge`)

**Model.** A world has two facts: our army can strike, and the enemy is vulnerable. Engaging pays 2 if both hold and -1 otherwise; declining pays 0 (status quo). 不殆 is read as "payoff never below the status quo".

| Claim | Outcome | Lean |
|---|---|---|
| Fully informed ⇒ never in peril | Proven | `informed_never_in_peril`, `informed_never_regrets` |
| Fully informed ⇒ always wins | Refuted | `informed_does_not_always_win` |
| 一勝一負: peril or a lost win whenever a signal cannot separate a winnable world from an unwinnable one | Proven (general) | `indistinguishable_dilemma`, with `self_only_dilemma`, `enemy_only_dilemma`, `blind_dilemma` |
| Value is graded: both (2) > one (1) > neither (0), uniform prior | Proven | `knowledge_ladder` |
| 每戰必殆 (every battle perilous) | Refuted as stated | `forced_blind_engagement_loses_in_three_of_four`: a forced blind engager loses in 3 of 4 worlds |
| 不知 ⇒ negative expected value | Prior-dependent | `blind_gamble_can_pay_under_optimistic_prior` (value 17 > 0) |

**Refined claim.** Knowing both sides removes the possibility of a *losing engagement*; it does not create victories that the world does not offer. Peril is caused by not telling winnable worlds from unwinnable ones.

## 4. Part B — 虛實 (`Chapter06_Knowledge`)

**Concentration (我專敵分).** `concentration_beats_dispersion`: a force F beats a two-front enemy of total strength E whenever E < 2F, even if F < E (`outnumbered_but_wins`: 6 vs 8). Boundaries: `even_split_holds_against_half_strength`, `concentrated_defence_holds`.

**Formlessness (形人而我無形).** The front game (attacker 6, defender 8, each concentrates on one front):

| Claim | Lean |
|---|---|
| No pure-strategy equilibrium | `no_pure_equilibrium` |
| If the defender sees the attack, every subgame-perfect outcome costs the attacker the battle (-1) | `visible_attack_loses` |
| Such an equilibrium exists (the theorem is not vacuous) | `visible_attack_equilibrium_exists` |
| Equal mixing guarantees 0 against any reply | `equal_mix_guarantee` |
| Equal mixing by both sides is a mixed equilibrium, with value 0 for both | `equal_mix_is_mixed_equilibrium`, `equal_mix_value_is_zero` |
| It is the *only* mixed equilibrium: any bias in either side's weights is exploitable | `mixed_equilibrium_unique` |

So being visible costs the attacker a full point here, and unpredictability is worth it. **Information is not always good: letting the opponent see your move can hurt.** This is the boundary of Part 0, which holds only for a single agent.

**Bait (避實而擊虛).**

| Claim | Lean |
|---|---|
| Attacking a genuine weakness is a best response | `attack_best_against_genuine` |
| Attacking the apparent weakness is not dominant | `attack_not_dominant` |
| It is in no pure equilibrium | `attack_never_in_equilibrium` |
| The equilibrium is bait and hold | `hold_bait_is_nash` |

## 5. What this does not establish

- The ladder uses a two-fact world, uniform or hand-picked priors, and hand-chosen payoffs. The values 2, 1, 0 are not empirical.
- 不殆 is formalized as "never below the status quo". Other readings (survival, bounded loss) are not tested.
- Mixed strategies are implemented as unnormalised integer weights (`GameTheory/Mixed`) and checked only against pure deviations, which suffices because a mixed deviation is a weighted average of pure ones. Only two-action games are analysed; a general existence theorem for mixed equilibria is not proved.
- The bait game is zero-sum with hand-picked payoffs. It shows that bait can defeat the strike-weakness rule, not how often it does.
- Concentration is a per-front force-comparison rule. Terrain, tempo and attrition are not modelled.

## 6. Open questions

1. ~~Implement mixed strategies and prove the equal-mix is the unique mixed equilibrium of the front game.~~ Done (`mixed_equilibrium_unique`). Next: characterize all mixed equilibria of the bait game. By hand, they should be exactly those where the attacker holds and the defender baits with probability at least 2/5; this is not yet proved in Lean.
2. Add a cost to knowledge. When does the ladder stop being worth climbing? (Chapter 13, 用間.)
3. Incomplete information about whether a threat or a weakness is genuine (links 虛實 to Chapter 3 deterrence).
4. Replace the uniform prior with a general one and characterize exactly when blind engagement is positive in expectation.
