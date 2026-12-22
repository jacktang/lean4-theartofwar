# Chapter 2 — 作戰 (Waging War): Cost, Duration and Resources

**Status:** Conditionally proven; "shorter is always better" is refuted. Checked by `lake build` (Lean v4.19.0), no `sorry`, standard axioms only.
Code: `SunTzu/Chapters/Chapter02_WagingWar.lean`.

**Source:** 兵貴勝，不貴久 … 久暴師則國用不足 … 故兵聞拙速，未睹巧之久也。

**Model.** An operation lasting `t` periods costs `c` per period, against a budget. Part 1 has a fixed benefit; Part 2 lets the success probability grow with duration; Part 3 compares cost structures.

| Claim | Outcome | Lean |
|---|---|---|
| The longest affordable operation lasts `budget / c` periods | Proven | `max_duration` |
| Running longer than that exhausts the budget (久暴師則國用不足) | Proven | `prolonged_campaign_exhausts_budget` |
| With a fixed benefit, extending never raises net utility, so the shortest is best | Proven (conditional) | `net_antitone`, `shortest_is_best_when_benefit_fixed` |
| Shorter is always better | Refuted when success grows with time | `longer_can_beat_shorter`, `optimum_is_interior` (best duration is 3 of any) |
| When does extending pay? | Exact condition: marginal gain in success × prize > per-period cost | `extend_iff_marginal_gain_exceeds_cost` |
| More upfront investment means a higher total cost | Refuted (16 against 26) | `heavier_investment_can_be_cheaper_overall` |
| The cheapest plan is the best plan | Refuted | `cheapest_is_not_best` |

**Refined conclusion.** 兵貴勝不貴久 is a theorem when the benefit does not grow with time. The general rule is marginal: continue exactly while the extra success probability (times the prize) exceeds the extra cost. Sun Tzu's own wording, 拙速 over 巧久 ("clumsy speed over clever delay"), is consistent with this, because it concerns campaigns where prolonging costs more than it gains.

**Not established.** Real cost curves; discounting; risk of defeat growing with duration (the opposite assumption); resupply from the enemy (因糧於敵); the success table is hand-picked.

**Open questions.** What curvature of `succ` guarantees an interior optimum? Can discounting alone make speed optimal? How does attrition change the marginal condition?
