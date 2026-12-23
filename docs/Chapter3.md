# Sun Tzu in Lean 4: A Formal Challenge to *The Art of War*

**Project type:** Formal methods, mathematical modeling, game theory, decision theory  
**Language:** Lean 4  
**Primary source:** *The Art of War* (孫子兵法), attributed to Sun Tzu  
**Core research principle:** **Don't just prove the book; challenge it.**

---

## 1. Executive summary

This project formalizes selected strategic principles from Sun Tzu's *The Art of War* using Lean 4. We treat each principle as a strategic hypothesis—not as a universally correct rule—and investigate the assumptions under which it holds.

For each principle, we ask:

1. What does the statement mean, and what interpretation are we formalizing?
2. What assumptions are required?
3. What follows mathematically from those assumptions?
4. Can we prove the resulting claim in Lean 4?
5. Can we construct a counterexample to an over-generalized interpretation?
6. Can we refine the original principle into a more precise conditional statement?

The objective is not to prove that Sun Tzu was always right or to assume that he was wrong. It is to discover which strategic insights survive rigorous scrutiny, under which conditions, and where they fail.

**Important distinction:** Lean verifies the mathematical consequences of the definitions and assumptions encoded in the model. It does not independently establish historical fidelity, empirical truth, or the correctness of our interpretation of Sun Tzu.

## 2. Core research principle

> **Don't just prove the book; challenge it.**

We do not assume Sun Tzu is always right. We do not assume Sun Tzu is wrong.

We formalize strategic claims, expose their assumptions, prove their valid consequences, and actively search for counterexamples.

A successful counterexample is as valuable as a successful proof.

This principle governs the research process for every chapter:

- **Formalize** the claim in a precise mathematical language.
- **Expose** the assumptions that make the claim meaningful.
- **Prove** what follows from those assumptions.
- **Challenge** universal or overly broad interpretations with counterexamples.
- **Refine** the claim into a conditional statement when appropriate.

## 3. Research philosophy and result categories

### 3.1 Three levels of investigation

| Level | Question | Method |
|---|---|---|
| Interpretation | What does Sun Tzu mean? | Textual interpretation and translation |
| Modeling | How can we express the idea mathematically? | Game theory, decision theory, probability, optimization |
| Verification | Does the conclusion follow from the assumptions? | Lean 4 theorem proving |

A successful Lean proof establishes only the formal result at the third level. The interpretation and model remain open to criticism.

### 3.2 Four possible outcomes

Every principle should be allowed to produce one of four outcomes:

- **Proven:** The claim follows from explicitly stated assumptions.
- **Conditionally proven:** The claim holds only under additional assumptions.
- **Refuted:** A valid counterexample disproves the universal interpretation.
- **Undetermined:** The current model or available assumptions are insufficient.

A counterexample is not a failure. It is one of the most valuable outputs of this research.

## 4. Research questions

The project will investigate five overarching questions:

- **RQ1 — Strategic knowledge:** Does knowing yourself and your opponent necessarily improve the probability of success?
- **RQ2 — Avoiding conflict:** Under what conditions is winning without fighting a rational strategy?
- **RQ3 — Adaptation:** When does an adaptive strategy outperform a fixed strategy?
- **RQ4 — Strategic information:** How does the reliability of intelligence affect decision quality?
- **RQ5 — Resource allocation:** How do resources, time, uncertainty, and opportunity costs constrain strategic decisions?

## 5. Mathematical foundations

Build reusable mathematical foundations before formalizing all 13 chapters.

| Mathematical field | Concepts | Strategic application |
|---|---|---|
| Game theory | Normal-form games, best responses, Nash equilibrium, dominance | Competition and conflict |
| Decision theory | Expected utility, risk preference | Choosing between alternatives |
| Probability | Conditional probability, Bayesian inference | Intelligence and uncertainty |
| Optimization | Constrained optimization, Pareto optimality | Resource allocation |
| Control theory | Feedback, dynamic systems, adaptive policies | Changing conditions |
| Information theory | Entropy, information gain | Knowledge and intelligence |
| Robust optimization | Uncertainty sets, worst-case decisions | Planning under uncertainty |
| Mechanism design | Incentives, cooperation, strategic behavior | Alliances and negotiation |

The mathematical foundations should be independent of individual chapters so that definitions and theorems can be reused.

---

## 6. First serious mathematical research case: Chapter 3 — 謀攻

### 6.1 Original principle

> 不戰而屈人之兵，善之善者也。

A possible interpretation is: winning without fighting is the best form of victory.

Our research question is not simply whether peace is desirable. It is:

**Under what incentive structures is mutual peace a stable strategic outcome?**

### 6.2 Research hypothesis

We will investigate the claim:

> Mutual peace is a Nash equilibrium.

We should not assume this is universally true. Instead, we will construct two games with different payoff structures and compare their equilibrium properties.

### 6.3 Normal-form game model

Consider two players:

- Player 1: Our side.
- Player 2: The opponent.

Each player has two actions:

- `Peace`
- `Fight`

A normal-form game specifies each player's utility for every action profile:

\[
U_1(a_1,a_2), \qquad U_2(a_1,a_2)
\]

A Nash equilibrium is an action profile in which neither player can obtain a strictly higher payoff by changing their own action while the other player's action remains fixed.

### 6.4 Game A — Unilateral escalation is profitable

| Our action | Opponent action | Our payoff | Opponent payoff |
|---|---|---:|---:|
| Peace | Peace | 3 | 3 |
| Fight | Peace | 4 | 0 |
| Peace | Fight | 0 | 4 |
| Fight | Fight | 1 | 1 |

In this model, mutual peace is **not** a Nash equilibrium. If the opponent chooses peace, either player can increase their payoff by choosing fight instead.

Mutual fighting is a Nash equilibrium in this particular payoff structure: when the other player fights, switching unilaterally to peace would reduce one's payoff from 1 to 0.

**Interpretation:** Peace may be jointly attractive but strategically unstable when unilateral escalation is profitable.

### 6.5 Game B — Unilateral escalation is costly

| Our action | Opponent action | Our payoff | Opponent payoff |
|---|---|---:|---:|
| Peace | Peace | 3 | 3 |
| Fight | Peace | 0 | 2 |
| Peace | Fight | 2 | 0 |
| Fight | Fight | 1 | 1 |

In this model, mutual peace **is** a Nash equilibrium. If the other player chooses peace, unilateral escalation lowers the escalating player's payoff from 3 to 0.

**Interpretation:** Peace can be strategically stable when unilateral escalation is sufficiently costly.

### 6.6 Central result

The stability of peace depends on incentives, not simply on the desirability of peace.

The two models demonstrate why the universal statement “mutual peace is always a Nash equilibrium” is too strong. They also show that peace can be an equilibrium under an appropriate payoff structure.

This is a small but meaningful formal result: the strategic stability of an outcome is a property of the game's incentives.

### 6.7 Lean theorem targets

The first implementation should aim to prove the following properties:

1. `mutual_peace_is_not_nash` — in Game A, at least one player has a profitable unilateral deviation from mutual peace.
2. `mutual_fighting_is_nash` — in Game A, mutual fighting is a Nash equilibrium.
3. `mutual_peace_is_nash_when_deviation_is_costly` — in Game B, mutual peace is a Nash equilibrium.
4. `peace_is_not_universally_nash` — a counterexample game refutes the universal claim.
5. `peace_can_be_nash` — Game B establishes that peace can be a Nash equilibrium.

The exact theorem statements should make their assumptions visible rather than hiding them in informal prose.

### 6.8 Extensions after the first model

Once the two-player, two-action model is verified, extend it gradually:

- Asymmetric players and unequal payoffs.
- Incomplete information about the opponent's incentives.
- Repeated games and reputation.
- Negotiation and commitment costs.
- Long-term versus short-term utility.
- Mixed strategies and probabilistic outcomes.
- Social welfare versus individual incentives.

Keep each extension separate so that we can identify which new assumption changes the result.

### 6.9 Conclusion for Chapter 3

**Status:** Conditionally proven. The universal reading is refuted. All results below are machine-checked by `lake build` (no `sorry`) in `SunTzu/GameTheory/` and `SunTzu/Chapters/Chapter03_NoBattle.lean`.

**Original principle:** 不戰而屈人之兵，善之善者也。

**Formal interpretation:** Two readings were modelled: (1) mutual peace as a stable outcome of a simultaneous two-player game, and (2) deterrence in a sequential game in which an aggressor moves first and the defender replies.

**Assumptions:** Two players, pure strategies, integer payoffs, one move per player, weak-improvement Nash equilibrium. Sequential games reuse `NormalFormGame` through an induced normal form, and subgame perfection rules out non-credible threats.

**Results:**

| Reading of the claim | Outcome | Lean result |
|---|---|---|
| "Mutual peace is always a Nash equilibrium" | Refuted | `peace_is_not_universally_nash` (Game A) |
| "Peace can be stable" | Proven | `peace_can_be_nash` (Game B) |
| "When is peace stable?" | Refined into an exact condition | `mutual_peace_nash_iff`: peace is Nash if and only if neither side gains by escalating alone |
| "Peace is best, so it will happen" | Refuted | `stable_is_not_best_in_A`: the unique equilibrium (mutual fighting) is Pareto-dominated by mutual peace |
| "Stable peace is determined by incentives alone" | Undetermined | Game C (stag hunt): peace and fighting are both Nash, so equilibrium selection matters |
| "A credible threat wins without fighting" | Conditionally proven | `threat_credibility_decides_deterrence`: if resisting beats yielding (`r > 0`), every subgame-perfect outcome has no attack |
| "The deterrence results are not vacuous" | Proven | `credible_threat_equilibrium_exists` (`r > 0`: peace and resist is subgame perfect) and `empty_threat_equilibrium_exists` (`r ≤ 0`: attack and yield is subgame perfect) |
| "Exactly when does peace hold in every equilibrium?" | Exact threshold | `deterrence_iff`: every subgame-perfect equilibrium has no attack if and only if `r > 0`. At `r = 0` (the defender is indifferent) both outcomes are subgame perfect: `knife_edge_both_outcomes` |
| "An empty threat also deters" | Refuted | If resisting is worse than yielding (`r < 0`), the aggressor attacks and the defender yields. `nash_not_subgame_perfect`: the empty-threat profile is Nash but not subgame perfect |

**Refined conclusion:**

> Winning without fighting is rational only when the incentives support it. Mutual peace is stable when neither side profits from unilateral escalation. In a sequential setting, deterrence works only when the threat is credible, meaning resisting is genuinely better for the defender than yielding.

**What this does not establish:**

- The models capture mutual peace and deterrence. They do not capture 屈人之兵 as forced submission, or the ladder 上兵伐謀 → 伐交 → 伐兵 → 攻城.
- 善之善 ("the best of the best") is represented only by Pareto dominance.
- The games are toy models with hand-chosen payoffs. Thresholds such as `r > 0` are not empirical claims.
- Repeated play, reputation, incomplete information and alliances are not modelled. Mixed strategies now exist (`GameTheory/Mixed`) but are applied only to Chapter 6's front game.

**Open questions:**

1. Does reputation in a repeated game sustain peace in Game A? A grim-trigger strategy should do so when the discount factor is at least 1/3.
2. How does incomplete information about whether a threat is credible change deterrence (link to Chapter 6, 虛實)?
3. Can the force-ratio rules (十則圍之、五則攻之、倍則分之…) be formalized as a cost-benefit model?
4. Does deception (伐謀) help or hurt deterrence when credibility is uncertain?

---

## 7. Next milestone: reusable game-theory library

The immediate next milestone is a reusable Lean 4 game-theory library that can support Chapter 3 and later chapters.

### Required scope

1. **Normal-form games** — players, action spaces, and utility/payoff functions.
2. **Best responses** — an action is a best response when no alternative action gives that player a higher payoff against the fixed actions of the other players.
3. **Nash equilibrium** — every player's selected action is a best response to the other players' selected actions.
4. **Dominant strategies** — an action is at least as good as every alternative for every possible action profile of the other players.
5. **Counterexamples to universal strategic claims** — explicit games that refute claims such as “mutual peace is always a Nash equilibrium.”

### Suggested module layout

```text
SunTzu/
├── GameTheory/
│   ├── Basic.lean          -- Normal-form games and utility functions
│   ├── BestResponse.lean   -- Best-response relations
│   ├── Nash.lean           -- Nash equilibrium
│   ├── Dominance.lean      -- Dominant strategies
│   └── Examples.lean       -- Small, explicit games
├── Chapters/
│   └── Chapter03_NoBattle.lean
└── Counterexamples/
    └── Peace.lean
```

### Design requirements

- Keep the game definition general enough to support more than two actions and, eventually, more than two players.
- Avoid baking `Peace` and `Fight` into the generic game-theory definitions. They belong in the Chapter 3 examples.
- Start with finite action types where possible, then generalize when useful.
- State whether equilibrium uses weak or strict improvement, and use that convention consistently.
- Prove generic lemmas once and reuse them across examples.
- Keep counterexample instances small enough to inspect by hand.

### Definition-level research questions

The library should make the following distinctions explicit:

- Is a best response defined using weak or strict preference?
- Is Nash equilibrium defined for pure strategies first, with mixed strategies added later?
- Does dominance mean weak dominance or strict dominance?
- Are payoffs natural numbers, integers, rationals, or an abstract ordered utility type?

For the first milestone, a finite action type and integer-valued payoffs are likely a practical starting point. The definitions should be designed so that later generalization does not require rewriting every chapter.

---

## 8. Proposed research map: all 13 chapters

The following is a proposed mathematical interpretation, not a claim that Sun Tzu explicitly formulated these modern mathematical concepts.

| Chapter | Chinese title | Core idea | Mathematical direction | Challenge question |
|---|---|---|---|---|
| 1 | 始計 | Planning and assessment | Decision theory, expected utility | Can a good plan compensate for insufficient resources? |
| 2 | 作戰 | Cost of war | Resource optimization | When does a prolonged campaign become irrational? |
| 3 | 謀攻 | Victory without fighting | Game theory, negotiation | When is peace stable and preferable? |
| 4 | 軍形 | Position and defense | Robust optimization | Can a strategy guarantee safety? |
| 5 | 兵勢 | Momentum and force | Dynamic systems | Can a small advantage create a large strategic effect? |
| 6 | 虛實 | Weakness and strength | Information theory, optimization | Can exploiting an apparent weakness backfire? |
| 7 | 軍爭 | Maneuvering | Path planning, game theory | Is the shortest route always strategically best? |
| 8 | 九變 | Adaptation | Adaptive control | When should a strategy change? |
| 9 | 行軍 | Movement and observation | Bayesian inference | How reliable are observations of the environment? |
| 10 | 地形 | Terrain | Graph theory, optimization | How much does environment change the optimal strategy? |
| 11 | 九地 | Strategic situations | State machines, decision theory | Can one policy work across different situations? |
| 12 | 火攻 | Destructive actions | Risk analysis, decision theory | When does an action create unacceptable external costs? |
| 13 | 用間 | Intelligence | Bayesian decision theory | When is intelligence valuable enough to justify its cost? |

## 9. Standard workflow for each principle

### Step 1 — Extract the principle

Record the original Chinese text, a translation, and the intended interpretation.

### Step 2 — State a formal hypothesis

For example: “Mutual peace is a Nash equilibrium.”

### Step 3 — Define the assumptions

Specify players, actions, payoffs, information, environmental constraints, and the relevant preference relation.

### Step 4 — Prove the positive result

Establish what follows from the chosen assumptions.

### Step 5 — Search for counterexamples

Change assumptions systematically and test whether the theorem still holds. A counterexample should identify precisely which universal claim fails.

### Step 6 — Refine the original principle

Replace an unconditional statement with a precise conditional statement when the model warrants it.

For example, instead of “peace is always the best strategy,” a model may support:

“Mutual peace is a Nash equilibrium when neither player can improve their payoff through unilateral escalation.”

### Step 7 — Record the conclusion

Each chapter should document:

- Original principle and source.
- Formal interpretation.
- Assumptions.
- Lean definitions.
- Proven theorems.
- Counterexamples.
- Refined conclusion.
- Open research questions.

---

## 10. Development roadmap

| Phase | Deliverable | Completion criteria |
|---|---|---|
| 0 | Lean project foundation | Reproducible `lake build` |
| 1 | Reusable game-theory library | Verified normal-form games, best responses, Nash equilibrium, and dominance |
| 2 | Chapter 3: No Battle | Game A and Game B verified; universal peace-equilibrium claim refuted |
| 3 | Chapter 6: Knowledge | Formalize knowledge, information, and decision quality |
| 4 | Chapter 8: Adaptation | Compare fixed and adaptive strategies |
| 5 | Chapter 13: Intelligence | Formalize signal reliability and Bayesian decisions |
| 6 | Remaining chapters | Reusable models and chapter-specific theorems |
| 7 | Research synthesis | Verified collection of claims, assumptions, and counterexamples |

### Immediate acceptance criteria

The next milestone is complete only when:

- The project builds reproducibly with the pinned Lean toolchain.
- Generic definitions compile independently of Chapter 3.
- Best-response and Nash definitions have clear, documented semantics.
- The Game A and Game B payoff tables are encoded exactly as specified.
- The required Chapter 3 theorems compile without `sorry`.
- At least one counterexample to a universal claim is explicit and machine-checked.
- The README explains how to build and run the project.

Do not describe the milestone as verified until `lake build` has actually succeeded.

---

## 11. Tooling and development practices

| Tool | Purpose |
|---|---|
| Lean 4 | Formal definitions and theorem proving |
| Lake | Dependency and project management |
| Mathlib | Advanced mathematical foundations when needed |
| Python | Numerical experiments and simulations |
| Jupyter or Marimo | Interactive exploration |
| Git | Version control and research history |

### Recommended development loop

1. Explore an idea in Python if simulation is useful.
2. Build a small mathematical model.
3. Identify and document its assumptions.
4. Formalize the model in Lean.
5. Prove the properties that follow.
6. Search for counterexamples.
7. Refine the interpretation and record what changed.

Python can help discover patterns, but Lean should verify the formal claims.

## 12. Research quality and limitations

### 12.1 Formal correctness is not historical correctness

A proof cannot establish that our interpretation accurately captures Sun Tzu's original intent.

### 12.2 A mathematical model is not reality

A two-player, two-action game is useful for exploring incentives, but real strategic situations involve many players, changing objectives, uncertainty, institutions, and incomplete information.

### 12.3 A theorem is only as meaningful as its assumptions

A theorem can be mathematically correct while its assumptions are unrealistic. Assumption analysis is therefore as important as theorem proving.

### 12.4 Equilibrium is not the same as social optimality

A Nash equilibrium describes resistance to unilateral deviations. It does not automatically imply that the outcome maximizes total welfare, is fair, or is desirable. Chapter 3 should keep these concepts separate.

## 13. Expected research outputs

1. **A Lean 4 library** containing reusable mathematical foundations.
2. **A formalized interpretation** of selected principles from all 13 chapters.
3. **A theorem collection** establishing which conclusions follow from explicit assumptions.
4. **A counterexample collection** exposing overly broad or invalid interpretations.
5. **A research notebook** containing numerical simulations and exploratory experiments.
6. **A final research document** explaining what has been proved, challenged, and learned.

A possible results table:

| Principle | Formal claim | Possible result | Important condition |
|---|---|---|---|
| 知彼知己 | Knowledge guarantees victory | Refuted in a general model | Knowledge does not eliminate all external constraints |
| 不戰而屈人之兵 | Mutual peace is stable | Conditionally proven; "always a Nash equilibrium" is refuted | Depends on payoffs, and on threat credibility in sequential play (see §6.9) |
| 兵無常勢 | Adaptive strategies are always superior | Requires conditions | Depends on environment and adaptation costs |
| 用間 | More intelligence improves decisions | Requires conditions | Depends on signal reliability and information costs |

## 13a. The ladder as a game tree (`Chapter03Ladder.lean`)

With the extensive-form type (`GameTheory/Extensive.lean`, backward induction proved subgame perfect) the ladder 謀 → 交 → 兵 is modelled directly. At each of three rungs the aggressor stops or presses; the defender yields or holds. Prize 10, pressing costs 1, 2, 4, yielding costs the defender 7, 8, 9; the final battle differs by defender type.

| Defender | Backward-induction outcome | Result type |
|---|---|---|
| Weak | Aggressor presses at rung 1, defender yields: (9, −7) | Proven (`ladder_weak_val`) |
| Resolute | Aggressor stops at rung 1: (0, 0) | Proven (`ladder_resolute_val`) |

The battle never occurs on the equilibrium path in either case, which is the formal reading of 不戰而屈人之兵. The deterrence game of §6.9 is re-solved on the tree: credible threat (r > 0) gives peace (2, 3); an empty threat (r < 0) gives (4, 0). Caveat: the numbers are illustrative, so this shows the mechanism is coherent, not that the real ladder has these costs.

## 14. Final vision

The ambition is to turn *The Art of War* into a formal research playground for strategic reasoning.

We are not trying to show that an ancient book is mathematically correct. We are asking a more interesting question:

**Which strategic principles survive rigorous mathematical scrutiny, which require additional assumptions, and which fail under carefully constructed counterexamples?**

> **Don't just prove the book; challenge it.**
