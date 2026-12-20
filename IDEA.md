# Sun Tzu in Lean 4: A Formal Challenge to The Art of War

**Project type:** Formal methods, mathematical modeling, game theory, decision theory  
**Language:** Lean 4  
**Primary source:** *The Art of War* (孫子兵法), attributed to Sun Tzu  
**Research philosophy:** Don't just prove the book; challenge it.

---

# Core Research Principle

> Don't just prove the book; challenge it.

We do not assume Sun Tzu is always right.
We do not assume Sun Tzu is wrong.

We formalize his strategic claims, expose their assumptions,
prove their valid consequences, and actively search for
counterexamples.

A successful counterexample is as valuable as a successful proof.

## 1. Executive Summary

This project aims to formalize selected strategic principles from Sun Tzu's *The Art of War* using Lean 4.

Rather than treating the book as a collection of universally correct rules, we will interpret its statements as strategic hypotheses, translate them into mathematical models, and investigate their validity under different assumptions.

For each principle, we will ask:

1. What exactly does the statement mean?
2. What assumptions are required for it to hold?
3. Can we prove it mathematically?
4. Can we construct a counterexample?
5. Under what conditions does the principle fail?
6. Can we derive a more precise version of the original principle?

The goal is not to prove that Sun Tzu was always right. It is to discover when, why, and under what conditions his strategic insights are valid.

**Lean 4 verifies the mathematical consequences of our formal models. It does not independently establish historical interpretations or empirical truths about warfare.**

---

## 2. Research Philosophy

### 2.1 Three levels of investigation

We will distinguish three levels throughout the project.

| Level | Question | Method |
|---|---|---|
| Interpretation | What does Sun Tzu mean? | Textual interpretation |
| Modeling | How can we express the idea mathematically? | Mathematics, game theory, probability |
| Verification | Does the conclusion follow from the assumptions? | Lean 4 theorem proving |

A successful Lean proof only establishes the third level.

The interpretation and modeling stages remain open to criticism and revision.

### 2.2 Four possible outcomes

Every principle should be allowed to produce one of four outcomes:

- **Proven:** The claim follows from clearly stated assumptions.
- **Conditionally proven:** The claim is valid only under additional assumptions.
- **Refuted:** A valid counterexample disproves the universal interpretation.
- **Undetermined:** The current model or available assumptions are insufficient.

A counterexample is not a failure. It is one of the most valuable outputs of this research.

---

## 3. Research Questions

The project will investigate five overarching questions.

### RQ1 — Strategic knowledge

Does knowing yourself and your opponent necessarily improve the probability of success?

### RQ2 — Avoiding conflict

Under what conditions is winning without fighting a rational strategy?

### RQ3 — Adaptation

When does an adaptive strategy outperform a fixed strategy?

### RQ4 — Strategic deception and information

How does the reliability of intelligence affect decision quality?

### RQ5 — Resource allocation

How do resources, time, uncertainty, and opportunity costs constrain strategic decisions?

These questions will form the foundation for the formal research.

---

## 4. Mathematical Foundations

I recommend building a reusable mathematical foundation before formalizing all 13 chapters.

| Mathematical field | Concepts | Strategic application |
|---|---|---|
| Game theory | Nash equilibrium, dominant strategy, payoff matrix | Competition and conflict |
| Decision theory | Expected utility, risk preference | Choosing between alternatives |
| Probability | Conditional probability, Bayesian inference | Intelligence and uncertainty |
| Optimization | Constrained optimization, Pareto optimality | Resource allocation |
| Control theory | Feedback, dynamic systems, adaptive policies | Changing battlefield conditions |
| Information theory | Entropy, information gain | Knowledge and intelligence |
| Robust optimization | Uncertainty sets, worst-case decisions | Planning under uncertainty |
| Mechanism design | Incentives, cooperation, strategic behavior | Alliances and negotiation |

The mathematical foundations should be independent of individual chapters so that the same definitions and theorems can be reused.

---

## 5. Initial Research: Chapter 3 — 谋攻

### Original principle

> 不战而屈人之兵，善之善者也。

A possible interpretation is:

Winning without fighting is the best form of victory.

But is it always the best strategy?

This is our first challenge.

### 5.1 Define a strategic game

Consider two players:

- Player 1: Our side.
- Player 2: The opponent.

Each player has two possible actions:

- Peace
- Fight

We define a payoff function for each player:

\[
U_1(a_1,a_2), \qquad U_2(a_1,a_2)
\]

A Nash equilibrium is an action profile where neither player can improve their payoff through a unilateral deviation.

### 5.2 Model A: Escalation incentives

| Our action | Opponent action | Our payoff | Opponent payoff |
|---|---|---:|---:|
| Peace | Peace | 3 | 3 |
| Fight | Peace | 4 | 0 |
| Peace | Fight | 0 | 4 |
| Fight | Fight | 1 | 1 |

In this model, mutual peace is not a Nash equilibrium.

Either player can improve their payoff by choosing to fight when the other chooses peace.

**Result:** Peace is desirable, but it is not strategically stable.

### 5.3 Model B: Costly escalation

| Our action | Opponent action | Our payoff | Opponent payoff |
|---|---|---:|---:|
| Peace | Peace | 3 | 3 |
| Fight | Peace | 0 | 2 |
| Peace | Fight | 2 | 0 |
| Fight | Fight | 1 | 1 |

In this model, mutual peace is a Nash equilibrium.

Neither player benefits from unilaterally escalating.

**Result:** Peace can be strategically stable when unilateral escalation is sufficiently costly.

### 5.4 Proposed Lean theorems

We should implement:

1. `mutual_peace_is_not_nash`
2. `mutual_peace_is_nash_when_deviation_is_costly`
3. `peace_is_not_universally_nash`
4. `peace_can_be_nash`

The important conclusion is:

**Whether peace is a stable outcome depends on the payoff structure, not merely on the desirability of peace.**

### 5.5 Extend the research

After the initial model, introduce:

- Asymmetric players.
- Incomplete information.
- Repeated games.
- Reputation.
- Negotiation costs.
- The probability of conflict.
- Long-term versus short-term payoffs.

This will let us investigate when avoiding conflict becomes a credible and sustainable strategy.

---

## 6. Proposed Research Map: The 13 Chapters

The following is a proposed mathematical interpretation, not a claim that Sun Tzu explicitly formulated these modern mathematical concepts.

| Chapter | Chinese title | Core idea | Mathematical direction | Challenge question |
|---|---|---|---|---|
| 1 | 始计 | Planning and assessment | Decision theory, expected utility | Can a good plan compensate for insufficient resources? |
| 2 | 作战 | Cost of war | Resource optimization | When does a prolonged campaign become irrational? |
| 3 | 谋攻 | Victory without fighting | Game theory, negotiation | When is peace stable and preferable? |
| 4 | 军形 | Position and defense | Robust optimization | Can a strategy guarantee safety? |
| 5 | 兵势 | Momentum and force | Dynamic systems | Can a small advantage create a large strategic effect? |
| 6 | 虚实 | Weakness and strength | Information theory, optimization | Can exploiting an apparent weakness backfire? |
| 7 | 军争 | Maneuvering | Path planning, game theory | Is the shortest route always strategically best? |
| 8 | 九变 | Adaptation | Adaptive control | When should a strategy change? |
| 9 | 行军 | Movement and observation | Bayesian inference | How reliable are observations of the environment? |
| 10 | 地形 | Terrain | Graph theory, optimization | How much does environment change the optimal strategy? |
| 11 | 九地 | Strategic situations | State machines, decision theory | Can one policy work across different situations? |
| 12 | 火攻 | Destructive actions | Risk analysis, decision theory | When does an action create unacceptable external costs? |
| 13 | 用间 | Intelligence | Bayesian decision theory | When is intelligence valuable enough to justify its cost? |

Each chapter will eventually have its own Lean module.

---

## 7. Project Architecture

The architecture should separate reusable mathematics from interpretations of individual chapters.

```text
sun-tzu-lean/
│
├── SunTzu.lean
│
├── SunTzu/
│   │
│   ├── Foundations/
│   │   ├── Knowledge.lean
│   │   ├── Probability.lean
│   │   ├── Decision.lean
│   │   └── Optimization.lean
│   │
│   ├── GameTheory/
│   │   ├── Basic.lean
│   │   ├── Nash.lean
│   │   ├── Dominance.lean
│   │   └── RepeatedGames.lean
│   │
│   ├── Chapters/
│   │   ├── Chapter01_Planning.lean
│   │   ├── Chapter02_WarfareCost.lean
│   │   ├── Chapter03_NoBattle.lean
│   │   ├── Chapter04_Position.lean
│   │   ├── Chapter05_Momentum.lean
│   │   ├── Chapter06_Knowledge.lean
│   │   ├── Chapter07_Maneuver.lean
│   │   ├── Chapter08_Adaptation.lean
│   │   ├── Chapter09_Movement.lean
│   │   ├── Chapter10_Terrain.lean
│   │   ├── Chapter11_Situations.lean
│   │   ├── Chapter12_Risk.lean
│   │   └── Chapter13_Intelligence.lean
│   │
│   └── Counterexamples/
│       ├── Peace.lean
│       ├── Knowledge.lean
│       ├── Adaptation.lean
│       └── ResourceLimits.lean
│
├── README.md
├── CHAPTER_MAP.md
└── lakefile.toml
```

### Design principles

1. Reuse mathematical definitions across chapters.
2. Keep assumptions explicit.
3. Separate assumptions from conclusions.
4. Write counterexamples as first-class artifacts.
5. Prefer small, composable theorems.
6. Avoid encoding philosophical statements as mathematical facts without an explicit interpretation.

---

## 8. Standard Workflow for Each Principle

Every chapter should follow the same research process.

### Step 1 — Extract the principle

Record the original Chinese text, a translation, and the intended interpretation.

### Step 2 — State a formal hypothesis

For example:

"Mutual peace is a Nash equilibrium."

### Step 3 — Define the assumptions

Specify:

- Players.
- Available actions.
- Payoffs.
- Information available to each player.
- Environmental constraints.

### Step 4 — Prove the positive result

Establish the theorem under the chosen assumptions.

### Step 5 — Search for counterexamples

Change one or more assumptions and determine whether the theorem still holds.

### Step 6 — Refine the original principle

Instead of saying:

"Peace is always the best strategy."

We might derive:

"Peace is a stable strategic outcome when neither player has a profitable unilateral incentive to escalate."

### Step 7 — Record the conclusion

Each chapter should have:

- Original principle.
- Formal interpretation.
- Assumptions.
- Lean definitions.
- Proven theorems.
- Counterexamples.
- Refined conclusion.
- Open research questions.

---

## 9. Development Roadmap

I recommend a staged implementation rather than immediately formalizing all 13 chapters.

| Phase | Deliverable | Completion criteria |
|---|---|---|
| 0 | Lean project foundation | Reproducible `lake build` |
| 1 | Game theory foundation | Verified game, payoff, Nash, dominance definitions |
| 2 | Chapter 3: No Battle | Positive theorem and counterexample |
| 3 | Chapter 6: Knowledge | Formalize knowledge, information, and decision quality |
| 4 | Chapter 8: Adaptation | Compare fixed and adaptive strategies |
| 5 | Chapter 13: Intelligence | Formalize signal reliability and Bayesian decisions |
| 6 | Remaining chapters | Reusable models and chapter-specific theorems |
| 7 | Research synthesis | A verified collection of claims, assumptions, and counterexamples |

### Suggested immediate milestones

**Milestone 1 — Build the mathematical foundation**

Create reusable Lean structures for:

- Games.
- Players.
- Actions.
- Payoffs.
- Best responses.
- Nash equilibria.
- Dominant strategies.

**Milestone 2 — Complete Chapter 3**

Prove that peace can be stable, but is not universally stable.

**Milestone 3 — Introduce uncertainty**

Extend the game model to include uncertain outcomes and incomplete information.

**Milestone 4 — Compare strategies**

Investigate whether cooperation, negotiation, adaptation, and intelligence improve expected utility under different assumptions.

---

## 10. Tooling and Development Practices

### Core tools

| Tool | Purpose |
|---|---|
| Lean 4 | Formal definitions and theorem proving |
| Lake | Dependency and project management |
| Mathlib | Advanced mathematical foundations |
| Python | Numerical experiments and simulations |
| Jupyter / Marimo | Interactive exploration |
| Git | Version control and research history |

### Recommended development loop

1. Explore an idea in Python.
2. Build a small mathematical model.
3. Identify its assumptions.
4. Formalize the model in Lean.
5. Prove the properties that follow.
6. Search for counterexamples.
7. Update the interpretation.

Python is useful for discovering patterns, but Lean should be responsible for verifying the formal claims.

---

## 11. Research Quality and Limitations

There are three important limitations.

### 11.1 Formal correctness is not historical correctness

A proof cannot establish that our interpretation accurately captures Sun Tzu's original intent.

### 11.2 A mathematical model is not reality

A game with two players and two actions is useful for exploring strategic incentives, but real conflicts involve many players, changing objectives, uncertainty, and institutional constraints.

### 11.3 A theorem is only as meaningful as its assumptions

A theorem can be mathematically correct while its assumptions are unrealistic.

We should therefore treat assumption analysis as seriously as theorem proving.

---

## 12. Expected Research Outputs

At the end of the project, I expect the following deliverables:

1. **A Lean 4 library** containing reusable mathematical foundations.
2. **A formalized interpretation** of selected principles from all 13 chapters.
3. **A theorem collection** establishing which conclusions follow from explicit assumptions.
4. **A counterexample collection** exposing overly broad or invalid interpretations.
5. **A research notebook** containing numerical simulations and exploratory experiments.
6. **A final research document** explaining what we have proved, challenged, and learned.

A particularly interesting final output would be a table like this:

| Principle | Formal claim | Result | Important condition |
|---|---|---|---|
| 知彼知己 | Knowledge guarantees victory | Refuted in a general model | Knowledge does not eliminate all external constraints |
| 不战而屈人之兵 | Peace is always optimal | Refuted as a universal claim | Depends on payoffs and incentives |
| 兵无常势 | Adaptive strategies are always superior | Requires conditions | Depends on the environment and adaptation costs |
| 用间 | More intelligence improves decisions | Requires conditions | Depends on signal reliability and information costs |

---

## 13. Final Vision

The ultimate ambition is to turn *The Art of War* into a formal research playground for strategic reasoning.

We are not trying to show that an ancient book is mathematically correct.

We are asking a more interesting question:

**Which strategic principles survive rigorous mathematical scrutiny, which require additional assumptions, and which fail under carefully constructed counterexamples?**

That is the real value of combining Sun Tzu with Lean 4.

> Don't just prove the book. Challenge it.
