# A Lean 4 Research Roadmap for Sun Tzu's *The Art of War*

## Core Research Principle

> **Don't just prove the book; challenge it.**

We do not assume Sun Tzu is always right.  
We do not assume Sun Tzu is wrong.

We formalize his strategic claims, expose their assumptions, prove their valid consequences, and actively search for counterexamples.

A successful counterexample is as valuable as a successful proof.

The objective is not to translate *The Art of War* word by word into Lean 4. It is to build a mathematical and computational framework for examining its strategic principles.

---

# 1. Research Objectives

The project aims to answer three questions:

1. **What can we prove?** Under what assumptions are Sun Tzu's strategic principles mathematically valid?
2. **What can we challenge?** Under what conditions do these principles fail?
3. **What can we improve?** Can we derive more precise strategic principles by identifying missing assumptions and boundary conditions?

The project will use Lean 4 as a formal verification environment.

Lean can verify that a theorem follows from its formal definitions and assumptions. It cannot independently establish that those definitions accurately represent historical warfare or real-world strategic behavior.

Therefore, every formal result should distinguish between:

- The original strategic claim.
- Our mathematical interpretation.
- The assumptions required.
- The formal proof.
- Counterexamples and limitations.
- The revised strategic principle, if necessary.

# 2. Mathematical Foundations

We will gradually develop reusable mathematical libraries.

| Mathematical area | Purpose |
|---|---|
| Logic and set theory | Formalize propositions, assumptions, and relations |
| Game theory | Model competing strategic agents and equilibria |
| Decision theory | Model choices under uncertainty |
| Probability theory | Model intelligence, deception, and uncertainty |
| Optimization | Model resource allocation and strategic objectives |
| Operations research | Model logistics, scheduling, and constraints |
| Control theory | Model dynamic strategy and adaptation |
| Information theory | Model information advantage and intelligence |
| Robust optimization | Model uncertain environments and worst-case outcomes |
| Mechanism design | Model incentives, alliances, and cooperation |

## 2.1 Reusable formal structures

The project should eventually include:

- `StrategicAgent`
- `Action`
- `Strategy`
- `Utility`
- `NormalFormGame`
- `ExtensiveFormGame`
- `Information`
- `Belief`
- `Resource`
- `Constraint`
- `Objective`
- `Environment`
- `StrategicOutcome`

These structures will support the formalization of individual chapters.

# 3. Chapter-by-Chapter Roadmap

## Chapter 1 — 始计 (Laying Plans)

**Core question:** Can strategic success be evaluated before action begins?

### Mathematical foundations
- Multi-criteria decision analysis
- Weighted utility functions
- Constraint satisfaction
- Sensitivity analysis
- Decision theory

### What we want to prove

1. Under explicitly defined conditions, a strategy with a better evaluation score is preferable.
2. If all relevant factors are correctly measured and weighted, maximizing the evaluation function maximizes the modeled objective.
3. Feasibility constraints can eliminate strategies that appear attractive under an unconstrained evaluation.

### What we want to challenge

1. Are the five factors sufficient to evaluate strategic success?
2. Can a strategy with a lower initial evaluation score outperform a higher-scoring strategy?
3. Are the factors independent, or do they interact?
4. Can incorrect weights produce systematically wrong decisions?
5. Does an evaluation performed before action remain valid when the environment changes?

### Lean 4 deliverables

- Define a strategic evaluation model.
- Prove basic properties of weighted evaluation.
- Construct examples where rankings change under different weights.
- Formalize feasibility and constraint violations.
- Construct counterexamples to the claim that the highest initial score always wins.

**Expected conclusion:** Planning is valuable, but its quality depends on the completeness of the model, the reliability of information, and the stability of assumptions.

---

## Chapter 2 — 作战 (Waging War)

**Core question:** How do cost, duration, and resource consumption affect strategic success?

### Mathematical foundations
- Operations research
- Resource allocation
- Cost optimization
- Dynamic programming
- Time-dependent utility

### What we want to prove

1. Under a fixed resource budget, resource consumption limits the feasible duration of an operation.
2. If costs accumulate over time and benefits remain unchanged, extending an operation reduces net utility.
3. There are conditions under which minimizing operation duration maximizes net utility.

### What we want to challenge

1. Is a shorter operation always better?
2. Can a longer operation produce a better outcome because of information accumulation or strategic positioning?
3. Does resource efficiency necessarily imply strategic efficiency?
4. Can investing more resources initially reduce total long-term cost?
5. Is the cheapest strategy always the best strategy?

### Lean 4 deliverables

- Define resource budgets and consumption functions.
- Model operation duration and cumulative costs.
- Prove resource feasibility constraints.
- Construct examples where longer operations outperform shorter ones.
- Compare short-term and long-term utility.

**Expected conclusion:** Duration and cost matter, but the optimal duration depends on how benefits, risks, and resource consumption evolve over time.

---

## Chapter 3 — 谋攻 (Attack by Stratagem)

**Core question:** Under what conditions can victory without fighting be a stable strategic outcome?

### Mathematical foundations
- Normal-form game theory
- Nash equilibrium
- Dominant strategies
- Incentive compatibility
- Social welfare

### What we want to prove

1. If peaceful behavior is a best response for every player, mutual peace is a Nash equilibrium.
2. If peaceful behavior is weakly dominant for both players, mutual peace is a Nash equilibrium.
3. A stable peaceful outcome can exist without direct conflict.

### What we want to challenge

1. Is mutual peace always a Nash equilibrium?
2. Can unilateral escalation be profitable?
3. Can mutual peace be stable but socially inefficient?
4. Can fighting be individually rational even when it is collectively harmful?
5. Is avoiding conflict always preferable to fighting?

### Initial counterexample: Game A

| Player 1 | Player 2 | Utility 1 | Utility 2 |
|---|---|---:|---:|
| Peace | Peace | 3 | 3 |
| Fight | Peace | 4 | 0 |
| Peace | Fight | 0 | 4 |
| Fight | Fight | 1 | 1 |

Mutual peace is not a Nash equilibrium because either player can improve their payoff by unilaterally choosing to fight.

### Contrasting example: Game B

| Player 1 | Player 2 | Utility 1 | Utility 2 |
|---|---|---:|---:|
| Peace | Peace | 3 | 3 |
| Fight | Peace | 0 | 2 |
| Peace | Fight | 2 | 0 |
| Fight | Fight | 1 | 1 |

Here, peace is weakly dominant for both players, so mutual peace is a Nash equilibrium.

### Lean 4 deliverables

- Build a reusable normal-form game library.
- Define best responses and Nash equilibrium.
- Define dominant strategies.
- Prove that dominant strategies form a Nash equilibrium.
- Prove that mutual peace is not universally a Nash equilibrium.
- Formalize the two counterexample games.
- Investigate the difference between equilibrium stability and social optimality.

**Expected conclusion:** The stability of peace depends on incentives and payoff structures, not merely on the desirability of peace.

---

## Chapter 4 — 军形 (Tactical Dispositions)

**Core question:** Can strategic victory be guaranteed by first making oneself difficult to defeat?

### Mathematical foundations
- Safety and reliability engineering
- Robust optimization
- Minimax optimization
- Constraint satisfaction
- Risk analysis

### What we want to prove

1. A strategy satisfying all defined defensive constraints is feasible within the model.
2. A strategy can reduce exposure to adverse outcomes without guaranteeing victory.
3. Under specified assumptions, improving defensive robustness reduces worst-case loss.

### What we want to challenge

1. Does being difficult to defeat imply the ability to win?
2. Can excessive defense prevent an agent from exploiting opportunities?
3. Is minimizing worst-case loss always the best strategy?
4. Can a robust strategy perform worse than an aggressive strategy under favorable conditions?
5. Can defensive strength become a source of strategic rigidity?

### Lean 4 deliverables

- Define defensive feasibility.
- Define worst-case loss.
- Formalize robust strategy selection.
- Prove conditions for bounded loss.
- Construct examples where defensive stability does not imply victory.

**Expected conclusion:** Defense can establish resilience, but resilience and victory are different objectives.

---

## Chapter 5 — 兵势 (Energy)

**Core question:** How can a small initial advantage be amplified into a large strategic effect?

### Mathematical foundations
- Dynamical systems
- Nonlinear systems
- Control theory
- Feedback loops
- Combinatorial optimization

### What we want to prove

1. Under certain conditions, coordinated actions produce greater effects than isolated actions.
2. A positive feedback system can amplify an initial advantage.
3. Timing and coordination can change the outcome even when total resources remain constant.

### What we want to challenge

1. Does concentration of force always outperform dispersion?
2. Can feedback amplify errors as well as advantages?
3. Does momentum always persist?
4. Can an apparently strong position collapse because of instability?
5. Can decentralized coordination outperform centralized control?

### Lean 4 deliverables

- Define a dynamic strategic system.
- Model amplification and feedback.
- Prove properties of selected recurrence relations.
- Model coordination effects.
- Construct examples of positive and negative feedback.

**Expected conclusion:** Strategic momentum is a dynamic property. It can amplify advantages, but it can also amplify mistakes and instability.

---

## Chapter 6 — 虚实 (Weaknesses and Strengths)

**Core question:** How can an agent exploit the distribution of an opponent's resources and attention?

### Mathematical foundations
- Resource allocation
- Optimization
- Game theory
- Information asymmetry
- Adversarial decision-making

### What we want to prove

1. Under limited resources, allocating effort toward an opponent's weakest point can improve expected utility.
2. An agent's allocation strategy affects the opponent's available responses.
3. Diversion can create an opportunity when an opponent has limited response capacity.

### What we want to challenge

1. Is attacking the weakest point always optimal?
2. Can a seemingly weak position be a deliberate trap?
3. Can concentrating resources create vulnerabilities elsewhere?
4. Is deception necessary for exploiting an opponent's allocation?
5. Can an opponent deliberately expose a weakness to manipulate our decisions?

### Lean 4 deliverables

- Define resource allocation games.
- Model strategic vulnerabilities.
- Prove selected allocation properties.
- Model deceptive and adversarial configurations.
- Construct counterexamples to naive weakest-point strategies.

**Expected conclusion:** Weakness and strength are relational and context-dependent. Their strategic value depends on how both sides allocate resources and react.

---

## Chapter 7 — 军争 (Military Maneuvering)

**Core question:** How should an agent balance speed, distance, resources, and coordination?

### Mathematical foundations
- Graph theory
- Shortest-path algorithms
- Scheduling
- Multi-agent coordination
- Time-dependent optimization

### What we want to prove

1. Under fixed travel costs, a shortest feasible route minimizes travel distance.
2. A route with minimum distance need not minimize total operational cost.
3. Coordination constraints can change the optimal route or schedule.

### What we want to challenge

1. Is the shortest route always the best route?
2. Can a slower route provide a strategic advantage?
3. Does faster movement always improve the probability of success?
4. Can coordination costs outweigh the benefits of speed?
5. Can an opponent manipulate route selection?

### Lean 4 deliverables

- Define a strategic graph.
- Formalize paths and route costs.
- Prove shortest-path properties for restricted models.
- Add time and resource constraints.
- Construct examples where the shortest path is strategically inferior.

**Expected conclusion:** Maneuvering is a multi-objective optimization problem, not merely a problem of minimizing distance or time.

---

## Chapter 8 — 九变 (Variation in Tactics)

**Core question:** When should an agent abandon its original plan and adapt?

### Mathematical foundations
- Decision theory
- Markov decision processes
- Dynamic programming
- Reinforcement learning
- Switching-cost optimization

### What we want to prove

1. Under changing environmental conditions, a fixed strategy can become suboptimal.
2. If the expected benefit of switching exceeds the switching cost, adaptation can improve utility.
3. A strategy that is optimal in one state need not remain optimal in another.

### What we want to challenge

1. Is adapting quickly always beneficial?
2. Can frequent strategy changes reduce performance?
3. Can switching costs make commitment optimal?
4. Can an agent overreact to noisy information?
5. Is a fixed strategy sometimes more robust than an adaptive one?

### Lean 4 deliverables

- Define state-dependent strategies.
- Model switching costs.
- Prove conditions for beneficial adaptation.
- Formalize simple Markov decision processes.
- Construct counterexamples involving noisy observations and over-adaptation.

**Expected conclusion:** Adaptability is valuable when environmental changes are meaningful and switching costs are properly considered.

---

## Chapter 9 — 行军 (The Army on the March)

**Core question:** What can be inferred from observable behavior and environmental signals?

### Mathematical foundations
- Bayesian inference
- Statistical decision theory
- Signal detection
- Probabilistic reasoning
- Observability

### What we want to prove

1. Under specified probabilistic assumptions, observations can update beliefs about hidden states.
2. Reliable signals can improve decision quality.
3. Multiple independent observations can provide more evidence than a single observation.

### What we want to challenge

1. Are observed signals reliable indicators of hidden intentions?
2. Can multiple signals be correlated and therefore misleading?
3. Can an opponent deliberately manipulate observable behavior?
4. Can false positives lead to worse decisions than missing a signal?
5. Is more information always better?

### Lean 4 deliverables

- Define hidden states and observable signals.
- Formalize Bayesian updates.
- Model false positives and false negatives.
- Prove selected properties of posterior beliefs.
- Construct examples of misleading signals and correlated evidence.

**Expected conclusion:** Observation supports inference, but inference depends on the reliability, independence, and interpretation of evidence.

---

## Chapter 10 — 地形 (Terrain)

**Core question:** How does the environment constrain and shape strategic choices?

### Mathematical foundations
- Graph theory
- Spatial optimization
- Constraint programming
- Risk modeling
- Environmental decision theory

### What we want to prove

1. Environmental constraints can change the set of feasible strategies.
2. A strategy optimal in one environment may be infeasible or suboptimal in another.
3. The value of a position depends on both its properties and the agents' objectives.

### What we want to challenge

1. Can a favorable position become unfavorable after conditions change?
2. Is the same terrain equally advantageous to both sides?
3. Can environmental complexity make a theoretically optimal strategy impractical?
4. Does environmental advantage compensate for inferior resources?
5. Can an agent exploit an opponent's assumptions about the environment?

### Lean 4 deliverables

- Define environments and terrain graphs.
- Model accessibility and movement constraints.
- Formalize environment-dependent utility.
- Prove feasibility changes under environmental constraints.
- Construct examples where the same position has different values for different agents.

**Expected conclusion:** The environment is not merely a background condition; it is part of the strategic system.

---

## Chapter 11 — 九地 (The Nine Situations)

**Core question:** How should strategy change according to the agent's position and commitment?

### Mathematical foundations
- State machines
- Game theory
- Decision theory
- Behavioral economics
- Dynamic optimization

### What we want to prove

1. Different strategic states can rationally require different actions.
2. Commitment can alter incentives and future choices.
3. Under certain conditions, limited options can increase coordination or commitment.

### What we want to challenge

1. Does removing retreat options always improve commitment?
2. Can extreme pressure produce irrational or destructive behavior?
3. Is a unified response always better than individual flexibility?
4. Can commitment become a sunk-cost trap?
5. Can an opponent manipulate the conditions that determine our strategic state?

### Lean 4 deliverables

- Define strategic states and transitions.
- Model commitment and available actions.
- Formalize state-dependent policies.
- Prove selected properties of commitment.
- Construct counterexamples where commitment reduces expected utility.

**Expected conclusion:** Commitment can strengthen coordination, but it can also eliminate valuable options and create irreversible risks.

---

## Chapter 12 — 火攻 (Attack by Fire)

**Core question:** How should an agent evaluate actions with delayed effects, externalities, and uncontrollable consequences?

### Mathematical foundations
- Risk analysis
- Causal modeling
- Dynamic systems
- Externality modeling
- Stochastic optimization

### What we want to prove

1. Actions with indirect effects require broader outcome modeling.
2. A strategy with high immediate utility can have negative long-term utility.
3. Under defined risk assumptions, accounting for externalities can change the optimal decision.

### What we want to challenge

1. Can an action's consequences be reliably controlled?
2. Can a successful immediate action create a larger future risk?
3. Is a high-impact strategy necessarily better than a low-impact one?
4. Can externalities outweigh the intended benefits?
5. Can the same action benefit one agent while harming another?

### Lean 4 deliverables

- Define actions with direct and indirect effects.
- Model delayed consequences.
- Formalize expected utility and risk.
- Prove selected conditions for long-term optimality.
- Construct examples where immediate success produces long-term failure.

**Expected conclusion:** Strategic actions must be evaluated by their complete consequences, not only their immediate effects.

---

## Chapter 13 — 用间 (The Use of Spies)

**Core question:** How does information acquisition change strategic decision-making?

### Mathematical foundations
- Information theory
- Bayesian decision theory
- Value of information
- Statistical inference
- Information economics

### What we want to prove

1. Under appropriate assumptions, additional information cannot reduce the optimal expected utility when it can be ignored at no cost.
2. Information acquisition can improve decision quality when it changes the selected action.
3. The value of information depends on its reliability and acquisition cost.

### What we want to challenge

1. Is more information always better?
2. Can inaccurate intelligence be worse than having no intelligence?
3. Can information become obsolete before it is used?
4. Can an adversary manipulate intelligence channels?
5. Is information worth acquiring when its cost exceeds its expected benefit?
6. Can an agent make worse decisions because it over-trusts intelligence?

### Lean 4 deliverables

- Define information channels and observations.
- Formalize beliefs and Bayesian updates.
- Define expected value of information.
- Prove value-of-information properties under explicit assumptions.
- Construct examples of misleading or costly intelligence.
- Model strategic deception and information manipulation.

**Expected conclusion:** Information has strategic value only when its quality, timing, cost, and impact on decisions are properly understood.

---

# 4. Cross-Chapter Research Questions

Some of the most interesting questions cannot be answered by studying chapters independently.

We should create a second research layer that examines connections between the chapters.

| Research theme | Related chapters | Research question |
|---|---|---|
| Strategy and incentives | 1, 3, 4 | Can a strategically superior plan remain stable when incentives conflict? |
| Cost and sustainability | 2, 4, 12 | Can a successful strategy be economically unsustainable? |
| Information and deception | 6, 9, 13 | How can an agent distinguish genuine weakness from deliberate deception? |
| Adaptation and commitment | 8, 11 | When is flexibility better than commitment? |
| Environment and optimization | 7, 10 | Can a locally optimal maneuver be globally suboptimal? |
| Feedback and uncertainty | 5, 8, 9 | How does uncertainty affect the stability of strategic adaptation? |
| Intelligence and action | 1, 9, 13 | When is additional information worth its acquisition cost? |
| Victory and welfare | 3, 4, 12 | Can winning a conflict produce a worse overall outcome? |

# 5. Formal Research Methodology

Every chapter should follow the same research process.

## Step 1 — Extract the strategic principle

Identify a specific statement or principle from the chapter.

Do not attempt to formalize an entire chapter as one theorem.

## Step 2 — Translate it into a mathematical hypothesis

For example:

"Winning without fighting is always the best strategy."

Possible formal interpretation:

- Peace is a stable equilibrium.
- Peace maximizes individual utility.
- Peace maximizes total social welfare.

These are different claims and must not be conflated.

## Step 3 — Define assumptions

Explicitly state:

- Number of agents.
- Available actions.
- Utility functions.
- Information available to each agent.
- Environmental constraints.
- Time horizon.
- Risk preferences.

## Step 4 — Prove conditional theorems

Prove what follows from the assumptions.

A theorem should communicate its assumptions, not hide them.

## Step 5 — Search for counterexamples

Try to construct the smallest possible model that violates the proposed universal claim.

Useful techniques include:

- Finite enumeration.
- Exhaustive search over small games.
- Boundary-case analysis.
- Alternative utility functions.
- Adversarial environments.
- Changes to uncertainty assumptions.

## Step 6 — Refine the strategic principle

If a universal statement fails, determine whether a more precise conditional statement survives.

For example:

Original claim:

"Peace is always preferable."

Refined claim:

"Mutual peace is a stable equilibrium when neither player can improve their utility through unilateral escalation."

## Step 7 — Record the research result

Each formalized principle should have a research record:

| Field | Description |
|---|---|
| Original principle | The source statement |
| Formal hypothesis | Mathematical interpretation |
| Assumptions | Conditions of the model |
| Theorem | What has been proved |
| Counterexample | A model that violates a stronger claim |
| Limitations | What the formalization does not capture |
| Revised principle | A more precise formulation |
| Textual fidelity | Does the source text already qualify the claim? Grade: literal, interpretive or straw-man (see §10.2) |
| Non-vacuity | Existence of the objects the theorems quantify over (see §10.2) |
| Result type | Definitional, lemma or substantive (see §10.2) |

# 6. Proposed Development Roadmap

The project should be developed incrementally. Each stage should produce a working Lean library and a meaningful research result.

## Phase 1 — Mathematical Foundation

**Status: mostly done** (see §10.1)

**Scope:** Build reusable formal structures.

Deliverables:

- Basic logic and definitions.
- Utility and preference models.
- Finite action spaces.
- Normal-form games.
- Basic optimization and constraints.
- Counterexample patterns.

Exit criteria:

- `lake build` succeeds.
- Definitions are reusable across chapters.
- Examples are separated from general mathematical definitions.

## Phase 2 — Chapter 3 as the First Complete Case Study

**Status: done** (the equilibrium-existence gap is closed; see §10.1)

**Scope:** Formalize the relationship between conflict, incentives, and peaceful equilibrium.

Deliverables:

- Nash equilibrium.
- Best responses.
- Dominant strategies.
- Game A and Game B.
- Proof that peace is not universally a Nash equilibrium.
- Proof that peace can be a Nash equilibrium.
- Exploration of social welfare versus equilibrium stability.

Exit criteria:

- All proofs compile.
- Counterexamples are explicit.
- The chapter has a written mathematical conclusion.

## Phase 3 — Chapters 1, 2, and 4

**Status: done** (first pass; see §10.1)

**Scope:** Planning, cost, defense, and robustness.

Deliverables:

- Multi-criteria evaluation.
- Resource constraints.
- Time-dependent cost.
- Robustness and worst-case loss.
- Counterexamples to simplistic optimization principles.

## Phase 4 — Chapters 5, 6, 7, and 10

**Status: Chapter 6 done; 5, 7, 10 not started. Revised order proposed in §10.3.**

**Scope:** Dynamic strategy, resource allocation, maneuvering, and environment.

Deliverables:

- Dynamic systems.
- Allocation models.
- Graph-based movement.
- Environment-dependent constraints.
- Examples of local versus global optimality.

## Phase 5 — Chapters 8, 9, 11, and 13

**Scope:** Adaptation, observation, commitment, and intelligence.

Deliverables:

- State-dependent policies.
- Bayesian inference.
- Information channels.
- Value of information.
- Switching costs.
- Commitment models.

## Phase 6 — Chapter 12 and Cross-Chapter Research

**Scope:** Delayed effects, externalities, and strategic consequences.

Deliverables:

- Dynamic risk models.
- Causal dependencies.
- Long-term utility.
- Cross-chapter theorems.
- A collection of formal counterexamples.

## Phase 7 — Research Synthesis

**Scope:** Produce a formal research companion to *The Art of War*.

Deliverables:

- A Lean 4 library organized by chapter.
- A theorem and counterexample catalogue.
- Mathematical explanations of each result.
- A research report documenting which principles survive formal examination.
- A list of open questions.

# 7. Project Architecture

Suggested initial structure:

```text
SunTzuLean/
├── lakefile.toml
├── lean-toolchain
├── SunTzu.lean
│
├── SunTzu/
│   ├── Foundations/
│   │   ├── Utility.lean
│   │   ├── Strategy.lean
│   │   ├── Decision.lean
│   │   └── Constraints.lean
│   │
│   ├── GameTheory/
│   │   ├── Basic.lean
│   │   ├── BestResponse.lean
│   │   ├── Nash.lean
│   │   └── Dominance.lean
│   │
│   ├── Optimization/
│   │   ├── Basic.lean
│   │   ├── Robust.lean
│   │   └── Dynamic.lean
│   │
│   ├── Information/
│   │   ├── Probability.lean
│   │   ├── Bayesian.lean
│   │   └── ValueOfInformation.lean
│   │
│   ├── Chapters/
│   │   ├── Chapter01_Planning.lean
│   │   ├── Chapter02_WagingWar.lean
│   │   ├── Chapter03_NoBattle.lean
│   │   ├── Chapter04_TacticalDispositions.lean
│   │   ├── Chapter05_Energy.lean
│   │   ├── Chapter06_WeaknessesAndStrengths.lean
│   │   ├── Chapter07_Maneuvering.lean
│   │   ├── Chapter08_Variation.lean
│   │   ├── Chapter09_ArmyOnTheMarch.lean
│   │   ├── Chapter10_Terrain.lean
│   │   ├── Chapter11_NineSituations.lean
│   │   ├── Chapter12_FireAttack.lean
│   │   └── Chapter13_Intelligence.lean
│   │
│   └── Counterexamples/
│       ├── Chapter01.lean
│       ├── Chapter02.lean
│       ├── Chapter03.lean
│       └── ...
│
└── README.md
```

The architecture is provisional. We should avoid building an overly abstract framework before the first few case studies reveal which abstractions are genuinely reusable.

# 8. Research Quality Standards

We should adopt the following rules.

1. **No theorem without assumptions.** Every theorem must make its assumptions explicit.
2. **No universal claim without counterexample search.** Attempt to falsify every broad strategic statement.
3. **No hidden interpretation.** Explain how the original principle was translated into mathematics.
4. **No confusing stability with optimality.** Nash equilibrium, social welfare, and individual utility are distinct.
5. **No confusing model correctness with real-world correctness.** Lean proves the formal model, not the historical or empirical interpretation.
6. **No unnecessary abstraction.** Build reusable libraries only when they help multiple research cases.
7. **Reproducibility.** Every example and theorem must compile with the declared Lean toolchain.
8. **Non-vacuity.** A theorem of the form "every equilibrium satisfies P" needs a companion proof that an equilibrium exists.
9. **Textual fidelity.** State what the source passage actually claims before refuting a reading of it. Do not attack a straw man.
10. **Label the result type.** Mark each result as definitional, lemma or substantive. A chapter should contain at least one substantive result whose proof is not a single `decide` on one instance.
11. **Say how often, not only whether.** Prefer parametric thresholds or exhaustive enumeration over a hand-picked counterexample when it is feasible.

# 9. What Success Looks Like

The project should not aim to prove that Sun Tzu was right about everything.

A more meaningful outcome would be:

- Some principles are proved under clearly defined assumptions.
- Some universal claims are refuted by counterexamples.
- Some principles are found to be incomplete.
- Some principles are refined into more precise conditional statements.
- Some strategic ideas are connected to modern mathematical disciplines.
- The resulting Lean library becomes a reusable framework for formal strategic reasoning.

## Final Research Philosophy

> The purpose of formalization is not to turn ancient wisdom into unquestionable mathematics.
>
> It is to make strategic claims precise enough that they can be tested, challenged, and improved.

**Don't just prove the book; challenge it.**

---

# 10. Review Notes and Proposed Revisions (December 2026)

These notes were written after formalizing Chapters 1, 2, 3, 4 and 6. They record what the work showed about the roadmap. They propose changes; they do not replace the sections above.

## 10.1 Status snapshot

| Phase | Status | Where |
|---|---|---|
| 1. Foundations | Mostly done. Normal-form games, best response, Nash, dominance, sequential games, decision problems with signals, robust criteria. Utility and preference models and general constraints are not built. | `GameTheory/`, `Foundations/Decision`, `Optimization/Robust` |
| 2. Chapter 3 | Done. The earlier gap (existence of the equilibria the deterrence theorems quantify over, and the `r = 0` case) is closed: `deterrence_iff`. | `Chapter3.md` |
| 3. Chapters 1, 2, 4 | Done (first pass). | `Chapter1.md`, `Chapter2.md`, `Chapter4.md` |
| 4a. Foundations | In progress. Done: Chapter 3 gap closed; mixed strategies (`GameTheory/Mixed`) with the unique mixed equilibrium of Chapter 6's front game. Extensive-form (perfect information) game trees with backward induction (`GameTheory/Extensive`, proved `bi_isSPE`) and Chapter 3's deterrence game and 謀→交→兵 escalation ladder on top of it (`GameTheory/Chapter03Ladder`). Not done: imperfect information (information sets), probability and belief layer. | `Chapter3.md`, `Chapter6.md` |
| 4. Chapters 5, 6, 7, 10 | Chapter 6 done (with the 知彼知己 ladder). Chapters 5, 7, 10 not started. | `Chapter6.md` |
| 5-7 | Chapter 8 done (one file, `Known` and `Noisy` parts, `Chapter8.md`). Chapter 9 first pass: signs, correlation, manipulation, false positives (`Chapter9.md`). Chapter 13 first pass: value of a spy, 反間 (`Chapter13.md`); others not started. | `Chapter8.md`, `Chapter9.md`, `Chapter13.md` |

## 10.2 What building five chapters showed

1. **The source text often already contains the nuance.** 不殆 means "not in peril", not "wins". 勝可知，而不可為 ("victory can be known but not made") already separates being unbeatable from winning. The first version of Chapter 6 refuted "knowledge implies victory", which the text never claims. Hence the textual-fidelity rule (§8, rule 9).
2. **Some roadmap targets are definitional.** "Dominant strategies form a Nash equilibrium" and "if the model is correct, maximizing the score maximizes the objective" hold by construction. They are useful lemmas but not findings. Hence the result-type label (rule 10).
3. **Universal-claim refutations by one hand-picked example are weak evidence.** They show a claim can fail, not how easily. The stronger results so far were exact conditions: Chapter 2's marginal condition for extending a campaign, Chapter 3's threshold on the defender's payoff, Chapter 4's prior-dependence. Hence rule 11.
4. **Vacuity is a real risk.** Quantifying over equilibria without proving any exists would make a theorem hold for the wrong reason. Hence rule 8.
5. **Hand-picked numbers.** Every payoff table so far is illustrative. Results should be reported as properties of the model, never of warfare.
6. **Prior knowledge is the recurring missing piece.** Chapters 4 and 6 both needed a prior or beliefs, and used integer weights as a stand-in.

## 10.3 Proposed re-ordering of Phase 4 onward

Order by shared mathematics rather than chapter number.

**Phase 4a: foundations that several chapters need**
- A probability and belief layer (`Information/`): start with integer weights, move to rationals or Mathlib once the decision in §10.4 is made.
- Mixed strategies for normal-form games. Chapter 6's front game has no pure equilibrium; the unique mixed equilibrium is the natural theorem.
- A genuine extensive-form game type (trees, histories, information sets). The current `Sequential.lean` supports exactly one move per player, which cannot express Chapter 3's ladder (上兵伐謀 → 伐交 → 伐兵 → 攻城) or any multi-stage chapter.
- Close the Chapter 3 gap: equilibrium existence and the `r = 0` case.

**Phase 4b: deception as the second flagship case study (Chapters 6, 9, 13)**
Chapters 6, 9 and 13 together address 兵者，詭道也 (warfare is the way of deception). The cross-chapter theme "How can an agent distinguish genuine weakness from deliberate deception?" (§4) is an incomplete-information game, and Chapter 6's bait game is already a seed. Build this once, after the foundations, rather than three times.

**Phase 4c: remaining dynamics and environment**
- Chapter 5 (feedback and amplification) once a dynamic-system definition exists.
- Chapters 7 and 10, as they stay informative.

**Phase 5: Chapters 8 and 11** (adaptation and commitment) on top of the extensive-form and belief layers; Chapter 13's value of information can reuse `Foundations/Decision`.

**Phase 6 and cross-chapter research: interleave.** Add one cross-chapter theorem at the end of each phase instead of leaving them all for the end. Chapter 12 is fairly self-contained and can move earlier.

## 10.4 Engineering decisions to make

1. **Mathlib. Decided (December 2026): adopted, in a single library `SunTzu`.** Chapters that need only core Lean do not import it. Original note: Probability, graph shortest paths and recurrences are painful without it. Integer weights carried Chapters 1-6. Decide before Phase 4a. Cost: build time and cache availability.
2. **Continuous integration.** Rule 7 (reproducibility) has no automation behind it. Add a workflow that runs `lake build` on each pull request.
3. **Catalogue now, not in Phase 7.** Maintain a table of every theorem and counterexample with its result type, chapter and file, updated with each chapter.
4. **Update §7 (architecture).** The suggested `Counterexamples/`, `BestResponse.lean`, `Nash.lean` and `Dominance.lean` files were not needed: counterexamples live in the chapter files and the game library is in `GameTheory/Basic.lean`. Rule 6 argues for keeping it that way, so the diagram should be updated to match.

## 10.5 Chapters at risk of being toys

Chapters 7 (shortest path), 10 (terrain labels) and 11 (the nine situations) risk becoming small models with no real finding. The roadmap already allows "undetermined" outcomes (§9). Use it freely: a chapter whose honest result is "this principle is not formalizable in a way that tests it" is a valid result, provided the reason is recorded.

## 11. Proof map

Three views of the same project: the module dependency layers, the general's decision flow through the book, and the verdicts on the book's claims. Status colours in the diagrams: green = proven, amber = conditional or partial, grey = not started. Update this section whenever a chapter changes status.

### 11.1 Module layers (dependency graph, not a tree)

A module may have several parents (for example `Mixed` is used by Chapter 6, `Decision` by `Knowledge` and `Robust`), so the shape is a DAG.

```mermaid
flowchart TD
  L0["Layer 0: Mathlib and core Lean"]
  subgraph L1["Layer 1: foundations"]
    Dec["Foundations/Decision"]
    GTB["GameTheory/Basic"]
    Inf["Information/ (planned: beliefs, probability)"]
  end
  subgraph L2["Layer 2: extensions"]
    Know["Foundations/Knowledge"]
    Rob["Optimization/Robust"]
    Seq["GameTheory/Sequential"]
    Mix["GameTheory/Mixed"]
    Ext["GameTheory/Extensive"]
    C3G["GameTheory/Chapter03Games"]
  end
  subgraph L3["Layer 3: chapters"]
    C1["Ch1 Planning"]
    C2["Ch2 Waging War"]
    C3["Ch3 No Battle"]
    C3L["Ch3 Ladder"]
    C4["Ch4 Dispositions"]
    C6["Ch6 Weak and Strong"]
    C8["Ch8 Adaptation"]
    C9["Ch9 March"]
    C13["Ch13 Spies"]
  end
  X["Layer 4: deception (Ch6, 9, 13), planned"]
  L0 --> L1
  Dec --> Know
  Dec --> Rob
  GTB --> Seq
  GTB --> Mix
  GTB --> C3G
  Seq --> C3G
  Rob --> C4
  GTB --> C3
  Seq --> C3
  C3G --> C3
  Ext --> C3L
  GTB --> C6
  Seq --> C6
  Mix --> C6
  Mix --> X
  Ext --> X
  Inf --> X
  C6 --> X
  C13 --> X
  classDef done fill:#d4edda,stroke:#2e7d32;
  classDef part fill:#fff3cd,stroke:#b8860b;
  classDef todo fill:#e9ecef,stroke:#6c757d;
  class Dec,GTB,Know,Rob,Seq,Mix,Ext,C3G,C1,C2,C3,C3L,C4,C6,C8,C9 done;
  class C13 part;
  class Inf,X todo;
```

### 11.2 The general's decision flow (book order of reasoning)

Knowledge (Chapter 13) is logically step 0 because it feeds every other decision; the book places it last.

```mermaid
flowchart TD
  S13["0. Know first: spies (13)"]
  S1["1. Fight at all? Five factors (1)"]
  S2["2. Can I afford a long war? (2)"]
  S3["3. Win without battle? Plan > alliances > army > siege (3)"]
  S4["4. Be unbeatable first, wait for his opening (4)"]
  S5["5. Momentum (5)"]
  S6["6. Concentrate where he is weak, hide myself (6)"]
  S7["7. Contest the ground, move fast (7)"]
  S8["8. Adapt, break rules when needed (8)"]
  S9["9-11. Read signs, terrain, commitment (9, 10, 11)"]
  S12["12. Fire attack, only when conditions fit (12)"]
  S13 --> S1 --> S2 --> S3 --> S4 --> S6 --> S8
  S4 --> S5
  S6 --> S7
  S8 --> S9 --> S12
  classDef done fill:#d4edda,stroke:#2e7d32;
  classDef part fill:#fff3cd,stroke:#b8860b;
  classDef todo fill:#e9ecef,stroke:#6c757d;
  class S1,S2,S3,S4,S6,S8 done;
  class S9 part;
  class S13 part;
  class S5,S7,S12 todo;
```

| Step | Repo result |
|---|---|
| 0. Spies (13) | Proven: an informed commander is never worse off (`bayes_ge_no_spy`); a known double agent is as valuable as a truthful spy; an unrecognised one is worse than no spy (example). Spy type is still a known parameter. |
| 1. Planning (1) | Proven: a weighted score can say "go" while the weakest link says "no". |
| 2. Cost of war (2) | Proven: extend a campaign only if marginal gain exceeds marginal cost; the optimum is interior. |
| 3. No battle (3) | Proven: deterrence works iff the threat is credible (`deterrence_iff`). Refuted: "peace is always an equilibrium". Ladder on a game tree: battle is never played. |
| 4. Dispositions (4) | Proven: maximin, expected value and regret can disagree; defence alone never wins (勝可知而不可為). |
| 6. Weak and strong (6) | Proven: the front game has no pure equilibrium, and its mixed equilibrium is unique. Refuted: "knowledge guarantees victory" (the text claims only 不殆). Open: mixed equilibria of the bait game. |
| 8. Adaptation (8) | Proven: switching-cost thresholds (follow, partly switch, hold). Refuted: "always follow the signal". |
| 9. March (9) | Proven: independent signs accumulate; a sign is worth following iff `n·c·w < a·t·(L−w)`. Challenged: correlated signs counted as independent flip the decision; a manipulable sign is useless or reversed; false positives can make following worse than ignoring. |
| 5, 7, 10, 11, 12 | Not started. |

### 11.3 Challenge map: verdicts on the book's claims

| Claim | Verdict | Condition or note |
|---|---|---|
| Know yourself and the enemy and you are not in peril | Holds | 不殆 only; fails to give victory |
| Knowledge guarantees victory | Refuted | The book does not claim it |
| Win without fighting | Conditional | The threat must be credible (r > 0) |
| Peace is always stable | Refuted | Fails when the threat is empty |
| Always adapt | Conditional | Depends on the switching cost |
| Always follow the signal | Refuted | A noisy signal is not always worth following; exact condition in Chapter 9 |
| Several signs make it certain | Conditional | Only if they are independent; correlated signs overcount |
| An observable sign reveals intent | Conditional | Not if the enemy can produce the sign at will (兵者，詭道也) |
| More intelligence is always better | Conditional | Holds if the commander knows the spy's type |

Tags: Proven, Conditional, Refuted, Undetermined, as in §9. Illustrative payoffs are not findings about warfare.
