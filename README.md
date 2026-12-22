# Sun Tzu × Lean 4 — Formalize, Prove, Challenge

A small, dependency-free Lean 4 starter project exploring selected ideas from
**The Art of War (孫子兵法)** through formal models.

The guiding principle is:

> Don't just prove the book; challenge it.

This project does **not** claim to prove that Sun Tzu's strategic advice is
universally true. Instead, it makes interpretations explicit, proves
consequences of stated assumptions, and constructs countermodels to
over-generalized readings.

## What's included

| Module | Idea | What is formalized |
|---|---|---|
| `Chapter01_Planning` | 始計 — Planning | Weighted five-factor evaluation: monotone, but the ranking depends on weights, feasibility, factor interaction and time |
| `Chapter02_WagingWar` | 作戰 — Waging war | Budget limits duration; shorter is better only when the benefit is fixed; exact condition for extending a campaign |
| `Chapter04_TacticalDispositions` | 軍形 — Dispositions | Defence bounds loss but never wins; maximin, expected value and regret disagree (`Optimization/Robust`) |
| `Chapter03_NoBattle` | 謀攻 — Attack by stratagem | Mutual peace is stable only under an explicit payoff condition (simultaneous games); deterrence works only if the threat is credible (sequential games) |
| `Foundations/Decision`, `Foundations/Knowledge` | 知彼知己，百戰不殆 | Information never hurts a single decision-maker; a graded knowledge ladder (both > one > neither); 不殆 means never below the status quo, not victory; peril arises exactly when winnable and unwinnable worlds look alike |
| `Chapter06_Knowledge` | 虛實 — Weak points and strong | Concentration beats dispersion even when outnumbered; the front game has no pure equilibrium and visible commitment loses; an apparent weakness can be bait |
| `SunTzuProb/Chapters/Chapter08_Adaptation` | 九變 — Adaptation | No action is best everywhere, but adaptation pays only below exact thresholds on switching cost and signal reliability; dynamic-programming plan proved optimal; partial adaptation is optimal at intermediate cost |
| `Chapter13_Intelligence` | 用間 — Intelligence | A reliable signal supports a correct decision; an unreliable signal can mislead |

The game-theory library (`SunTzu/GameTheory`) is two-player with pure
strategies and integer payoffs. Simultaneous games are `NormalFormGame`s;
sequential games (Player 1 moves, Player 2 observes) reuse the same type via
`toNormalForm`, with `SubgamePerfect` ruling out non-credible threats.

The remaining chapters are intentionally left as research targets rather than
filled with superficial or tautological proofs.

## Requirements

- Lean 4, pinned by `lean-toolchain` to `leanprover/lean4:v4.19.0`
- Lake (installed with Lean)

No Mathlib dependency is required.

## Run it

### 1. Install Lean 4 (macOS / Linux)

If `elan` is not installed:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Restart your terminal or load the environment:

```bash
source "$HOME/.elan/env"
```

On Windows, install elan using the official instructions:
https://lean-lang.org/install/

### 2. Enter the project

```bash
cd lean4-theartofwar
```

Lake will download the pinned Lean toolchain if needed:

```bash
lake --version
```

### 3. Build all modules

```bash
lake exe cache get   # download the prebuilt Mathlib cache (once; saves ~40 minutes)
lake build
```

A successful build means Lean has checked the proofs in the imported modules.

The project has two libraries:

- `SunTzu` is dependency-free (core Lean only). `lake build SunTzu` does not need Mathlib.
- **Rule:** a chapter lives wholly in one library, whichever it needs. Chapters needing only integer arithmetic stay in `SunTzu`; a chapter that needs rational probabilities or Mathlib tactics goes entirely into `SunTzuProb` (currently Chapter 8).
- `SunTzuProb` imports Mathlib (v4.19.0, matching the pinned toolchain) for probability, beliefs and dynamic programming. Run `lake exe cache get` first, otherwise Lake builds Mathlib from source.

### 4. Explore individual files

Open a module in VS Code with the Lean 4 extension, for example:

```bash
code SunTzu/Chapters/Chapter06_Knowledge.lean
```

You can also run the Lean language server through your editor and inspect each
theorem interactively.

## How to read the proofs

Each file should be read in this order:

1. **Model** — What has been simplified into types, functions, or predicates?
2. **Assumptions** — What has been assumed about the world?
3. **Theorem** — What follows logically from those assumptions?
4. **Counterexample** — What plausible stronger claim fails?

For example, `informed_does_not_always_win` does not show that knowledge is
useless. In a model where knowledge matters (`knowledge_ladder`), it shows that
the fully informed agent is never in peril (`informed_never_in_peril`) but
still does not always win, because 百戰不殆 means "never in peril", not
"always victorious".

Similarly, the adaptation example is a two-state toy model, not a proof that
adaptive strategies always win in real conflicts.

## Research protocol for each chapter

For every passage, record:

- Original Chinese text
- Translation and interpretive notes
- Formalized claim (avoid silently strengthening the original)
- Model and assumptions
- Lean theorem(s)
- Countermodel or boundary condition
- What the formal result does **not** establish

A good result may be a proof, a counterexample, or a demonstration that the
claim needs better definitions.

## Suggested next steps

1. Add a `Passages/` directory with source text and translation variants.
2. Build a shared finite strategic-game model (players, actions, states,

   payoffs, information).
3. Extend Chapter 3 (normal-form and sequential games are done) with repeated
   games and reputation.
4. Formalize Chapter 13 on top of `Foundations/Decision` (value of information, signal reliability).
5. Add probability and expected utility, then investigate uncertainty and

   robust decision-making.
6. Expand chapter by chapter only when a passage has a defensible formal

   interpretation.

## Important caveat

Lean verifies the mathematics encoded in the model. It does not verify that
the model faithfully captures the full meaning of a classical Chinese text,
nor does it establish empirical truth about strategy. Interpretation and
model validation remain human research tasks.

## License

The Lean code and project documentation are provided as an educational
starter. The underlying classical text is public domain; translations may
have separate copyright.
