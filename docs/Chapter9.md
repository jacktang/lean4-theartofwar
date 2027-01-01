# Chapter 9 — 行軍 (The Army on the March)

Module: `SunTzu/Chapters/Chapter09_March.lean` (core Lean only, integer weights).

## Text and claims

The chapter lists signs: birds rising mean an ambush, startled beasts mean an attack, dust and quiet speech mean different things. The claims: signs let a commander infer a hidden state; a careful reading beats a careless one. The book also warns that an enemy who "talks humbly while preparing" or "asks for peace without a pact" is planning something, so signs can be faked.

## Model

Hidden state: hostile or calm, with prior weights `a : n`. A sign has weight `t` under hostile and `c` under calm out of a common total `D`. Reacting costs `w`; ignoring a real ambush costs `L`. Payoff numbers are illustrative.

## Results

| Statement | Result type | Lean |
|---|---|---|
| With `c < t`, k independent signs favour hostility more than the prior does | Proven (general) | `evidence_accumulates` |
| Each further independent sign strengthens that case | Proven (general) | `odds_grow` |
| A sign is worth following iff `n·c·w < a·t·(L−w)` | Proven (exact condition) | `follow_beats_ignore_iff` |
| Three correlated signs counted as independent flip the decision; the evidence is really one sign | Refuted claim ("more signs, more certainty"); example | `correlated_overcount` |
| A sign the enemy can show at will (`c = t`) carries no evidence; a decoy (`t < c`) lowers the belief in hostility | Proven (general) | `manipulated_sign_useless`, `reversed_sign_lowers_belief` |
| A noisy sign is worse than ignoring it | Example (loss 179 against 100) | `false_positives_hurt` |

## Reading

Observation supports inference only when signs are reliable, independent and not under the enemy's control; the exact threshold for "reliable enough" is the `follow_beats_ignore_iff` condition. The book already contains the manipulation case, so that challenge tests the text's own nuance, not a straw man.

## Limits

Correlation is modelled as perfect (one cause counted three times), not as a graded dependence. The manipulator is a fixed false-alarm weight, not a strategic player. Both fit the next step: a signalling game where the enemy chooses `c`.
