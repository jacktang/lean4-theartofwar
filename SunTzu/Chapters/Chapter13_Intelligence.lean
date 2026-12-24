/-!
# Chapter 13 — 用間 (The Use of Spies)

Part 1 is the original starter (a perfect signal is correct, a false one can
mislead).  Part 2 is a Bayesian model of a spy with unnormalised integer
weights: prior `a : n` for attack / no attack, a spy who reports the truth with
weight `h` and errs with weight `f`.  Actions: defend or relax.

Results: an informed commander never does worse than ignoring the spy
(先知); a spy known to be a double agent (反間) is exactly as valuable as a
truthful one (`value_symm`); a commander who does not know follows the lie and
does worse than having no spy at all (`naive_follows_double_agent_loses`).
-/
namespace SunTzu.Chapter13

/-- A decision is correct when it matches the actual state of the world. -/
def Correct (world decision : Bool) : Prop :=
  world = decision

/-- A decision-maker acts on the signal received. -/
def SignalBasedDecision (signal : Bool) : Bool :=
  signal

/-- If a signal accurately reports the world, acting on it is correct. -/
theorem perfect_signal_yields_correct_decision
    (world signal : Bool)
    (signalReliable : signal = world) :
    Correct world (SignalBasedDecision signal) := by
  simp [Correct, SignalBasedDecision, signalReliable]

/-- A false signal can lead to a wrong decision. -/
theorem unreliable_signal_can_mislead :
    ¬ Correct true (SignalBasedDecision false) := by
  unfold Correct SignalBasedDecision
  decide


/-! ## Part 2: the value of a spy -/

/-- Payoff table: `dA`/`dN` when defending, `rA`/`rN` when relaxing, in the
worlds "attack" and "no attack". -/
structure Payoffs where
  dA : Int
  dN : Int
  rA : Int
  rN : Int

/-- Value, scaled by the weights, of the best action after a spy report.
After report "attack" the likelihoods are `h` (attack) and `f` (no attack);
after report "calm" they are `f` and `h`. -/
def bayesValue (u : Payoffs) (a n h f : Int) : Int :=
  max (a * h * u.dA + n * f * u.dN) (a * h * u.rA + n * f * u.rN) +
  max (a * f * u.dA + n * h * u.dN) (a * f * u.rA + n * h * u.rN)

/-- A commander who simply believes the report: defend iff told "attack". -/
def naiveValue (u : Payoffs) (a n h f : Int) : Int :=
  (a * h * u.dA + n * f * u.dN) + (a * f * u.rA + n * h * u.rN)

/-- No spy, scaled to the same total weight `h + f` as a spy's reports. -/
def noSpyValue (u : Payoffs) (a n h f : Int) : Int :=
  max (a * (h + f) * u.dA + n * (h + f) * u.dN)
      (a * (h + f) * u.rA + n * (h + f) * u.rN)

/-- 先知: the informed commander is never worse off than with no spy. -/
theorem bayes_ge_no_spy (u : Payoffs) (a n h f : Int) :
    noSpyValue u a n h f ≤ bayesValue u a n h f := by
  unfold noSpyValue bayesValue
  simp only [Int.mul_add, Int.add_mul]
  have h1 := Int.le_max_left (a * h * u.dA + n * f * u.dN) (a * h * u.rA + n * f * u.rN)
  have h2 := Int.le_max_left (a * f * u.dA + n * h * u.dN) (a * f * u.rA + n * h * u.rN)
  have h3 := Int.le_max_right (a * h * u.dA + n * f * u.dN) (a * h * u.rA + n * f * u.rN)
  have h4 := Int.le_max_right (a * f * u.dA + n * h * u.dN) (a * f * u.rA + n * h * u.rN)
  omega

/-- Using the report optimally is at least as good as believing it blindly. -/
theorem bayes_ge_naive (u : Payoffs) (a n h f : Int) :
    naiveValue u a n h f ≤ bayesValue u a n h f := by
  unfold naiveValue bayesValue
  have h1 := Int.le_max_left (a * h * u.dA + n * f * u.dN) (a * h * u.rA + n * f * u.rN)
  have h4 := Int.le_max_right (a * f * u.dA + n * h * u.dN) (a * f * u.rA + n * h * u.rN)
  omega

/-- 反間 known: a spy who lies with weight `h` and tells the truth with weight
`f` is worth exactly as much as one with the roles swapped. -/
theorem value_symm (u : Payoffs) (a n h f : Int) :
    bayesValue u a n h f = bayesValue u a n f h := by
  unfold bayesValue
  exact Int.add_comm _ _

/-! ### A worked example

Prior 1 : 3 against an attack; defending costs 2 either way; relaxing costs
10 if attacked and nothing otherwise. -/

def ex : Payoffs := ⟨-2, -2, -10, 0⟩

/-- Without a spy the commander defends (value −80 at weight 10). -/
theorem ex_no_spy : noSpyValue ex 1 3 9 1 = -80 := by decide

/-- A reliable spy (9 : 1) lifts the value to −34. -/
theorem ex_reliable_spy : bayesValue ex 1 3 9 1 = -34 := by decide

/-- A known double agent (1 : 9) is worth exactly the same. -/
theorem ex_known_double_agent : bayesValue ex 1 3 1 9 = -34 := by decide

/-- 反間 unrecognised: believing the double agent is worse than no spy at all. -/
theorem naive_follows_double_agent_loses :
    naiveValue ex 1 3 1 9 < noSpyValue ex 1 3 1 9 := by decide

/-- Believing a reliable spy is fine here, which is why the danger of 反間
lies in not knowing the spy's type. -/
theorem naive_follows_reliable_spy : naiveValue ex 1 3 9 1 = -34 := by decide

/-- Gain from a reliable spy: 46 weight-units, i.e. 4.6 per unit weight. Paying
more than that per unit of total weight is not worth it. -/
theorem ex_spy_gain : bayesValue ex 1 3 9 1 - noSpyValue ex 1 3 9 1 = 46 := by decide

end SunTzu.Chapter13
