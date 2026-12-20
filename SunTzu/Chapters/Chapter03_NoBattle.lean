import SunTzu.GameTheory.Basic
import SunTzu.GameTheory.Sequential
import SunTzu.GameTheory.Chapter03Games

namespace SunTzu.Chapters.Chapter03

open SunTzu.GameTheory

/--
Universal claim:
Mutual peace is a Nash equilibrium in every two-player
game with peace/fight actions.
-/
def UniversalPeaceStability : Prop :=
  ∀ G : NormalFormGame Action Action,
    Nash G .peace .peace

/-- Game A is a counterexample to universal peace stability. -/
theorem peace_is_not_universally_nash :
    ¬ UniversalPeaceStability := by
  intro hUniversal
  exact mutual_peace_not_nash_in_A (hUniversal GameA)

/-- There exists a game in which mutual peace is Nash. -/
theorem peace_can_be_nash :
    ∃ G : NormalFormGame Action Action,
      Nash G .peace .peace := by
  exact ⟨GameB, mutual_peace_is_nash_in_B⟩

/-- Game A: some player has a profitable unilateral deviation from mutual peace. -/
theorem mutual_peace_is_not_nash :
    ¬ Nash GameA .peace .peace :=
  mutual_peace_not_nash_in_A

/-- Game A: mutual fighting is a Nash equilibrium. -/
theorem mutual_fighting_is_nash :
    Nash GameA .fight .fight :=
  mutual_fighting_is_nash_in_A

/-- Game B: mutual peace is a Nash equilibrium when unilateral escalation is costly. -/
theorem mutual_peace_is_nash_when_deviation_is_costly :
    Nash GameB .peace .peace :=
  mutual_peace_is_nash_in_B

/--
Refined claim: mutual peace is stable exactly when neither side gains by
escalating unilaterally.
-/
theorem peace_stable_iff_escalation_unprofitable
    (G : NormalFormGame Action Action) :
    Nash G .peace .peace ↔
      G.payoff1 .fight .peace ≤ G.payoff1 .peace .peace ∧
      G.payoff2 .peace .fight ≤ G.payoff2 .peace .peace :=
  mutual_peace_nash_iff G

/--
Main Chapter 3 result:

Peace is unstable under Game A's incentives,
but stable under Game B's incentives.
-/
theorem payoff_structure_decides_peace_stability :
    (¬ Nash GameA .peace .peace) ∧
    Nash GameB .peace .peace := by
  exact ⟨
    mutual_peace_not_nash_in_A,
    mutual_peace_is_nash_in_B
  ⟩

/--
Stability is not welfare: in Game A the only equilibrium (mutual fighting) is
Pareto-dominated by mutual peace.
-/
theorem stable_is_not_best_in_A :
    Nash GameA .fight .fight ∧
    ParetoDominates GameA .peace .peace .fight .fight :=
  ⟨mutual_fighting_is_nash_in_A, peace_pareto_dominates_nash_in_A⟩

/--
Sequential reading of 不戰而屈人之兵: when the defender's threat is credible,
every subgame-perfect outcome has no attack. When it is not credible, the
aggressor attacks and the defender yields.
-/
theorem threat_credibility_decides_deterrence (r : Int) :
    (0 < r → ∀ a1 s2, SubgamePerfect (deterrence r) a1 s2 → a1 = .peace) ∧
    (r < 0 → ∀ a1 s2, SubgamePerfect (deterrence r) a1 s2 → a1 = .fight) :=
  ⟨fun hr a1 s2 h => (credible_threat_deters r hr a1 s2 h).1,
   fun hr a1 s2 h => (empty_threat_fails r hr a1 s2 h).1⟩

end SunTzu.Chapters.Chapter03
