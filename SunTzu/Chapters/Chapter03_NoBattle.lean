import SunTzu.GameTheory.Basic
import SunTzu.GameTheory.Chapter03Games

namespace SunTzu.Chapters.Chapter03

open SunTzu.GameTheory

/--
Universal claim:
Mutual peace is a Nash equilibrium in every two-player
game with Boolean actions.
-/
def UniversalPeaceStability : Prop :=
  ∀ G : NormalFormGame Bool Bool,
    Nash G false false

/-- Game A is a counterexample to universal peace stability. -/
theorem peace_is_not_universally_nash :
    ¬ UniversalPeaceStability := by
  intro hUniversal
  exact mutual_peace_not_nash_in_A (hUniversal GameA)

/-- There exists a game in which mutual peace is Nash. -/
theorem peace_can_be_nash :
    ∃ G : NormalFormGame Bool Bool,
      Nash G false false := by
  exact ⟨GameB, mutual_peace_is_nash_in_B⟩

/--
Main Chapter 3 result:

Peace is unstable under Game A's incentives,
but stable under Game B's incentives.
-/
theorem payoff_structure_decides_peace_stability :
    (¬ Nash GameA false false) ∧
    Nash GameB false false := by
  exact ⟨
    mutual_peace_not_nash_in_A,
    mutual_peace_is_nash_in_B
  ⟩

end SunTzu.Chapters.Chapter03
