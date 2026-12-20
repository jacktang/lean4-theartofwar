import SunTzu.Foundations.Knowledge

namespace SunTzu.Chapter06

open SunTzu

/-- A countermodel to the over-strong statement
    "knowing yourself and the opponent guarantees victory".

    The model permits full knowledge and a non-victory outcome at the same
    time. This does not refute Sun Tzu's nuanced original; it refutes only
    the simplistic guarantee interpretation. -/
theorem knowledge_alone_does_not_logically_guarantee_victory :
    ∃ k : StrategicKnowledge, Ready k ∧ ¬ Victory false := by
  refine ⟨⟨true, true⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · simp [Victory]

end SunTzu.Chapter06
