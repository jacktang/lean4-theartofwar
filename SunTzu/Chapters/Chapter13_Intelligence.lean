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

end SunTzu.Chapter13
