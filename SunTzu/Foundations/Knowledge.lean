namespace SunTzu

/-- A deliberately small model of the two kinds of knowledge in
    "知彼知己": knowledge of oneself and of the opponent. -/
structure StrategicKnowledge where
  knowSelf : Bool
  knowOpponent : Bool
deriving Repr, DecidableEq

/-- The model's operational definition of being informed. -/
def Ready (k : StrategicKnowledge) : Prop :=
  k.knowSelf = true ∧ k.knowOpponent = true

/-- A victory outcome is represented as a Boolean proposition. -/
def Victory (outcome : Bool) : Prop :=
  outcome = true

end SunTzu
