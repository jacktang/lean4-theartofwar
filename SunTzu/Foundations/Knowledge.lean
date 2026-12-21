import SunTzu.Foundations.Decision

namespace SunTzu.Knowledge

open SunTzu.Decision

/-!
# 知彼知己，百戰不殆 — the knowledge ladder

Source passages (the claim is graded, not a guarantee of victory):

* 知彼知己者，百戰不殆；不知彼而知己，一勝一負；不知彼，不知己，每戰必殆。
* 知吾卒之可以擊，而不知敵之不可擊，勝之半也；知敵之可擊，而不知吾卒之不可以擊，
  勝之半也。

Model. A *world* has two independent facts: whether our army is capable of
striking, and whether the enemy is vulnerable. Engaging wins only if both hold;
otherwise it loses. Declining keeps the status quo (payoff 0). Knowledge is a
signal about the world, so Part 0 (`SunTzu.Decision`) applies.

Interpretation of 不殆 ("not in peril"): the agent never takes a losing
engagement, i.e. its payoff is never below the status quo. This is *not*
"always wins".
-/

/-- The two facts relevant to an engagement. -/
structure World where
  selfCapable : Bool
  enemyVulnerable : Bool
deriving DecidableEq, Repr

inductive Move where
  | engage
  | decline
deriving DecidableEq, Repr

/-- The engagement is winnable only if we can strike *and* the enemy can be
struck. -/
def Winnable (w : World) : Prop :=
  w.selfCapable = true ∧ w.enemyVulnerable = true

/-- Winning pays 2, a lost engagement costs 1, declining keeps the status quo
(0). -/
def campaign : Problem World Move where
  payoff := fun w m =>
    match m with
    | .decline => 0
    | .engage => if w.selfCapable && w.enemyVulnerable then 2 else -1

/-- All four worlds. -/
def worlds : List World :=
  [⟨true, true⟩, ⟨true, false⟩, ⟨false, true⟩, ⟨false, false⟩]

/-- Uniform prior. -/
def uniform : World → Nat := fun _ => 1

/-! ### The four levels of knowledge, as signals -/

/-- 知彼知己: both facts are known. -/
def bothSignal : World → World := fun w => w
/-- 知己 only. -/
def selfSignal : World → Bool := fun w => w.selfCapable
/-- 知彼 only. -/
def enemySignal : World → Bool := fun w => w.enemyVulnerable
/-- 不知彼，不知己. -/
def blindSignal : World → Unit := fun _ => ()

/-- Value of a policy on a signal under the uniform prior. -/
def val {Signal : Type} (signal : World → Signal)
    (policy : Signal → Move) : Int :=
  value campaign worlds uniform signal policy

/-! ### 不殆: the fully informed agent is never in peril -/

/-- Engage exactly when the engagement is winnable. -/
def informedPolicy : World → Move :=
  fun w => if w.selfCapable && w.enemyVulnerable then .engage else .decline

/-- 不殆: the informed agent's payoff is never below the status quo. -/
theorem informed_never_in_peril :
    ∀ w, 0 ≤ campaign.payoff w (informedPolicy w) := by
  intro ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- The informed agent has no regret: no action does better in any world. -/
theorem informed_never_regrets :
    ∀ w m, campaign.payoff w m ≤ campaign.payoff w (informedPolicy w) := by
  intro ⟨a, b⟩ m
  cases a <;> cases b <;> cases m <;> decide

/-- ...but 不殆 is not victory: in some worlds even the fully informed agent
does not win (it declines and keeps the status quo). The over-strong reading
"knowledge ⇒ victory" is refuted, and it is refuted *in a model where
knowledge matters*. -/
theorem informed_does_not_always_win :
    ∃ w, campaign.payoff w (informedPolicy w) = 0 ∧ ¬ Winnable w := by
  refine ⟨⟨false, false⟩, by decide, ?_⟩
  intro ⟨h, _⟩
  exact absurd h (by decide)

/-! ### 一勝一負: peril comes from not telling worlds apart -/

/--
If a signal cannot tell a winnable world from an unwinnable one, then every
policy on it either takes a losing engagement somewhere (peril) or forgoes a
win somewhere (lost opportunity).
-/
theorem indistinguishable_dilemma
    {Signal : Type} (signal : World → Signal) (policy : Signal → Move)
    (w' : World) (hw' : ¬ Winnable w')
    (hsig : signal ⟨true, true⟩ = signal w') :
    (∃ w, campaign.payoff w (policy (signal w)) < 0) ∨
    (∃ w, campaign.payoff w (policy (signal w)) <
          campaign.payoff w (informedPolicy w)) := by
  cases hm : policy (signal ⟨true, true⟩)
  · -- engages in the winnable world, hence also in `w'`, which it loses
    left
    refine ⟨w', ?_⟩
    rw [← hsig, hm]
    obtain ⟨a, b⟩ := w'
    cases a <;> cases b
    · decide
    · decide
    · decide
    · exact absurd ⟨rfl, rfl⟩ hw'
  · -- declines in the winnable world: forgoes the win
    right
    refine ⟨⟨true, true⟩, ?_⟩
    rw [hm]
    decide

theorem self_only_dilemma (policy : Bool → Move) :
    (∃ w, campaign.payoff w (policy (selfSignal w)) < 0) ∨
    (∃ w, campaign.payoff w (policy (selfSignal w)) <
          campaign.payoff w (informedPolicy w)) :=
  indistinguishable_dilemma selfSignal policy ⟨true, false⟩
    (by intro ⟨_, h⟩; exact absurd h (by decide)) rfl

theorem enemy_only_dilemma (policy : Bool → Move) :
    (∃ w, campaign.payoff w (policy (enemySignal w)) < 0) ∨
    (∃ w, campaign.payoff w (policy (enemySignal w)) <
          campaign.payoff w (informedPolicy w)) :=
  indistinguishable_dilemma enemySignal policy ⟨false, true⟩
    (by intro ⟨h, _⟩; exact absurd h (by decide)) rfl

theorem blind_dilemma (policy : Unit → Move) :
    (∃ w, campaign.payoff w (policy (blindSignal w)) < 0) ∨
    (∃ w, campaign.payoff w (policy (blindSignal w)) <
          campaign.payoff w (informedPolicy w)) :=
  indistinguishable_dilemma blindSignal policy ⟨false, false⟩
    (by intro ⟨h, _⟩; exact absurd h (by decide)) rfl

/-! ### The ladder of optimal values (uniform prior) -/

theorem both_value :
    (∃ π, val bothSignal π = 2) ∧ ∀ π, val bothSignal π ≤ 2 := by
  refine ⟨⟨informedPolicy, by decide⟩, ?_⟩
  intro π
  have h1 := informed_never_regrets ⟨true, true⟩ (π ⟨true, true⟩)
  have h2 := informed_never_regrets ⟨true, false⟩ (π ⟨true, false⟩)
  have h3 := informed_never_regrets ⟨false, true⟩ (π ⟨false, true⟩)
  have h4 := informed_never_regrets ⟨false, false⟩ (π ⟨false, false⟩)
  simp only [informedPolicy, campaign] at h1 h2 h3 h4
  simp only [val, value, worlds, uniform, bothSignal, campaign]
  simp at h1 h2 h3 h4 ⊢
  omega

theorem self_only_value :
    (∃ π, val selfSignal π = 1) ∧ ∀ π, val selfSignal π ≤ 1 := by
  refine ⟨⟨fun b => if b then .engage else .decline, by decide⟩, ?_⟩
  intro π
  cases h1 : π true <;> cases h2 : π false <;>
    simp [val, value, worlds, uniform, selfSignal, campaign, h1, h2]

theorem enemy_only_value :
    (∃ π, val enemySignal π = 1) ∧ ∀ π, val enemySignal π ≤ 1 := by
  refine ⟨⟨fun b => if b then .engage else .decline, by decide⟩, ?_⟩
  intro π
  cases h1 : π true <;> cases h2 : π false <;>
    simp [val, value, worlds, uniform, enemySignal, campaign, h1, h2]

theorem blind_value :
    (∃ π, val blindSignal π = 0) ∧ ∀ π, val blindSignal π ≤ 0 := by
  refine ⟨⟨fun _ => .decline, by decide⟩, ?_⟩
  intro π
  cases h : π () <;>
    simp [val, value, worlds, uniform, blindSignal, campaign, h]

/-- 知彼知己 > 知己 or 知彼 alone > neither: the value of knowledge is graded,
not all-or-nothing. -/
theorem knowledge_ladder :
    (∀ π, val blindSignal π ≤ 0) ∧
    (∀ π, val selfSignal π ≤ 1) ∧ (∃ π, val selfSignal π = 1) ∧
    (∀ π, val enemySignal π ≤ 1) ∧ (∃ π, val enemySignal π = 1) ∧
    (∃ π, val bothSignal π = 2) :=
  ⟨blind_value.2, self_only_value.2, self_only_value.1,
   enemy_only_value.2, enemy_only_value.1, both_value.1⟩

/-! ### Boundaries of the ladder -/

/-- 每戰必殆, read literally, fails in this model: a blind agent forced to
engage loses in 3 of the 4 worlds, not all of them. -/
theorem forced_blind_engagement_loses_in_three_of_four :
    (worlds.filter fun w => decide (campaign.payoff w .engage < 0)).length = 3 := by
  decide

/-- The ladder depends on the prior. If the world is believed to be winnable
with weight 10 (versus 1 for each other world), a blind agent that always
engages has *positive* value (17): ignorance can pay if the gamble is
favourable. It is still in peril in three worlds, so 不殆 fails, but 必殆 as
an expected-value claim does not follow. -/
theorem blind_gamble_can_pay_under_optimistic_prior :
    value campaign worlds
        (fun w => if w.selfCapable && w.enemyVulnerable then 10 else 1)
        blindSignal (fun _ => Move.engage) = 17 := by
  decide

end SunTzu.Knowledge
