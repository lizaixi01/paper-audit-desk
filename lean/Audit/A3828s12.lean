import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s12

noncomputable def achievableRate (Good : ℕ → ℕ → ℝ → Prop) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop, ∃ m : ℕ, Good m n ε ∧ r ≤ (m : ℝ) / (n : ℝ)

noncomputable def capacityOf (Good : ℕ → ℕ → ℝ → Prop) : ℝ :=
  sSup {r : ℝ | achievableRate Good r}

noncomputable def claim_1 : Prop :=
  ∀ (Chan State Protocol : Type) (IsQuantumChannel : Chan → Prop)
    (IsBoolean : Chan → ℕ → State → Prop)
    (IsSimInput : Chan → Chan → ℕ → State → Prop)
    (unlimitedEntanglement : Protocol → Prop)
    (noOtherCommunication : Protocol → Prop)
    (fidCE : Chan → Protocol → Protocol → State → ℝ)
    (fidSim : Chan → Chan → Protocol → Protocol → State → ℝ),
    ∀ M N : Chan, IsQuantumChannel M → IsQuantumChannel N →
      (let GoodCE : Chan → ℕ → ℕ → ℝ → Prop := fun X m n ε =>
        ∃ A B : Protocol, unlimitedEntanglement A ∧ unlimitedEntanglement B ∧
          noOtherCommunication A ∧ noOtherCommunication B ∧
          ∀ ψ : State, IsBoolean X m ψ → 1 - ε < fidCE X A B ψ
       let GoodSim : Chan → Chan → ℕ → ℕ → ℝ → Prop := fun Sim Targ m n ε =>
        ∃ A B : Protocol, unlimitedEntanglement A ∧ unlimitedEntanglement B ∧
          ∀ ψ : State, IsSimInput Targ Sim m ψ → 1 - ε < fidSim Sim Targ A B ψ
       capacityOf (GoodCE M) = capacityOf (GoodCE N) →
        achievableRate (GoodSim N M) 1 ∧ achievableRate (GoodSim M N) 1)

end Audit.A3828s12
