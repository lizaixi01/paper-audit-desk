import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3460s3

def AuxIsProb {α : Type*} (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ tsum (fun x => p x) = 1

def AuxIsPolicy {S A : Type*} (π : S → A → ℝ) : Prop :=
  ∀ s, AuxIsProb (fun a => π s a)

def AuxIsTransition {S A : Type*} (P : ℕ → S → A → S → ℝ) : Prop :=
  ∀ n s a, AuxIsProb (fun s' => P n s a s')

noncomputable def AuxNextDist {S A : Type*}
    (P : ℕ → S → A → S → ℝ) (n : ℕ) (π : S → A → ℝ) (d : S → ℝ) : S → ℝ :=
  fun s' => tsum (fun s => tsum (fun a => d s * π s a * P n s a s'))

noncomputable def AuxDistAt {S A : Type*}
    (μ : S → ℝ) (P : ℕ → S → A → S → ℝ) (π : S → A → ℝ) (n : ℕ) : S → ℝ :=
  Nat.rec (motive := fun _ => S → ℝ) μ (fun k d => AuxNextDist P k π d) n

noncomputable def AuxAvgDist {S A : Type*}
    (μ : S → ℝ) (P : ℕ → S → A → S → ℝ) (π : S → A → ℝ) (T : ℕ) : S → ℝ :=
  fun s => Finset.sum (Finset.range T) (fun n => AuxDistAt μ P π n s) / (T : ℝ)

noncomputable def AuxMixPolicy {S A : Type*}
    (β : ℝ) (πstar πhat : S → A → ℝ) : S → A → ℝ :=
  fun s a => β * πstar s a + (1 - β) * πhat s a

noncomputable def AuxL1Norm {S : Type*} (v : S → ℝ) : ℝ :=
  tsum (fun s => |v s|)

def claim_1 : Prop :=
  ∀ {S A : Type*} (N T i : ℕ) (μ : S → ℝ) (P : ℕ → S → A → S → ℝ)
    (πstar : S → A → ℝ) (πhat : ℕ → S → A → ℝ) (β : ℕ → ℝ),
      1 ≤ i → i ≤ N → 0 < T →
      AuxIsProb μ →
      AuxIsTransition P →
      AuxIsPolicy πstar →
      (∀ n, 1 ≤ n → AuxIsPolicy (πhat n)) →
      (∀ n, 1 ≤ n → 0 ≤ β n ∧ β n ≤ 1) →
      AuxL1Norm (fun s => AuxAvgDist μ P (AuxMixPolicy (β i) πstar (πhat i)) T s -
        AuxAvgDist μ P (πhat i) T s) ≤ (2 : ℝ) * (T : ℝ) * β i

end Audit.A3460s3
