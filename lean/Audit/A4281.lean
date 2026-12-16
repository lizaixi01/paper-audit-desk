import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4281

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

noncomputable def Bellman {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

noncomputable def TrueIterSeq {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => Bellman M (π n) γ (TrueIterSeq M π γ q0 n)

noncomputable def CQLIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (β : S → A → ℝ)
    (μ : ℕ → S → A → ℝ)
    (γ : ℝ) (α : ℕ → ℝ) (q0 : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a => Bellman M (π n) γ (CQLIter M π β μ γ α q0 n) s a -
      α (n + 1) * ((μ (n + 1) s a - β s a) / β s a)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (β : S → A → ℝ)
    (μ : ℕ → S → A → ℝ) (q0 : S → A → ℝ)
    (γ : ℝ) (k : ℕ),
    (∀ n, IsPolicyFamily (π n)) → IsPolicyFamily β →
    (∀ s a, 0 < β s a) → (∀ n, IsPolicyFamily (μ n)) →
    0 < γ → γ < 1 →
    ∀ past : ℕ → ℝ, ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      let αseq := Function.update past k α
      ∀ s,
      PolicyExp (β s) (CQLIter M π β μ γ αseq q0 k s) -
          PolicyExp (μ k s) (CQLIter M π β μ γ αseq q0 k s) >
        PolicyExp (β s) (TrueIterSeq M π γ q0 k s) -
          PolicyExp (μ k s) (TrueIterSeq M π γ q0 k s)

def zeroMDP : MDPStruct Unit Bool where
  reward := fun _ _ => 0
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def boolBeta : Bool → ℝ := fun _ => 1 / 2

noncomputable def boolZero : Bool → ℝ := fun _ => 0

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let π : ℕ → Unit → Bool → ℝ := fun _ _ _ => 1 / 2
  let β : Unit → Bool → ℝ := fun _ a => boolBeta a
  let μ : ℕ → Unit → Bool → ℝ := fun _ _ _ => 1 / 2
  let q0 : Unit → Bool → ℝ := fun _ _ => 0
  have hπ : ∀ n, IsPolicyFamily (π n) := by
    intro n s
    constructor
    · norm_num [π]
    · simp [π, Fintype.sum_bool]
  have hβ : IsPolicyFamily β := by
    intro s
    constructor
    · intro a; norm_num [β, boolBeta]
    · simp [β, boolBeta, Fintype.sum_bool]
  have hμ : ∀ n, IsPolicyFamily (μ n) := by
    intro n s
    constructor
    · norm_num [μ]
    · simp [μ, Fintype.sum_bool]
  have hβpos : ∀ s a, 0 < β s a := by
    intro s a; norm_num [β, boolBeta]
  obtain ⟨α₀, hα₀⟩ := h Unit Bool zeroMDP π β μ q0 (1 / 2) 1
    hπ hβ hβpos hμ (by norm_num) (by norm_num) (fun _ => 0)
  have hgap := hα₀ α₀ le_rfl
  have hbell : Bellman zeroMDP (π 0) (1 / 2) q0 = q0 := by
    funext s a
    simp [Bellman, zeroMDP, q0, PolicyExp]
  have hzero : CQLIter zeroMDP π β μ (1 / 2)
      (Function.update (fun _ => 0) 1 α₀) q0 1 = q0 := by
    simp only [CQLIter]
    funext s a
    rw [hbell]
    simp [β, μ, boolBeta]
  have htrue : TrueIterSeq zeroMDP π (1 / 2) q0 1 = q0 := by
    simp only [TrueIterSeq]
    exact hbell
  have hg := hgap ()
  norm_num [hzero, htrue, q0, PolicyExp, β, boolBeta, μ, Fintype.sum_bool] at hg

end Audit.A4281
