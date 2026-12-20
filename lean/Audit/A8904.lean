import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8904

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
    1 ≤ k →
    (∀ n, IsPolicyFamily (π n)) → IsPolicyFamily β →
    (∀ s a, 0 < β s a) → (∀ n, IsPolicyFamily (μ n)) →
    (∀ s, μ k s ≠ β s) →
    0 < γ → γ < 1 →
    ∀ past : ℕ → ℝ, ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      let αseq := Function.update past k α
      ∀ s,
      PolicyExp (β s) (CQLIter M π β μ γ αseq q0 k s) -
          PolicyExp (μ k s) (CQLIter M π β μ γ αseq q0 k s) >
        PolicyExp (β s) (TrueIterSeq M π γ q0 k s) -
          PolicyExp (μ k s) (TrueIterSeq M π γ q0 k s)

private theorem cqlIter_eq_of_eq_lt {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (β : S → A → ℝ)
    (μ : ℕ → S → A → ℝ) (γ : ℝ) (α₁ α₂ : ℕ → ℝ) (q0 : S → A → ℝ) :
    ∀ n, (∀ j, j ≤ n → α₁ j = α₂ j) →
      CQLIter M π β μ γ α₁ q0 n = CQLIter M π β μ γ α₂ q0 n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [CQLIter]
      have hprev := cqlIter_eq_of_eq_lt M π β μ γ α₁ α₂ q0 n (fun j hj => h j (Nat.le_succ_of_le hj))
      rw [hprev, h (n + 1) le_rfl]

theorem prove_claim_1 : claim_1 := by
  intro S A _ _ _ _ M π β μ q0 γ k hk _ _ hβpos _ hμne _ _ past
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let qprev := CQLIter M π β μ γ past q0 m
  let bhat := Bellman M (π m) γ qprev
  let qtrue := TrueIterSeq M π γ q0 (m + 1)
  let coef : S → ℝ := fun s => ∑ a : A, (μ (m + 1) s a - β s a) ^ 2 / β s a
  let diff : S → ℝ := fun s =>
    (PolicyExp (β s) (qtrue s) - PolicyExp (μ (m + 1) s) (qtrue s)) -
    (PolicyExp (β s) (bhat s) - PolicyExp (μ (m + 1) s) (bhat s))
  have hcoef_pos : ∀ s : S, 0 < coef s := by
    intro s
    have hne : ∃ a : A, μ (m + 1) s a ≠ β s a := by
      by_contra h
      push Not at h
      exact hμne s (funext h)
    obtain ⟨a₀, ha₀⟩ := hne
    have hterm_pos : 0 < (μ (m + 1) s a₀ - β s a₀) ^ 2 / β s a₀ :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha₀)) (hβpos s a₀)
    have hterm_nonneg : ∀ a ∈ Finset.univ, 0 ≤ (μ (m + 1) s a - β s a) ^ 2 / β s a :=
      fun a _ => div_nonneg (sq_nonneg _) (hβpos s a).le
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nonneg (Finset.mem_univ a₀))
  let bound : S → ℝ := fun s => diff s / coef s + 1
  refine ⟨Finset.univ.sup' Finset.univ_nonempty bound, ?_⟩
  intro α hα _ s
  have hprev_eq : CQLIter M π β μ γ (Function.update past (m + 1) α) q0 m = qprev :=
    cqlIter_eq_of_eq_lt M π β μ γ _ past q0 m (fun j hj => by
      have hne : j ≠ m + 1 := by omega
      exact Function.update_of_ne hne α past)
  have hstep : CQLIter M π β μ γ (Function.update past (m + 1) α) q0 (m + 1) s =
      fun a => bhat s a - α * ((μ (m + 1) s a - β s a) / β s a) := by
    funext a
    simp only [CQLIter, hprev_eq, Function.update_self, bhat]
  have hexp :
      PolicyExp (β s) (CQLIter M π β μ γ (Function.update past (m + 1) α) q0 (m + 1) s) -
      PolicyExp (μ (m + 1) s) (CQLIter M π β μ γ (Function.update past (m + 1) α) q0 (m + 1) s) =
      (PolicyExp (β s) (bhat s) - PolicyExp (μ (m + 1) s) (bhat s)) + α * coef s := by
    rw [hstep]
    unfold PolicyExp
    simp only [coef, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hpos : β s a ≠ 0 := (hβpos s a).ne'
    field_simp [hpos]
    ring
  have hα_s : diff s / coef s + 1 ≤ α :=
    le_trans (Finset.le_sup' bound (Finset.mem_univ s)) hα
  have hmul : diff s + coef s ≤ α * coef s := by
    have h1 := mul_le_mul_of_nonneg_right hα_s (hcoef_pos s).le
    have hne : coef s ≠ 0 := (hcoef_pos s).ne'
    calc diff s + coef s
        = (diff s / coef s + 1) * coef s := by field_simp [hne]
      _ ≤ α * coef s := h1
  rw [hexp]
  dsimp only [diff, qtrue] at hmul ⊢
  linarith [hcoef_pos s]

end Audit.A8904
