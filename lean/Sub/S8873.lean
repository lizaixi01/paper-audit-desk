import Audit.A4065
import Audit.A4065s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8873

open Audit.A4065

def polynomialWord26 {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : Prop :=
  ∃ a : Fin k → F, ∀ i, x i = v i *
    ((∑ j : Fin k, a j * α i ^ j.val) + η * a ⟨h, hh⟩ * α i ^ (k - 1 + t))

lemma codeBridge26 {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : x ∈ tgrsCode k α v t h η ↔ polynomialWord26 (t := t) hh α v η x := by
  change (∃ a : Fin k → F, (tgrsGen k α v t h η).mulVec a = x) ↔ _
  unfold polynomialWord26
  apply exists_congr
  intro a
  rw [eq_comm, funext_iff]
  apply forall_congr'
  intro i
  have he : (tgrsGen k α v t h η).mulVec a i =
      v i * ((∑ j : Fin k, a j * α i ^ j.val) + η * a ⟨h, hh⟩ * α i ^ (k - 1 + t)) := by
    simp only [Matrix.mulVec, dotProduct, tgrsGen, mul_assoc, ← Finset.mul_sum,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    have test (j : Fin k) : j.val = h ↔ j = ⟨h, hh⟩ := ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    simp [test, mul_comm]
  rw [he]

lemma sdBridge26 {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F) :
    tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η) ↔
    (∀ x : Fin n → F, polynomialWord26 (t := t) hh α v η x ↔
      ∀ c : Fin n → F, polynomialWord26 (t := t) hh α v η c → (∑ i, x i * c i) = 0) := by
  let C := tgrsCode k α v t h η
  have he : C = dualCode C ↔ ∀ x, x ∈ C ↔ ∀ c ∈ C, (∑ i, x i * c i) = 0 :=
    ⟨fun h x => show x ∈ C ↔ x ∈ dualCode C from SetLike.ext_iff.mp h x,
      fun h => SetLike.ext h⟩
  simpa only [C, codeBridge26 (t := t) hh] using he

private def topCoeff26 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (m : ℕ) : F :=
  (-1 : F) ^ m *
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ s, α i

private lemma coeffBridge26 {F : Type} [Field F] {n : ℕ} (α : Fin n → F)
    (m : ℕ) (hm : m ≤ n) : sigmaC α (n - m) = topCoeff26 α m := by
  unfold sigmaC topCoeff26
  rw [Nat.sub_sub_self hm]

private lemma condBridge26 {F : Type} [Field F] {n k t h : ℕ} (hn : n = 2 * k)
    (α v : Fin n → F) (η : F) :
    (h + t = k ∧
      (∃ r : F, r ≠ 0 ∧ ∀ i, v i ^ 2 / uW α i = r) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaC α (n - m) = 0) ∧
      2 - η * sigmaC α (n - (2 * t - 1)) = 0) ↔
    (h + t = k ∧
      (∃ r : F, r ≠ 0 ∧ ∀ i, v i ^ 2 / uW α i = r) ∧
      (∀ m : ℕ, 1 ≤ m → m < t → topCoeff26 α m = 0) ∧
      2 - η * topCoeff26 α (2 * t - 1) = 0) := by
  apply and_congr_right
  intro hsum
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro m
    by_cases hg : 1 ≤ m ∧ m < t
    · rw [coeffBridge26 α m (by omega), show m ≤ t - 1 ↔ m < t by omega]
    · constructor <;> intro _ _ _ <;> exfalso <;> omega
  · rw [coeffBridge26 α (2 * t - 1) (by omega)]

private theorem card26 {F : Type} [Fintype F] {n k : ℕ} (hn : n = 2 * k)
    {α : Fin n → F} (ha : Function.Injective α) : k ≤ Fintype.card F := by
  have hcard : n ≤ Fintype.card F := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective α ha
  exact le_trans (by omega : k ≤ n) hcard

theorem solution : Audit.A4065.claim_2 ↔ Audit.A4065s2.claim_1 := by
  constructor
  · intro H F instF instFin n k t h hn hk ht hb hh α v η ha hv hη
    obtain ⟨forward, backward⟩ := H F n k t h hn hk ht hb hh (card26 hn ha) α v ha hv η hη
    have P := condBridge26 (t := t) (h := h) hn α v η
    have Q := sdBridge26 (t := t) hh α v η
    constructor
    · intro b
      exact Q.mp (forward (P.mpr b))
    · intro e d
      exact P.mp (backward e (Q.mpr d))
  · intro H F instF instFin n k t h hn hk ht hb hh _ α v ha hv η hη
    obtain ⟨forward, backward⟩ := H F n k t h hn hk ht hb hh α v η ha hv hη
    have P := condBridge26 (t := t) (h := h) hn α v η
    have Q := sdBridge26 (t := t) hh α v η
    exact ⟨fun a => Q.mpr (forward (P.mp a)), fun e c => P.mpr (backward e (Q.mp c))⟩

end Sub.S8873
