import Audit.A4065
import Audit.A4065s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8639

open Audit.A4065

def polynomialWord24 {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : Prop :=
  ∃ a : Fin k → F, ∀ i, x i = v i *
    ((∑ j : Fin k, a j * α i ^ j.val) + η * a ⟨h, hh⟩ * α i ^ (k - 1 + t))

lemma codeBridge24 {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : x ∈ tgrsCode k α v t h η ↔ polynomialWord24 (t := t) hh α v η x := by
  change (∃ a : Fin k → F, (tgrsGen k α v t h η).mulVec a = x) ↔ _
  unfold polynomialWord24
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

lemma sdBridge24 {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F) :
    tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η) ↔
    (∀ x : Fin n → F, polynomialWord24 (t := t) hh α v η x ↔
      ∀ c : Fin n → F, polynomialWord24 (t := t) hh α v η c → (∑ i, x i * c i) = 0) := by
  let C := tgrsCode k α v t h η
  have he : C = dualCode C ↔ ∀ x, x ∈ C ↔ ∀ c ∈ C, (∑ i, x i * c i) = 0 :=
    ⟨fun h x => show x ∈ C ↔ x ∈ dualCode C from SetLike.ext_iff.mp h x,
      fun h => SetLike.ext h⟩
  simpa only [C, codeBridge24 (t := t) hh] using he

open Audit.A4065

private def topCoeff41 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (m : ℕ) : F :=
  (-1 : F) ^ m *
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ s, α i

private lemma coeffBridge41 {F : Type} [Field F] {n : ℕ} (α : Fin n → F)
    (m : ℕ) (hm : m ≤ n) : sigmaC α (n - m) = topCoeff41 α m := by
  unfold sigmaC topCoeff41
  rw [Nat.sub_sub_self hm]

private lemma condBridge41 {F : Type} [Field F] {n k t h : ℕ} (hn : n = 2 * k)
    (α v : Fin n → F) (η : F) :
    (h + t = k ∧
      (∃ r : F, r ≠ 0 ∧ ∀ i, v i ^ 2 / uW α i = r) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaC α (n - m) = 0) ∧
      2 - η * sigmaC α (n - (2 * t - 1)) = 0) ↔
    (h + t = k ∧
      (∃ r : F, r ≠ 0 ∧ ∀ i, v i ^ 2 / uW α i = r) ∧
      (∀ m : ℕ, 1 ≤ m → m < t → topCoeff41 α m = 0) ∧
      2 - η * topCoeff41 α (2 * t - 1) = 0) := by
  constructor
  · rintro ⟨he, hr, hz, hf⟩
    refine ⟨he, hr, ?_, ?_⟩
    · intro m hm hmt
      rw [← coeffBridge41 α m (by omega)]
      exact hz m hm (by omega)
    · rw [← coeffBridge41 α (2 * t - 1) (by omega)]
      exact hf
  · rintro ⟨he, hr, hz, hf⟩
    refine ⟨he, hr, ?_, ?_⟩
    · intro m hm hmt
      rw [coeffBridge41 α m (by omega)]
      exact hz m hm (by omega)
    · rw [coeffBridge41 α (2 * t - 1) (by omega)]
      exact hf


-- Transport both conditional statements together before instantiating either claim.
private theorem criterion24 {A B C D E : Prop} (conditions : A ↔ B) (selfDual : C ↔ D) :
    ((A → C) ∧ (E → C → A)) ↔ ((B → D) ∧ (E → D → B)) :=
  and_congr (imp_congr conditions selfDual)
    (imp_congr Iff.rfl (imp_congr selfDual conditions))

private theorem card24 {F : Type} [Fintype F] {n k : ℕ} (hn : n = 2 * k)
    {α : Fin n → F} (ha : Function.Injective α) : k ≤ Fintype.card F := by
  have hcard : n ≤ Fintype.card F := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective α ha
  exact le_trans (by omega : k ≤ n) hcard

theorem solution : Audit.A4065.claim_2 ↔ Audit.A4065s2.claim_1 := by
  constructor
  · intro H F instF instFin n k t h hn hk ht hb hh α v η ha hv hη
    exact (criterion24 (E := t ≤ h)
      (condBridge41 (t := t) (h := h) hn α v η) (sdBridge24 (t := t) hh α v η)).mp
      (H F n k t h hn hk ht hb hh (card24 hn ha) α v ha hv η hη)
  · intro H F instF instFin n k t h hn hk ht hb hh _ α v ha hv η hη
    exact (criterion24 (E := t ≤ h)
      (condBridge41 (t := t) (h := h) hn α v η) (sdBridge24 (t := t) hh α v η)).mpr
      (H F n k t h hn hk ht hb hh α v η ha hv hη)

end Sub.S8639
