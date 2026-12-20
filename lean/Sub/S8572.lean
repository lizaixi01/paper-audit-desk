import Audit.A4065
import Audit.A4065s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8572

open Audit.A4065

def repr {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : Prop :=
  ∃ a : Fin k → F, ∀ i, x i = v i *
    ((∑ j : Fin k, a j * α i ^ j.val) + η * a ⟨h, hh⟩ * α i ^ (k - 1 + t))

lemma codeBridge {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F)
    (x : Fin n → F) : x ∈ tgrsCode k α v t h η ↔ repr (t := t) hh α v η x := by
  change (∃ a : Fin k → F, (tgrsGen k α v t h η).mulVec a = x) ↔ _
  unfold repr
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

lemma sdBridge {F : Type} [Field F] {n k t h : ℕ} (hh : h < k) (α v : Fin n → F) (η : F) :
    tgrsCode k α v t h η = dualCode (tgrsCode k α v t h η) ↔
    (∀ x : Fin n → F, repr (t := t) hh α v η x ↔
      ∀ c : Fin n → F, repr (t := t) hh α v η c → (∑ i, x i * c i) = 0) := by
  let C := tgrsCode k α v t h η
  have he : C = dualCode C ↔ ∀ x, x ∈ C ↔ ∀ c ∈ C, (∑ i, x i * c i) = 0 :=
    ⟨fun h x => show x ∈ C ↔ x ∈ dualCode C from SetLike.ext_iff.mp h x,
      fun h => SetLike.ext h⟩
  simpa only [C, codeBridge (t := t) hh] using he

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

theorem solution : Audit.A4065.claim_2 ↔ Audit.A4065s2.claim_1 := by
  constructor
  · intro H F instF instFin n k t h hn hk ht hb hh α v η ha hv hη
    have hcard : n ≤ Fintype.card F := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective α ha
    have orig := H F n k t h hn hk ht hb hh (by omega) α v ha hv η hη
    have sd := sdBridge (t := t) hh α v η
    have cond := condBridge41 (t := t) (h := h) hn α v η
    constructor
    · intro hc
      exact sd.mp (orig.1 (cond.mpr hc))
    · intro hth hs
      exact cond.mp (orig.2 hth (sd.mpr hs))
  · intro H F instF instFin n k t h hn hk ht hb hh _hcard α v ha hv η hη
    have blind := H F n k t h hn hk ht hb hh α v η ha hv hη
    have sd := sdBridge (t := t) hh α v η
    have cond := condBridge41 (t := t) (h := h) hn α v η
    constructor
    · intro hc
      exact sd.mpr (blind.1 (cond.mp hc))
    · intro hth hs
      exact cond.mpr (blind.2 hth (sd.mp hs))

end Sub.S8572
