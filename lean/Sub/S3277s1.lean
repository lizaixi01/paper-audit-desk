import Mathlib
import Audit.A3277
import Audit.A3277s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s1

open Audit.A3277 Audit.A3277s1

set_option maxHeartbeats 100000 in
theorem project_chain {n : ℕ} (X : Type) (A : Fin (n+1) → Type)
    (f : ∀ i, X → A i) :
    printedChainSet X A f =
      {x : Fin (n+1) → X | ∀ i : Fin n, f i.succ (x i.castSucc) = f i.succ (x i.succ)} := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    intro i
    have he := v.property i.succ
    rw [Fin.castSucc_succ] at he
    exact he
  · intro hx
    let v : Fin (n+2) → X := Fin.cons (x 0) x
    have hv : ∀ i : Fin (n+1), f i (v i.castSucc) = f i (v i.succ) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [v]
      · rw [Fin.castSucc_succ]
        simpa only [v,Fin.cons_succ] using hx j
    refine ⟨⟨v,hv⟩,funext (fun i => ?_)⟩
    change v i.succ = x i
    simp only [v,Fin.cons_succ]

set_option maxHeartbeats 100000 in
theorem restrict_count (n : ℕ) (X : Type) [Fintype X] (A : ℕ → Type)
    [∀ i, Fintype (A i)] (f : ∀ i, X → A i) :
    printedChainCount X (fun i : Fin (n+1) => A i.val) (fun i => f i.val) =
      iterCard n X A f := by
  unfold printedChainCount iterCard iterSet
  have h := project_chain X (fun i : Fin (n+1) => A i.val) (fun i => f i.val)
  rw [h]
  rfl

def extendIndex (n i : ℕ) : Fin (n+1) := Fin.ofNat (n+1) i

set_option maxHeartbeats 100000 in
theorem extend_succ (n : ℕ) (i : Fin n) : extendIndex n (i.val+1)=i.succ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.succ.isLt

set_option maxHeartbeats 100000 in
theorem extend_count (n : ℕ) (X : Type) [Fintype X] (A : Fin (n+1) → Type)
    [∀ i, Fintype (A i)] (f : ∀ i, X → A i) :
    iterCard n X (fun i => A (extendIndex n i)) (fun i => f (extendIndex n i)) =
      printedChainCount X A f := by
  unfold iterCard iterSet printedChainCount
  rw [project_chain]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro i
  rw [extend_succ]

set_option maxHeartbeats 100000 in
theorem pow_factor (n : ℕ) : (2 : ℚ)^(-(n : ℤ)) = ((1 : ℚ)/2)^n := by
  rw [zpow_neg,zpow_natCast,one_div_pow,one_div]

set_option maxHeartbeats 100000 in
theorem empty_count (n : ℕ) (X : Type) [Fintype X] [IsEmpty X] (A : ℕ → Type)
    [∀ i, Fintype (A i)] (f : ∀ i, X → A i) :
    iterCard n X A f=0 := by
  unfold iterCard
  have he : iterSet n X A f = ∅ := by
    ext x
    exact isEmptyElim (x 0)
  rw [he,Set.ncard_empty]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3277.claim_1 ↔ Audit.A3277s1.claim_1 := by
  classical
  unfold Audit.A3277.claim_1 Audit.A3277s1.claim_1
  constructor
  · intro h n X _ A _ f M hM
    by_cases hp : ∀ i : Fin n, 0 < Nat.card (A (i.val+1))
    · have he := h n X (fun i : Fin (n+1) => A i.val) (fun i => f i.val) hp M hM
      rw [restrict_count] at he
      simpa only [Nat.card_eq_fintype_card,Fin.val_succ,pow_factor] using he
    · push_neg at hp
      obtain ⟨i,hi⟩ := hp
      have hc : Fintype.card (A (i.val+1)) = 0 := by
        rw [Nat.card_eq_fintype_card] at hi
        omega
      letI : IsEmpty (A (i.val+1)) := Fintype.card_eq_zero_iff.mp hc
      letI : IsEmpty X := ⟨fun x => isEmptyElim (f (i.val+1) x)⟩
      rw [empty_count]
      simp only [Fintype.card_eq_zero,Nat.cast_zero,zero_pow (by omega : M≠0), zero_pow (by omega : n+1≠0),
        zero_div,mul_zero,le_refl]
  · intro h n X A _ _ f hp M hm
    letI : Fintype X := Fintype.ofFinite X
    letI : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite (A i)
    have he := h n X (fun i => A (extendIndex n i)) (fun i => f (extendIndex n i)) M hm
    rw [extend_count,pow_factor] at he
    simp only [extend_succ,← Nat.card_eq_fintype_card] at he
    exact he

end Sub.S3277s1
