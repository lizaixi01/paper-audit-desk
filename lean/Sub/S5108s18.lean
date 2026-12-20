import Mathlib
import Audit.A5108
import Audit.A5108s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5108s18

open Audit.A5108 Audit.A5108s18

set_option maxHeartbeats 100000 in
theorem toggle_bridge {n : ℕ} (w : Fin n → Bool) (i : Fin n) : flipBits w {i} = toggle w i := by
  funext j
  simp only [flipBits,toggle,Finset.mem_singleton]

set_option maxHeartbeats 100000 in
theorem local_bridge {n : ℕ} (f : BooleanFn (Fin n)) (w : Bits (Fin n)) :
    (singles f w).card = localSensitivity f w := by
  unfold singles localSensitivity
  simp only [toggle_bridge]

set_option maxHeartbeats 100000 in
theorem global_bridge {n s : ℕ} (f : BooleanFn (Fin n)) :
    sMax f ≤ s ↔ ∀ w, localSensitivity f w ≤ s := by
  simp only [sMax,Finset.sup_le_iff,Finset.mem_univ,forall_const,local_bridge]

set_option maxHeartbeats 100000 in
theorem entry_bridge18 {n : ℕ} (f : BooleanFn (Fin n)) (w : Bits (Fin n)) (i j : ℕ) :
    entry (neighbours f w) i j ↔ unaryEntry f w i j := by
  have h : firstBits (neighbours f w) i = Finset.univ.filter (fun k : Fin n => k.val < i ∧ f (toggle w k)=true) := by
    ext k
    simp only [firstBits,ones,Finset.mem_filter,Finset.mem_univ,true_and,neighbours,toggle_bridge,and_comm]
  unfold entry unaryEntry
  rw [h]

set_option maxHeartbeats 100000 in
theorem entry_rules18 {n : ℕ} (b : Bits (Fin n)) : matrixRules b (entry b) := by
  refine ⟨fun _ _ => Nat.zero_le _,?_,?_⟩
  · intro i j hij _
    exact Nat.not_le_of_gt (lt_of_le_of_lt (earlyLe b i) hij)
  · intro i j _
    unfold entry
    rw [stepCount]
    by_cases h : b i = true <;> simp [h] <;> omega

set_option maxHeartbeats 100000 in
theorem entry_unique18 {n : ℕ} (b : Bits (Fin n)) (c : ℕ → ℕ → Prop) (hc : matrixRules b c) :
    ∀ i j, i ≤ n → j ≤ n → (c i j ↔ entry b i j) := by
  have h := entry_rules18 b
  intro i
  induction i with
  | zero =>
    rintro (_|j) hi hj
    · simp only [hc.1 0 hi,h.1 0 hi]
    · simp only [hc.2.1 0 (j+1) (by omega) hj,h.2.1 0 (j+1) (by omega) hj]
  | succ i ih =>
    intro j hi hj
    by_cases hlt : i+1 < j
    · simp only [hc.2.1 _ _ hlt hj,h.2.1 _ _ hlt hj]
    cases j with
    | zero => simp only [hc.1 _ hi,h.1 _ hi]
    | succ j =>
      let k : Fin n := ⟨i,hi⟩
      have hc' := hc.2.2 k j (by dsimp only [k]; omega)
      have h' := h.2.2 k j (by dsimp only [k]; omega)
      dsimp only [k] at hc' h'
      rw [hc',h',ih j (by omega) (by omega),ih (j+1) (by omega) hj]

set_option maxHeartbeats 100000 in
theorem test_bridge18 (n s : ℕ) (hs : s<n) (f : BooleanFn (Fin n)) (w : Bits (Fin n))
    (a : Bits (Fin n)) (ha : ∀ i : Fin n, (a i = true ↔ unaryEntry f w (i.val+1) n)) :
    testUnary n s hs (f w) a ↔
      ((f w = false ∧ ¬ unaryEntry f w (s+1) n) ∨ (f w = true ∧ unaryEntry f w (n-s) n)) := by
  have hfirst := ha ⟨s,hs⟩
  have hlast := ha ⟨n-s-1,by omega⟩
  change a ⟨n-s-1,by omega⟩ = true ↔ unaryEntry f w (n-s-1+1) n at hlast
  rw [show n-s-1+1=n-s by omega] at hlast
  have hf : a ⟨s,hs⟩ = false ↔ ¬ unaryEntry f w (s+1) n := by
    change a ⟨s,hs⟩ = true ↔ unaryEntry f w (s+1) n at hfirst
    rw [← hfirst]
    cases a ⟨s,hs⟩ <;> simp
  unfold testUnary
  rw [hf,hlast]

set_option maxHeartbeats 100000 in
theorem exists_bridge18 (n s : ℕ) (hs : s<n) (f : BooleanFn (Fin n)) (w : Bits (Fin n)) :
    (∃ (c : ℕ → ℕ → Prop) (a : Bits (Fin n)),
      matrixRules (neighbours f w) c ∧ (∀ i : Fin n, (a i = true ↔ c (i.val+1) n)) ∧ testUnary n s hs (f w) a) ↔
      ((f w = false ∧ ¬ unaryEntry f w (s+1) n) ∨ (f w = true ∧ unaryEntry f w (n-s) n)) := by
  classical
  constructor
  · rintro ⟨c,a,hc,ha,ht⟩
    have ha' (i : Fin n) : a i = true ↔ unaryEntry f w (i.val+1) n :=
      (ha i).trans ((entry_unique18 (neighbours f w) c hc _ _ (by omega) le_rfl).trans (entry_bridge18 f w _ _))
    exact (test_bridge18 n s hs f w a ha').mp ht
  · intro h
    let c := entry (neighbours f w)
    let a : Bits (Fin n) := fun i => if c (i.val+1) n then true else false
    have hac (i : Fin n) : a i = true ↔ c (i.val+1) n := by
      unfold a
      by_cases hi : c (i.val+1) n <;> simp only [hi,if_true,if_false,Bool.false_eq_true]
    have hau (i : Fin n) : a i = true ↔ unaryEntry f w (i.val+1) n := (hac i).trans (entry_bridge18 f w _ _)
    exact ⟨c,a,entry_rules18 _,hac,(test_bridge18 n s hs f w a hau).mpr h⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5108.claim_18 ↔ Audit.A5108s18.claim_1 := by
  unfold Audit.A5108.claim_18 Audit.A5108s18.claim_1
  constructor
  · intro h n s hs f
    rw [← global_bridge f]
    exact ((h n s f).2 hs).trans (forall_congr' (exists_bridge18 n s hs f))
  · intro h n s f
    refine ⟨by simp only [sMax,Finset.sup_le_iff,Finset.mem_univ,forall_const],?_⟩
    intro hs
    rw [global_bridge f]
    exact (h n s hs f).trans (forall_congr' (exists_bridge18 n s hs f)).symm

end Sub.S5108s18
