import Mathlib
import Audit.A1907

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7969

open Audit.A1907

open Finset

-- The all-true sign assignment gives the ordinary harmonic sum. Each
-- other assignment independently negates the indicated indices.
def signedHarmonic : (L : List ℕ) → (Fin L.length → Bool) → ℕ → ℚ
  | [], _, _ => 1
  | p::L, σ, N => summation (fun j =>
      (if σ 0 then (1:ℚ) else -1)^j * harmonicTerm p j *
        signedHarmonic L (fun i => σ i.succ) j) N

def ordinary (L : List ℕ) := signedHarmonic L (fun _ => true)
def allSigns (L : List ℕ) (N : ℕ) := ∑ σ : Fin L.length → Bool, signedHarmonic L σ N

theorem ordinaryStep (p : ℕ) (L : List ℕ) (N : ℕ) :
    ordinary (p::L) (N+1) = ordinary (p::L) N + harmonicTerm p (N+1)*ordinary L (N+1) := by
  simp only [ordinary,signedHarmonic,summation,sum_range_succ,ite_true,one_pow,one_mul]

theorem signsRec (p : ℕ) (L : List ℕ) (N : ℕ) :
    allSigns (p::L) N = summation
      (fun j => (1 + (-1:ℚ)^j) * harmonicTerm p j * allSigns L j) N := by
  let E : Bool × (Fin L.length → Bool) ≃ (Fin (p::L).length → Bool) :=
    Fin.consEquiv (fun _ => Bool)
  rw [allSigns,← Equiv.sum_comp E, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [E, Fin.consEquiv, Equiv.coe_fn_mk, signedHarmonic, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true,ite_true,ite_false,one_pow,one_mul,summation]
  rw [sum_comm, sum_comm (s := univ), ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [allSigns,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem signsStep (p : ℕ) (L : List ℕ) (N : ℕ) :
    allSigns (p::L) (2*(N+1)) = allSigns (p::L) (2*N) +
      2 * harmonicTerm p (2*(N+1)) * allSigns L (2*(N+1)) := by
  have he : (-1:ℚ)^(2*N+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  have hf : (-1:ℚ)^(2*N+1+1) = 1 := by rw [pow_succ,he]; norm_num
  rw [signsRec, signsRec, show 2*(N+1) = 2*N+1+1 by omega]
  simp only [summation,sum_range_succ, he, hf]
  ring

theorem lengthLeWeight (L : List ℕ) (hp : ∀ p ∈ L, 0 < p) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := hp p (by simp)
    have hL := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [List.length_cons,List.sum_cons]
    omega

theorem fullDuplication (L : List ℕ) (hp : ∀ p ∈ L, 0 < p) (N : ℕ) :
    ordinary L N = (2:ℚ)^(L.sum-L.length) * allSigns L (2*N) := by
  induction L generalizing N with
  | nil => simp [ordinary,allSigns,signedHarmonic]
  | cons p L ih =>
    have hp' := hp p (by simp)
    have hL : ∀ q ∈ L, 0 < q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hlen := lengthLeWeight L hL
    induction N with
    | zero => simp [ordinary,allSigns,signedHarmonic,summation]
    | succ N hN =>
      rw [ordinaryStep, hN, signsStep, mul_add, ih hL (N+1)]
      have ht : harmonicTerm p (N+1) =
          (2:ℚ)^(p-1)*(2 * harmonicTerm p (2*(N+1))) := by
        unfold harmonicTerm
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp']
        field_simp
      rw [ht,List.sum_cons,List.length_cons,show p+L.sum-(L.length+1) = p-1+(L.sum-L.length) by omega,
        pow_add]
      ring

theorem prove_claim_1 : Audit.A1907.claim_1 := by
  intro p N hp
  have h := fullDuplication [p] (by simpa using hp) N
  rw [signsRec] at h
  have h0 (k : ℕ) : allSigns [] k = 1 := by simp [allSigns,signedHarmonic]
  simp only [ordinary,signedHarmonic,ite_true,one_pow,one_mul,mul_one,List.sum_singleton,
    List.length_singleton,h0,summation,add_mul,sum_add_distrib] at h
  exact h

end Sub.S7969
