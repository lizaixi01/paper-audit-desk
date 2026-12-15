import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s4

/-!
  Paper 2111.11901, Corollary 4.1 (the corollary immediately after Theorem 4.2).

  Theorem 4.2 (t21): let t, k, s, m be positive integers with s | m and
  t <= 2^(s-1) - 2. Let F_{2^s} = {alpha_1, ..., alpha_{2^s}} be the subfield
  of F_{2^m} and eta in F_{2^m}^*. Put alpha = (alpha_1, ..., alpha_{2^s}) and
  v = (v_1, ..., v_{2^s}) with
      v_i = sum_{j != i} (alpha_i - alpha_j)^(-2^(m-1)).
  Then C_{2^(s-1), 2^s}(alpha, v, t, 2^(s-1) - t, eta) is a self-dual m-MDS
  code with m <= t.

  Corollary 4.1: taking eta in F_{2^m}^* \ F_{2^s} in Theorem 4.2, the code
  C_{2^(s-1), 2^s}(alpha, v, t, 2^(s-1) - t, eta) is a self-dual MDS code.
-/

/- Hamming weight of a vector of length n. -/
def hammingWeight {n : ℕ} {F : Type*} [DecidableEq F] [Zero F] (x : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/- The evaluation of a twisted polynomial of Definition 2.1:
   f(x) = sum_{i=0}^{k-1} a_i x^i + eta * a_h * x^(k-1+t),
   followed by the multiplication by v. This is the linear map whose image
   is the TGRS code C_{k,n}(alpha, v, t, h, eta). -/
def twistEval {F : Type*} [Field F] (k n t : ℕ) (h : Fin k) (η : F)
    (α : Fin n → F) (v : Fin n → F) : (Fin k → F) →ₗ[F] (Fin n → F) where
  toFun a j :=
    v j * ((∑ i : Fin k, a i * α j ^ (i : ℕ)) + η * a h * α j ^ (k - 1 + t))
  map_add' a b := by
    ext j
    simp [add_mul, Finset.sum_add_distrib, mul_add, add_assoc, add_left_comm, add_comm]
  map_smul' c a := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    have hsum : (∑ i : Fin k, (c * a i) * α j ^ (i : ℕ)) =
        c * (∑ i : Fin k, a i * α j ^ (i : ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hsum]
    ring

/- The TGRS code C_{k,n}(alpha, v, t, h, eta). -/
def tgrsCode {F : Type*} [Field F] (k n t : ℕ) (h : Fin k) (η : F)
    (α : Fin n → F) (v : Fin n → F) : Submodule F (Fin n → F) :=
  LinearMap.range (twistEval k n t h η α v)

/- The dual code with respect to the standard dot product sum_j x_j y_j. -/
def dualCode {n : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {x | ∀ y ∈ C, ∑ j, x j * y j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x z hx hz y hy
    simp [add_mul, Finset.sum_add_distrib, hx y hy, hz y hy]
  smul_mem' := by
    intro c x hx y hy
    simp [mul_assoc, ← Finset.mul_sum, hx y hy]

/- Minimum Hamming distance of a code. -/
noncomputable def minDist {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf (hammingWeight '' {x | x ∈ C ∧ x ≠ 0})

/- Singleton defect S(C) = n + 1 - k - d. -/
noncomputable def singletonDefect {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) : ℕ :=
  n + 1 - Module.finrank F C - minDist C

/- C is self-dual: C = C^perp. -/
def isSelfDual {n : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Fin n → F)) : Prop :=
  C = dualCode C

/- C is MDS: S(C) = S(C^perp) = 0 (i.e. m = 0 in the m-MDS definition). -/
def isMDS {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) : Prop :=
  singletonDefect C = 0 ∧ singletonDefect (dualCode C) = 0

/- Corollary 4.1. -/
def claim_1 : Prop :=
  ∀ (m s t : ℕ) (hm : 0 < m) (hs : 0 < s) (ht : 0 < t)
    (hsm : s ∣ m) (htb : t ≤ 2 ^ (s - 1) - 2),
    ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K],
      Nat.card K = 2 ^ m →
      ∀ (S : Subfield K), Nat.card S = 2 ^ s →
      ∀ (α : Fin (2 ^ s) → K),
        (∃ e : Fin (2 ^ s) ≃ S, ∀ i, α i = (e i : K)) →
        ∀ (η : K), η ≠ 0 → η ∉ (S : Set K) →
          let k := 2 ^ (s - 1)
          let h : Fin k := ⟨k - t, Nat.sub_lt (pow_pos (by norm_num) (s - 1)) ht⟩
          let v : Fin (2 ^ s) → K := fun i =>
            ∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹
          let C := tgrsCode k (2 ^ s) t h η α v
          isSelfDual C ∧ isMDS C

end Audit.A4065s4
