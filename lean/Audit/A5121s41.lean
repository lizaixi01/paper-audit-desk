import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s41

def vecSupp {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def IsKCoreLiteral {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (L : Submodule F (Fin n → F)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ (vecSupp v ⊆ S)

def orthoComp {F : Type} [Field F] {n : ℕ}
    (L : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {w | ∀ v ∈ L, (∑ i : Fin n, v i * w i) = 0}
  add_mem' := by
    intro a b ha hb v hv
    simp [mul_add, Finset.sum_add_distrib, ha v hv, hb v hv]
  zero_mem' := by
    intro v _
    simp
  smul_mem' := by
    intro s a ha v hv
    have hsum : (∑ i : Fin n, v i * (s * a i)) = s * ∑ i : Fin n, v i * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp [hsum, ha v hv]

/-- Definition 12 as printed (including the zero vector) and both following
equivalences (p. 9) of arXiv:1106.3625v1: for a linear subspace L of F_q^n and
S ⊆ [n] with |S| = k, defining S to be a k-core for L iff for all v in L,
supp(v) is not a subset of S, we have (1) S is a k-core for L iff S is a subset
of some set of information coordinates of L^⊥, and (2) for any (n - dim L)-by-n
generator matrix G of L^⊥, S is a k-core for L iff the k columns of G indexed by S
are linearly independent. -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (L : Submodule F (Fin n → F)) (S : Finset (Fin n)),
    S.card = k →
    (IsKCoreLiteral L k S ↔
      ∃ T : Finset (Fin n),
        S ⊆ T ∧
        T.card = Module.finrank F (orthoComp L) ∧
        Function.Bijective (fun (w : orthoComp L) (i : T) => w.val i.val)) ∧
    (∀ G : Matrix (Fin (n - Module.finrank F L)) (Fin n) F,
      Submodule.span F (Set.range G) = orthoComp L →
      (IsKCoreLiteral L k S ↔
        LinearIndependent F (fun (i : S) (r : Fin (n - Module.finrank F L)) => G r i.val)))

end Audit.A5121s41
