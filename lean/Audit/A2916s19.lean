import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s19

open scoped BigOperators

abbrev ArrayTensor (k n : ℕ) := (Fin k → Fin n) → ℝ

structure UniformGraph (k n : ℕ) where
  edges : Finset (Finset (Fin n))
  order_ge : 3 ≤ k
  enough_vertices : k ≤ n
  uniform_size : ∀ e ∈ edges, e.card = k
  has_edge : edges.Nonempty

def vertexDegree {k n : ℕ} (H : UniformGraph k n) (i : Fin n) : ℕ :=
  (H.edges.filter (fun e => i ∈ e)).card

noncomputable def adjacency {k n : ℕ} (H : UniformGraph k n) : ArrayTensor k n :=
  fun t => if Finset.image t Finset.univ ∈ H.edges then
    (1 : ℝ) / ((Nat.factorial (k-1) : ℕ) : ℝ) else 0

def diagonal {k n : ℕ} (H : UniformGraph k n) : ArrayTensor k n :=
  fun t => if ∀ a b : Fin k, t a = t b then
    (vertexDegree H (t ⟨0,lt_of_lt_of_le (Nat.zero_lt_succ 2) H.order_ge⟩) : ℝ) else 0

noncomputable def laplacian {k n : ℕ} (H : UniformGraph k n) : ArrayTensor k n :=
  fun t => diagonal H t - adjacency H t

def identityArray (k n : ℕ) : ArrayTensor k n :=
  fun t => if ∀ a b : Fin k, t a = t b then 1 else 0

def eigenvalue {k n : ℕ} (T : ArrayTensor k n) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n,
    (∑ f : Fin (k-1) → Fin n,
      (lam * identityArray k n (fun j : Fin k => if h : j.val = 0 then i else
        f ⟨j.val-1,Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h) j.isLt⟩) -
      T (fun j : Fin k => if h : j.val = 0 then i else
        f ⟨j.val-1,Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h) j.isLt⟩)) *
      ∏ r : Fin (k-1), x (f r)) = 0

private theorem pathIndexBound {k d r j : ℕ} (hr : r < d) (hj : j < k) :
    r*(k-1)+j < d*(k-1)+1 := by
  have hj' : j ≤ k-1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hj)
  have h := Nat.add_le_add_left hj' (r*(k-1))
  rw [← Nat.succ_mul] at h
  exact Nat.lt_succ_of_le (h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)))

def path {k n : ℕ} (H : UniformGraph k n) (d : ℕ) : Prop :=
  ∃ (hd : 0 < d) (f : Fin (d*(k-1)+1) ≃ Fin n),
    H.edges = Finset.univ.image (fun r : Fin d =>
      Finset.univ.image (fun j : Fin k =>
        f ⟨r.val*(k-1)+j.val,pathIndexBound r.isLt j.isLt⟩))

def uniqueRoot (f : ℝ → ℝ) (x : ℝ) : Prop :=
  f x = 0 ∧ ∀ y : ℝ, f y = 0 → y = x

def printedSpectrum (k : ℕ) (lam : ℝ) : Prop :=
  (lam = 2 ∨ lam = 0) ∨
  (0 < lam ∧ lam < 1 ∧ uniqueRoot (fun t => (t-2)*(1-t)^(k-1)+1) lam) ∨
  (0 < lam ∧ lam < 1 ∧ uniqueRoot (fun t => (t-2)^2*(1-t)^(k-2)-1) lam) ∨
  (0 < lam ∧ lam < 2 ∧ (lam-2)^2*(1-lam)^(k-1)+2*lam-3 = 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ {k n : ℕ} (H : UniformGraph k n) (lam : ℝ),
    Odd k → path H 3 → lam ≠ 1 →
    (printedSpectrum k lam ↔ eigenvalue (laplacian H) lam)

end Audit.A2916s19
