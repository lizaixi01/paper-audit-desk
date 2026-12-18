import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s13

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

noncomputable def signless {k n : ℕ} (H : UniformGraph k n) : ArrayTensor k n :=
  fun t => diagonal H t + adjacency H t

noncomputable def largest {k n : ℕ} (T : ArrayTensor k n) : ℝ :=
  sSup {lam : ℝ | eigenvalue T lam}

def star {k n : ℕ} (H : UniformGraph k n) (d : ℕ) (center : Fin n) : Prop :=
  0 < d ∧ ∃ part : Fin d → Finset (Fin n),
    (∀ i : Fin d, center ∉ part i ∧ (part i).card = k-1) ∧
    (∀ i j : Fin d, i ≠ j → Disjoint (part i) (part j)) ∧
    (∀ v : Fin n, v = center ∨ ∃ i : Fin d, v ∈ part i) ∧
    H.edges = Finset.univ.image (fun i : Fin d => insert center (part i))

def cycle {k n : ℕ} (H : UniformGraph k n) (d : ℕ) : Prop :=
  ∃ (hd : 0 < d) (f : Fin d × Fin (k-1) ≃ Fin n),
    H.edges = Finset.univ.image (fun r : Fin d =>
      insert (f (⟨(r.val+1)%d,Nat.mod_lt _ hd⟩,
        ⟨0,Nat.sub_pos_of_lt (lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) H.order_ge)⟩))
        (Finset.univ.image (fun j : Fin (k-1) => f (r,j))))

def decreases {k1 k2 n1 n2 : ℕ}
    (H1 : UniformGraph k1 n1) (H2 : UniformGraph k2 n2) : Prop :=
  largest (laplacian H1) = largest (signless H1) ∧
  largest (laplacian H2) = largest (signless H2) ∧
  largest (laplacian H2) < largest (laplacian H1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ {k1 k2 n1 n2 : ℕ} (H1 : UniformGraph k1 n1) (H2 : UniformGraph k2 n2)
      (d : ℕ), Even k1 → Even k2 → k1 < k2 →
      ∀ (v1 : Fin n1) (v2 : Fin n2), star H1 d v1 → star H2 d v2 → decreases H1 H2) ∧
  (∀ {k1 k2 n1 n2 : ℕ} (H1 : UniformGraph k1 n1) (H2 : UniformGraph k2 n2)
      (d : ℕ), Even k1 → Even k2 → k1 < k2 →
      cycle H1 d → cycle H2 d → decreases H1 H2)

end Audit.A2916s13
