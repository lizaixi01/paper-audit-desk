import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8664

-- Auxiliary definitions and claims for arXiv:1206.3804, Locally Repairable
-- Codes, by Papailiopoulos and Dimakis.
-- A file of M bits is coded into n symbols of alpha bits. G maps a file
-- to its n symbols. projCard G S counts distinct projections of the code
-- onto the coordinate set S. determines G S says the projection onto S is
-- injective, so S alone recovers the file. nonDetMax G is the largest size
-- of a coordinate set that does not determine the file. codeDist G is
-- n minus nonDetMax G, the distance of the code in the sense of the paper.
-- Ceilings are coded with Nat division: the ceiling of M over alpha is
-- (M + alpha - 1) / alpha, and similarly for the ceiling of M over r alpha.

noncomputable def projCard {n : ℕ} {File Sym : Type*} [Fintype File] [Fintype Sym]
    [DecidableEq Sym] (G : File → (Fin n → Sym)) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.image (fun x => fun i : S => G x i)).card

def determines {n : ℕ} {File Sym : Type*} [Fintype File] [Fintype Sym]
    (G : File → (Fin n → Sym)) (S : Finset (Fin n)) : Prop :=
  Function.Injective (fun x => fun i : S => G x i)

noncomputable def nonDetMax {n : ℕ} {File Sym : Type*} [Fintype File] [Fintype Sym]
    [DecidableEq Sym] (G : File → (Fin n → Sym)) : ℕ :=
  (@Finset.filter (Finset (Fin n)) (fun S : Finset (Fin n) => ¬ determines G S)
    (fun S => Classical.propDecidable _) Finset.univ).sup Finset.card

noncomputable def codeDist {n : ℕ} {File Sym : Type*} [Fintype File] [Fintype Sym]
    [DecidableEq Sym] (G : File → (Fin n → Sym)) : ℕ :=
  n - nonDetMax G

-- Section 5 explicit construction. The file has r parts, each a k-tuple
-- over ZMod p. sec5RS encodes one part with a Reed-Solomon code, evaluating
-- the polynomial with coefficients x at the point j. sec5Parity is the
-- parity row, the sum of the r Reed-Solomon rows. Nodes are grouped in
-- blocks of r + 1 consecutive coordinates. sec5Idx gives the coordinate
-- stored in block b of node j, by circular placement inside its group.
-- sec5Node is the content of block b of node j, and sec5Encode is the
-- whole encoding.

def sec5RS {p n k : ℕ} (x : Fin k → ZMod p) (j : Fin n) : ZMod p :=
  ∑ t : Fin k, x t * ((j.val : ZMod p)) ^ (t.val)

def sec5Parity {p n r k : ℕ} (x : Fin r → (Fin k → ZMod p)) (j : Fin n) : ZMod p :=
  ∑ l : Fin r, sec5RS (x l) j

def sec5Idx {n r : ℕ} (j : Fin n) (b : Fin (r + 1)) : ℕ :=
  j.val / (r + 1) * (r + 1) + ((j.val % (r + 1) + b.val) % (r + 1))

lemma sec5Idx_lt {n r : ℕ} (hn : (r + 1) ∣ n) (j : Fin n) (b : Fin (r + 1)) :
    sec5Idx j b < n := by
  obtain ⟨c, hc⟩ := hn
  have hq0 : 0 < r + 1 := by omega
  have hmod : (j.val % (r + 1) + b.val) % (r + 1) < r + 1 := Nat.mod_lt _ hq0
  have hlt : j.val / (r + 1) < c := by
    rw [Nat.div_lt_iff_lt_mul hq0]
    have hj : j.val < (r + 1) * c := by rw [← hc]; exact j.isLt
    have hcomm : c * (r + 1) = (r + 1) * c := Nat.mul_comm _ _
    omega
  have hle : (j.val / (r + 1) + 1) * (r + 1) ≤ c * (r + 1) :=
    Nat.mul_le_mul (by omega : j.val / (r + 1) + 1 ≤ c) (le_refl _)
  have heq : c * (r + 1) = n := by rw [hc]; ring
  have hexp : j.val / (r + 1) * (r + 1) + (j.val % (r + 1) + b.val) % (r + 1)
      < (j.val / (r + 1) + 1) * (r + 1) := by
    have hexp2 : (j.val / (r + 1) + 1) * (r + 1)
        = j.val / (r + 1) * (r + 1) + (r + 1) := by ring
    omega
  unfold sec5Idx
  omega

noncomputable def sec5Node {p n r k : ℕ} (hn : (r + 1) ∣ n)
    (x : Fin r → (Fin k → ZMod p)) (j : Fin n) (b : Fin (r + 1)) : ZMod p :=
  if h : b.val < r then sec5RS (x ⟨b.val, h⟩) ⟨sec5Idx j b, sec5Idx_lt hn j b⟩
  else sec5Parity x ⟨sec5Idx j b, sec5Idx_lt hn j b⟩

noncomputable def sec5Encode {p n r k : ℕ} (hn : (r + 1) ∣ n)
    (x : Fin r → (Fin k → ZMod p)) : Fin n → (Fin (r + 1) → ZMod p) :=
  fun j b => sec5Node hn x j b

-- Theorem 1, the main distance bound for locally repairable codes:
-- d <= n - ceil(M / alpha) - ceil(M / (r alpha)) + 2.

def claim_1 : Prop :=
  ∀ {n M α r : ℕ}, 1 ≤ r → r < n → 1 ≤ α → 1 ≤ M →
    ∀ (G : Fin (2^M) → (Fin n → Fin (2^α))), Function.Injective G →
    (∀ i : Fin n, ∃ R : Finset (Fin n), R ⊆ Finset.univ.erase i ∧ R.card = r ∧
      ∃ g : (R → Fin (2^α)) → Fin (2^α), ∀ x, G x i = g (fun k : R => G x k)) →
    codeDist G ≤ n - (M + α - 1) / α - (M + r * α - 1) / (r * α) + 2

-- Theorem 2: when (r + 1) divides n and r <= n - d, with d the bound of
-- Theorem 1, there is an optimal locally repairable code attaining the
-- bound. The hypothesis r + d <= n is the paper hypothesis r <= n - d.

def claim_2 : Prop :=
  ∀ {n M α r : ℕ}, 1 ≤ r → r < n → 1 ≤ α → 1 ≤ M →
    (r + 1) ∣ n →
    r + (n - (M + α - 1) / α - (M + r * α - 1) / (r * α) + 2) ≤ n →
    ∃ (G : Fin (2^M) → (Fin n → Fin (2^α))), Function.Injective G ∧
      (∀ i : Fin n, ∃ R : Finset (Fin n), R ⊆ Finset.univ.erase i ∧ R.card = r ∧
        ∃ g : (R → Fin (2^α)) → Fin (2^α), ∀ x, G x i = g (fun k : R => G x k)) ∧
      codeDist G = n - (M + α - 1) / α - (M + r * α - 1) / (r * α) + 2

-- Section 5 construction, locality: every node of the explicit construction
-- is recoverable from the r other nodes of its group of r + 1 nodes.

def claim_3 : Prop :=
  ∀ {p n r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n ≤ p)
    (hn : (r + 1) ∣ n),
    ∀ (j : Fin n),
      ∃ R : Finset (Fin n), R ⊆ Finset.univ.erase j ∧ R.card = r ∧
        ∃ g : (R → (Fin (r + 1) → ZMod p)) → (Fin (r + 1) → ZMod p),
          ∀ y : Fin r → (Fin k → ZMod p),
            sec5Encode hn y j = g (fun i : R => sec5Encode hn y i)

-- Section 5 construction: any k nodes determine the whole file, so the
-- distance is at least n - k + 1.

def claim_4 : Prop :=
  ∀ {p n r k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n ≤ p)
    (hn : (r + 1) ∣ n),
    ∀ (S : Finset (Fin n)), S.card = k →
      Function.Injective (fun y : Fin r → (Fin k → ZMod p) =>
        fun j : S => sec5Encode hn y j)

-- Section 5 construction: the distance is exactly n - k + 1.

def claim_5 : Prop :=
  ∀ {p n r k : ℕ} [NeZero p] (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnp : n ≤ p) (hn : (r + 1) ∣ n),
    codeDist (sec5Encode hn : (Fin r → (Fin k → ZMod p)) →
      (Fin n → (Fin (r + 1) → ZMod p))) = n - k + 1

-- Section 5 optimality arithmetic: the Theorem 1 bound equals n - k + 1
-- for M = r k and alpha = r + 1 exactly when (r + 1) does not divide k.
-- With alpha = r + 1, ceil(M / alpha) = ceil(r k / (r + 1)) and
-- ceil(M / (r alpha)) = ceil(k / (r + 1)).

def claim_6 : Prop :=
  ∀ {r k : ℕ}, 1 ≤ r → ¬ (r + 1) ∣ k →
    (r * k + r) / (r + 1) + (k + r) / (r + 1) = k + 1

end Audit.A8664
