import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10317

open Finset
open scoped Classical

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Parts (n : ℕ) := Finset (Block n)
abbrev CopyData (n : ℕ) := Block n × Finset (Sym2 (Fin n))
variable {h n : ℕ}

def embeds (H : Graph h) (G : Graph n) (u : Fin h → Fin n) : Prop :=
  Function.Injective u ∧ ∀ i j, H.Adj i j → G.Adj (u i) (u j)

-- An ordinary subgraph copy records both vertices (including isolates) and
-- edges. Taking the image counts each copy once, independent of labelling.
noncomputable def copies (H : Graph h) (G : Graph n) : Finset (CopyData n) :=
  (univ.filter (embeds H G)).image (fun u => (univ.image u, H.edgeFinset.image (Sym2.map u)))

def tower : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 ^ tower k

-- [REPAIR] SAFE_GENERALIZATION: L104 and L493 specify no rounding of the tower.
-- At every integral height the two bounds force equality. Between levels we
-- allow both neighbouring values and every monotone interpolation. For x < 0
-- this also allows the usual constant continuation at the empty tower.
def towerAt (x y : ℝ) : Prop :=
  ∀ k : ℕ, ((k : ℝ) ≤ x → (tower k : ℝ) ≤ y) ∧ (x ≤ (k : ℝ) → y ≤ (tower k : ℝ))

-- [REPAIR] SAFE_GENERALIZATION: use towerAt at the printed real height,
-- covering both rounding conventions. L74–76 give positive ε and δ and
-- an upper bound on deletions. There is no ε < 1 or edge assumption on H.
def claim_1 : Prop :=
  ∀ h (H : Graph h) (ε δ : ℝ), 0 < ε → 0 < δ →
    towerAt (5 * (h : ℝ)^4 * Real.log ε⁻¹) δ⁻¹ →
    ∀ n (G : Graph n), ((copies H G).card : ℝ) ≤ δ * n^h →
      ∃ R ⊆ G.edgeFinset, (R.card : ℝ) ≤ ε * n^2 ∧ H.Free (G.deleteEdges ↑R)

-- [REPAIR] IMPLICIT_GUARD: partitioning E (L434) means every block is
-- nonempty. An image with no edges cannot contribute a block to this count.
def coversBy (H : Graph h) (G : Graph n) (e : ℝ) : Prop :=
  ∃ C ⊆ copies H G, (C.card : ℝ) = e * n^2 ∧
    (∀ c ∈ C, c.2.Nonempty) ∧ (C : Set (CopyData n)).PairwiseDisjoint Prod.snd ∧
    C.biUnion Prod.snd = G.edgeFinset

def partitionOf (P : Parts n) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ (P : Set (Block n)).PairwiseDisjoint id ∧ P.biUnion id = univ

def finer (Q P : Parts n) : Prop :=
  ∀ B ∈ Q, ∃ A ∈ P, B ⊆ A

def balanced (P : Parts n) (m : ℕ) (v : ℝ) : Prop :=
  (∀ A ∈ P, A.card ≤ m) ∧
  ((∑ A ∈ P.filter (fun A => A.card ≠ m), A.card : ℕ) : ℝ) ≤ v * n

noncomputable def area (A B : Block n) : ℝ := (A.card : ℝ) * B.card

noncomputable def density (G : Graph n) (A B : Block n) : ℝ :=
  (((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card : ℝ) / area A B

noncomputable def ent (x : ℝ) : ℝ := if x = 0 then 0 else x * Real.log x

noncomputable def value (G : Graph n) (P : Parts n) : ℝ :=
  ∑ A ∈ P, ∑ B ∈ P, area A B / (n : ℝ)^2 * ent (density G A B)

-- [REPAIR] IMPLICIT_GUARD: coversBy uses nonempty edge blocks as required by
-- the partition in L434. A positive m forces n and e positive, hence also a
-- block with an edge, so h ≥ 2. The vertex partition then forces T ≥ 1.
-- [REPAIR] SAFE_GENERALIZATION: allow real upper bounds T on the number of
-- parts, including every integral T. Both occurrences of T retain that value.
def claim_2 : Prop :=
  ∀ h (H : Graph h) n (G : Graph n) (e : ℝ), coversBy H G e →
    ∀ m : ℕ, 0 < m → (m : ℝ) ≤ e / 4 * n →
    ∀ (T : ℝ) (P : Parts n), partitionOf P → (P.card : ℝ) ≤ T → balanced P m (e / 8) →
    ((copies H G).card : ℝ) ≤ ((2 : ℝ)^((40 / e)^(h^2)))⁻¹ * (T^h)⁻¹ * n^h →
      ∃ Q, partitionOf Q ∧ finer Q P ∧
        (Q.card : ℝ) ≤ ((2 : ℝ)^((2 : ℝ)^((50 / e)^(h^2))))^T ∧
        value G P + e / (4 * (h : ℝ)^2) ≤ value G Q ∧ ∃ r, balanced Q r (e / 8)

end Audit.A10317
