import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s31

def vecSupp {F : Type} [Zero F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def nbhd {k h : ℕ} (adj : Fin k → Fin h → Prop) [DecidableRel adj] (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => adj i j)

def nbhdIn {k h : ℕ} (adj : Fin k → Fin h → Prop) [DecidableRel adj]
    (J : Finset (Fin h)) (I' : Finset (Fin k)) : Finset (Fin h) :=
  J.filter (fun j => ∃ i ∈ I', adj i j)

/-- Definition 19 (p. 14) of arXiv:1106.3625v1 as printed, with subset indices
I ⊆ [h] and J ⊆ [k] matched in G and invertibility of the submatrix indexed by
I and J. -/
def InGeneralPositionPrinted {F : Type} [Field F] [DecidableEq F] {k h : ℕ}
    (adj : Fin k → Fin h → Prop) [DecidableRel adj] (c : Fin h → Fin k → F) : Prop :=
  (∀ j : Fin h, vecSupp (c j) = nbhd adj j) ∧
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)),
    (∃ f : {j : Fin h // j ∈ I} ≃ {i : Fin k // i ∈ J}, ∀ j, adj (f j).val j.val) →
    ∀ f : {j : Fin h // j ∈ I} ≃ {i : Fin k // i ∈ J},
      IsUnit (Matrix.of (fun (a b : {j : Fin h // j ∈ I}) => c a.val (f b).val)).det

/-- Theorem 28 (p. 17) of arXiv:1106.3625v1 with printed subset range (every I' ⊆ I,
including I' = ∅) and Definition 19 as printed (p. 14): let q >= n, and let
c_1,...,c_h have supports matching G in general position spanning V. Then Supp(V)
consists of all sets (⋃_{j ∈ J} Γ(j)) \ I where |Γ_J(I')| > |I'| for every I' ⊆ I. -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k h : ℕ) (adj : Fin k → Fin h → Prop) [DecidableRel adj]
    (c : Fin h → Fin k → F),
    n = k + h →
    n ≤ Fintype.card F →
    InGeneralPositionPrinted adj c →
    let V : Submodule F (Fin k → F) := Submodule.span F (Set.range c)
    ∀ S : Finset (Fin k),
      (∃ v ∈ V, vecSupp v = S) ↔
      ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
        I ⊆ J.biUnion (fun j => nbhd adj j) ∧
        S = J.biUnion (fun j => nbhd adj j) \ I ∧
        ∀ I' : Finset (Fin k), I' ⊆ I → I'.card < (nbhdIn adj J I').card

end Audit.A5121s31
