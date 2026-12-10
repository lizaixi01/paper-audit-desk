import Mathlib

set_option autoImplicit false

namespace Audit.A1681

noncomputable def walkMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Matrix.mulVec ((G.adjMatrix ℤ) ^ j.val) (fun _ => 1) i

def isControllableGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  (walkMatrix G).det ≠ 0

def inFamilyF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  isControllableGraph G ∧
  ∃ b : ℤ, ¬ (2 : ℤ) ∣ b ∧ Squarefree b ∧
    (walkMatrix G).det = (2 : ℤ) ^ (n / 2) * b

noncomputable def isGenCospectral {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel Gᶜ.Adj] [DecidableRel Hᶜ.Adj] : Prop :=
  (G.adjMatrix ℤ).charpoly = (H.adjMatrix ℤ).charpoly ∧
  (Gᶜ.adjMatrix ℤ).charpoly = (Hᶜ.adjMatrix ℤ).charpoly

def isDGS {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (H : SimpleGraph (Fin n)),
    (letI := Classical.decRel G.Adj
     letI := Classical.decRel H.Adj
     letI := Classical.decRel Gᶜ.Adj
     letI := Classical.decRel Hᶜ.Adj
     isGenCospectral G H) →
    Nonempty (G ≃g H)

def inQGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Q : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  Q * Q.transpose = 1 ∧
  Matrix.mulVec Q (fun _ => 1) = (fun _ => 1) ∧
  ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
    Q.transpose * (G.adjMatrix ℚ) * Q = H.adjMatrix ℚ

def hasLevel {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ) : Prop :=
  IsLeast {m : ℕ | 1 ≤ m ∧ ∀ i j : Fin n, ∃ z : ℤ, (m : ℚ) * Q i j = (z : ℚ)} l

def isPermMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, Q i j = if σ i = j then 1 else 0

def isSNF {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) : Prop :=
  ∃ U V : Matrix (Fin n) (Fin n) ℤ,
    |U.det| = 1 ∧ |V.det| = 1 ∧
    (∀ i : Fin n, 0 < d i) ∧
    (∀ (i : Fin n) (h : i.val + 1 < n), d i ∣ d ⟨i.val + 1, h⟩) ∧
    M = U * Matrix.diagonal d * V

noncomputable def rank2 {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) : ℕ :=
  Matrix.rank (M.map (Int.castRingHom (ZMod 2)))

noncomputable def matHalfMod2 {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) :
    Matrix (Fin m) (Fin k) (ZMod 2) :=
  M.map (fun x : ℤ => ((x / 2 : ℤ) : ZMod 2))

noncomputable def rank2Half {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) : ℕ :=
  Matrix.rank (matHalfMod2 M)

noncomputable def w1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Matrix.mulVec ((G.adjMatrix ℤ) ^ (2 * j.val)) (fun _ => 1) i

noncomputable def wTildeEven {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin ((n + 1) / 2)) ℤ :=
  fun i j => Matrix.mulVec ((G.adjMatrix ℤ) ^ j.val) (fun _ => 1) i

noncomputable def wTildeOdd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin ((n + 1) / 2 - 1)) ℤ :=
  fun i j => Matrix.mulVec ((G.adjMatrix ℤ) ^ (j.val + 1)) (fun _ => 1) i

noncomputable def wTilde1Even {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin ((n + 1) / 2)) ℤ :=
  fun i j => Matrix.mulVec ((G.adjMatrix ℤ) ^ (2 * j.val)) (fun _ => 1) i

noncomputable def wTilde1Odd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin ((n + 1) / 2 - 1)) ℤ :=
  fun i j => Matrix.mulVec ((G.adjMatrix ℤ) ^ (2 * (j.val + 1))) (fun _ => 1) i

def isSNFType3 {n : ℕ} (d : Fin n → ℤ) (b : ℤ) : Prop :=
  ∀ i : Fin n,
    (i.val < (n + 1) / 2 → d i = 1) ∧
    ((n + 1) / 2 ≤ i.val → i.val + 1 < n → ∃ l : ℕ, 1 ≤ l ∧ d i = (2 : ℤ) ^ l) ∧
    (2 ≤ n → i.val + 1 = n → ∃ l : ℕ, 1 ≤ l ∧ d i = (2 : ℤ) ^ l * b)

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    inFamilyF G → isDGS G

def claim_2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    ((∃ (H : SimpleGraph (Fin n)),
      letI := Classical.decRel H.Adj
      letI := Classical.decRel Gᶜ.Adj
      letI := Classical.decRel Hᶜ.Adj
      isGenCospectral G H) ↔
     (∃ (Q : Matrix (Fin n) (Fin n) ℚ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      Q * Q.transpose = 1 ∧
      Matrix.mulVec Q (fun _ => 1) = (fun _ => 1) ∧
      Q.transpose * (G.adjMatrix ℚ) * Q = H.adjMatrix ℚ))

def claim_3 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    (isDGS G ↔ ∀ Q : Matrix (Fin n) (Fin n) ℚ, inQGraph G Q → isPermMatrix Q)

def claim_4 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (M : Matrix (Fin n) (Fin n) ℤ),
    M.det ≠ 0 → ∃ d : Fin n → ℤ, isSNF M d

def claim_5 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    ∀ (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ),
      inQGraph G Q → hasLevel Q l →
      ∀ d : Fin n → ℤ, isSNF (walkMatrix G) d →
      (l : ℤ) ∣ d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

def claim_6 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    ∀ (Q : Matrix (Fin n) (Fin n) ℚ) (l p : ℕ),
      inQGraph G Q → hasLevel Q l →
      Nat.Prime p → 2 < p →
      (p : ℤ) ∣ (walkMatrix G).det →
      ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix G).det) →
      ¬ (p ∣ l)

def claim_7 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    inFamilyF G →
    ∀ (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ),
      inQGraph G Q → hasLevel Q l → ∃ m : ℕ, l = 2 ^ m

def claim_8 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    (∃ (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ),
      inQGraph G Q ∧ hasLevel Q l ∧ 2 ∣ l) →
    ∃ u : Fin n → ℤ,
      (∀ i : Fin n, u i = 0 ∨ u i = 1) ∧
      (∃ i : Fin n, u i % 2 ≠ 0) ∧
      (∀ k : ℕ, k < n →
        (dotProduct u (Matrix.mulVec ((G.adjMatrix ℤ) ^ k) u)) % 4 = 0) ∧
      (∀ j : Fin n, (Matrix.mulVec (walkMatrix G).transpose u j) % 2 = 0)

def claim_9 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∀ l : ℕ, 1 ≤ l →
      Even (dotProduct (fun _ => (1 : ℤ))
        (Matrix.mulVec ((G.adjMatrix ℤ) ^ l) (fun _ => (1 : ℤ))))

def claim_10 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    rank2 (walkMatrix G) ≤ (n + 1) / 2

def claim_11 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (walkMatrix G).det ≠ 0 →
    (2 : ℤ) ^ (n / 2) ∣ (walkMatrix G).det

def claim_12 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    inFamilyF G →
    (∃ (b : ℤ) (d : Fin n → ℤ),
      0 < b ∧ ¬ (2 : ℤ) ∣ b ∧ Squarefree b ∧
      isSNF (walkMatrix G) d ∧
      ∀ i : Fin n,
        (i.val < (n + 1) / 2 → d i = 1) ∧
        ((n + 1) / 2 ≤ i.val → i.val + 1 < n → d i = 2) ∧
        (2 ≤ n → i.val + 1 = n → d i = 2 * b)) ∧
    rank2 (walkMatrix G) = (n + 1) / 2

def claim_13 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    rank2 (walkMatrix G) = (n + 1) / 2 →
    ∀ (cols : Fin (n / 2) → Fin n),
      Function.Injective cols →
      (Odd n → ∀ j : Fin (n / 2), cols j ≠ ⟨0, hn⟩) →
      LinearIndependent (ZMod 2)
        (fun (j : Fin (n / 2)) (i : Fin n) => (walkMatrix G i (cols j) : ZMod 2)) →
      Submodule.span (ZMod 2) (Set.range (fun (j : Fin (n / 2)) (i : Fin n) =>
        (walkMatrix G i (cols j) : ZMod 2))) =
      LinearMap.ker ((walkMatrix G).transpose.map (Int.castRingHom (ZMod 2))).mulVecLin

def claim_14 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (M : Matrix (Fin n) (Fin n) ℤ),
    M.transpose = M →
    (∀ i j : Fin n, ((M ^ 2) i j) % 2 = 0) →
    ∀ i : Fin n, (Matrix.mulVec M (fun _ => 1) i) % 2 = 0

def claim_15 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ((Even n → rank2 (wTilde1Even G) = rank2 (w1 G)) ∧
     (Odd n → rank2 (wTilde1Odd G) = rank2 (w1 G))) ∧
    ((Even n → rank2 (wTildeEven G) = rank2 (walkMatrix G)) ∧
     (Odd n → rank2 (wTildeOdd G) = rank2 (walkMatrix G)))

def claim_16 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    inFamilyF G →
    (Even n → rank2Half ((walkMatrix G).transpose * wTilde1Even G) = (n + 1) / 2) ∧
    (Odd n → rank2Half ((walkMatrix G).transpose * wTilde1Odd G) = (n + 1) / 2 - 1)

def claim_17 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    inFamilyF G →
    ∀ (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ),
      inQGraph G Q → hasLevel Q l → ¬ (2 ∣ l)

def claim_18 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    rank2 (walkMatrix G) = (n + 1) / 2 →
    ∀ (d : Fin n → ℤ) (b : ℤ),
      isSNF (walkMatrix G) d → Squarefree b → isSNFType3 d b →
      (∀ x : Fin n → ZMod 2,
        Matrix.mulVec (matHalfMod2 ((walkMatrix G).transpose * w1 G)) x = 0 →
        Matrix.mulVec ((walkMatrix G).map (Int.castRingHom (ZMod 2))) x = 0) →
      ∀ (Q : Matrix (Fin n) (Fin n) ℚ) (l : ℕ),
        inQGraph G Q → hasLevel Q l → ¬ (2 ∣ l)

def claim_19 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isControllableGraph G →
    rank2 (walkMatrix G) = (n + 1) / 2 →
    ∀ (d : Fin n → ℤ) (b : ℤ),
      isSNF (walkMatrix G) d → Squarefree b → isSNFType3 d b →
      isDGS G

end Audit.A1681
