import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9077

noncomputable def graphRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact sSup {x : ℝ | ∃ z : ℂ, (G.adjMatrix ℂ).charpoly.IsRoot z ∧ x = ‖z‖}

noncomputable def matRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℝ := by
  classical
  exact sSup {x : ℝ | ∃ z : ℂ, (A.map (Nat.cast : ℕ → ℂ)).charpoly.IsRoot z ∧ x = ‖z‖}

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℕ := by
  classical
  exact G.adjMatrix ℕ

def splitGraph (n q : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val < q ∨ j.val < q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def cliquePlusNull (n a : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val < a ∧ j.val < a
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def splitPlusNull (n a m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val < m ∧ j.val < m ∧ (i.val < a ∨ j.val < a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def rho0 (n : ℕ) : ℝ :=
  graphRadius (splitGraph n (n / 3)) + graphRadius (splitGraph n (n / 3))ᶜ

def inSStar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  3 ≤ n ∧
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
  (∀ i, A i i = 0) ∧
  (∀ i j : Fin n, i.val = 0 → j.val = 1 → A i j = 1 ∧ A j i = 1) ∧
  (∀ i j : Fin n, i.val + 2 = n → j.val + 1 = n → A i j = 0 ∧ A j i = 0) ∧
  (∀ i j h k : Fin n, A i j = 1 → h.val ≤ i.val → k.val ≤ j.val → h ≠ k → A h k = 1)

def inSSymStar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  inSStar A ∧ A.IsSymm

def revComp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i = j then 0 else 1 - A (Fin.rev j) (Fin.rev i)

def rowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n, A i j

def firstRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  if h : 0 < n then rowSum A ⟨0, h⟩ else 0

def prefixRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), rowSum A i

def paramC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i => i * (i - 1) < prefixRowSum A i)).sup id

def paramV {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  if h : paramC A < n then rowSum A ⟨paramC A, h⟩ else 0

def paramS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  prefixRowSum A (paramC A) - paramC A * (paramC A - 1)

noncomputable def phi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℝ :=
  let c : ℝ := (paramC A : ℝ)
  let v : ℝ := (paramV A : ℝ)
  let s : ℝ := (paramS A : ℝ)
  ((v - 1) + Real.sqrt ((2 * c - v - 1) ^ 2 + 4 * s)) / 2

def paramE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℝ :=
  (2 * (paramC A : ℝ) - (paramV A : ℝ) - 1) ^ 2 + 4 * (paramS A : ℝ)

def paramF {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℝ :=
  paramE (revComp A)

def polyG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (x : ℝ) : ℝ :=
  let u : ℝ := 2 * x - (paramV A : ℝ) - (paramV (revComp A) : ℝ) + 2
  u ^ 2 * (u ^ 2 - 2 * (paramE A + paramF A)) + (paramE A - paramF A) ^ 2

/-- Lemma 3.1 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    let c := paramC A
    let v := paramV A
    let s := paramS A
    let r₁ := firstRowSum A
    (matRadius A ≤ phi A ∧
      (inSSymStar A →
        (matRadius A = phi A ↔
          A = adjMat (cliquePlusNull n (r₁ + 1)) ∨
          ∃ t : ℕ, 2 ≤ t ∧ t ≤ c + 1 ∧ A = adjMat (splitPlusNull n (t - 1) (r₁ + 1))))) ∧
    (v ≤ c ∧ 0 < s ∧ s ≤ 2 * c - v) ∧
    ((c : ℝ) - 1 < phi A ∧ phi A ≤ (c : ℝ) ∧ (phi A = (c : ℝ) ↔ s + v = 2 * c))

/-- Proposition 3.2 (stated literally as printed in the paper). -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (A A₁ : Matrix (Fin n) (Fin n) ℕ),
    inSSymStar A → inSStar A₁ →
    paramC A₁ = paramC A → paramV A < paramV A₁ → paramS A ≤ paramS A₁ →
      matRadius A < matRadius A₁

/-- Lemma 3.3 -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSSymStar A →
    n ≤ paramC A + paramC (revComp A) →
    paramV (revComp A) < min (2 * paramC (revComp A) - paramS (revComp A)) (n - paramC A - 1) →
      ∃ A₁ : Matrix (Fin n) (Fin n) ℕ, inSStar A₁ ∧
        paramC A₁ = paramC A ∧
        paramV A₁ = paramV A ∧
        paramS A₁ = paramS A ∧
        paramC (revComp A₁) = paramC (revComp A) ∧
        paramV (revComp A₁) =
          min (2 * paramC (revComp A₁) - paramS (revComp A₁)) (n - paramC A₁ - 1) ∧
        paramS (revComp A) ≤ paramS (revComp A₁) ∧
        phi A = phi A₁ ∧
        phi (revComp A) < phi (revComp A₁)

/-- Lemma 3.4 -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (v' : ℕ), inSStar A →
    n - paramC (revComp A) ≤ v' →
    v' < paramV A →
    paramV (revComp A) = n - paramC A - 1 →
      ∃ A₂ : Matrix (Fin n) (Fin n) ℕ, inSStar A₂ ∧
        paramC A₂ = paramC A ∧
        paramV A₂ = v' ∧
        paramS A₂ + paramV A₂ = paramS A + paramV A ∧
        paramC (revComp A₂) = paramC (revComp A) ∧
        paramV (revComp A₂) = paramV (revComp A) ∧
        paramS (revComp A₂) = paramS (revComp A) ∧
        phi A ≤ phi A₂ ∧
        phi (revComp A) = phi (revComp A₂) ∧
        (phi A = phi A₂ ↔ paramV A + paramS A = 2 * paramC A)

/-- Lemma 3.5 -/
def claim_5 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    n - paramC (revComp A) < paramV A →
    paramV (revComp A) = 2 * paramC (revComp A) - paramS (revComp A) →
      ∃ A₂ : Matrix (Fin n) (Fin n) ℕ, inSStar A₂ ∧
        paramC A₂ = paramC A ∧
        paramV A₂ = max (2 * paramC A₂ - paramS A₂) (n - paramC (revComp A)) ∧
        paramS A + paramV A ≤ paramS A₂ + paramV A₂ ∧
        paramC (revComp A₂) = paramC (revComp A) ∧
        paramV (revComp A₂) = paramV (revComp A) ∧
        paramS (revComp A₂) = paramS (revComp A) ∧
        phi A ≤ phi A₂ ∧
        phi (revComp A) ≤ phi (revComp A₂)

/-- Lemma 4.1 -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let A := adjMat G
    inSSymStar A →
    matRadius A + matRadius (revComp A) = phi A + phi (revComp A) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ n - 2 ∧
        (Nonempty (G ≃g splitGraph n q) ∨ Nonempty (Gᶜ ≃g splitGraph n q)) ∧
        ({paramC (revComp A), paramC A} : Set ℕ) =
          {n - q - 1,
            Nat.ceil ((((q : ℝ) - 1) +
              Real.sqrt (((q : ℝ) - 1) ^ 2 + 4 * (q : ℝ) * ((n : ℝ) - (q : ℝ)))) / 2)}

/-- Proposition 4.3 -/
def claim_7 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let k_n : ℝ := if n % 3 = 2 then 0 else 1
    let formula : ℝ :=
      (2 * (n : ℝ) - 3 - ((n / 3 : ℕ) : ℝ) +
        Real.sqrt (((2 * (n : ℝ) - 1) / 3 + ((n / 3 : ℕ) : ℝ)) ^ 2 + 8 * k_n / 9)) / 2
    (∀ q : ℕ, (q = n / 3 ∨ (n % 3 = 2 ∧ q = (n + 2) / 3)) →
      rho0 n = graphRadius (splitGraph n q) + graphRadius (splitGraph n q)ᶜ) ∧
    rho0 n = formula ∧
    (4 * (n : ℝ) - 5) / 3 ≤ formula

/-- Lemma 5.1 -/
def claim_8 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    n ≤ paramC A + paramC (revComp A) →
      let c : ℝ := (paramC A : ℝ)
      let v : ℝ := (paramV A : ℝ)
      let s : ℝ := (paramS A : ℝ)
      let cb : ℝ := (paramC (revComp A) : ℝ)
      let sb : ℝ := (paramS (revComp A) : ℝ)
      let rhs : ℝ :=
        -(3 : ℝ) / 4 * (c + cb) ^ 2 + ((n : ℝ) + 1) * (c + cb) -
          (1 : ℝ) / 4 * (c - cb) ^ 2 - v - cb
      s + sb ≤ rhs ∧
      (paramV (revComp A) = n - paramC A - 1 → s + sb = rhs) ∧
      c + cb < 4 * (n : ℝ) / 3 + 1 / 3

/-- Corollary 5.3 -/
def claim_9 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    rho0 n ≤ (paramC A : ℝ) + (paramC (revComp A) : ℝ) →
      n ≤ paramC A + paramC (revComp A) ∧
      (paramC A + paramC (revComp A) = 4 * n / 3 ∨
       paramC A + paramC (revComp A) = 4 * n / 3 - 1)

/-- Proposition 5.4 -/
def claim_10 : Prop :=
  ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSSymStar A →
    rho0 n ≤ matRadius A + matRadius (revComp A) →
    n - paramC (revComp A) ≤ paramV A →
    n = 3 * k + 2 →
    paramC A + paramC (revComp A) = 4 * k + 1 →
      A = adjMat (cliquePlusNull n (2 * k + 2)) ∨
      A = adjMat (cliquePlusNull n (2 * k + 1))

/-- Proposition 6.1 -/
def claim_11 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    (∀ k : ℕ, ¬ (n = 3 * k + 2 ∧ paramC A + paramC (revComp A) = 4 * k + 1)) →
    2 * paramC (revComp A) - paramS (revComp A) < n - paramC A - 1 →
    paramV (revComp A) = 2 * paramC (revComp A) - paramS (revComp A) →
      phi A + phi (revComp A) < rho0 n

/-- Lemma 6.2 -/
def claim_12 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    polyG A (phi A + phi (revComp A)) = 0

/-- Lemma 6.3 -/
def claim_13 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    (4 * (n : ℝ) - 5) / 3 ≤ (paramC A : ℝ) + (paramC (revComp A) : ℝ) →
    paramV A = n - paramC (revComp A) →
    paramV (revComp A) = n - paramC A - 1 →
      let c : ℝ := (paramC A : ℝ)
      let cb : ℝ := (paramC (revComp A) : ℝ)
      let v : ℝ := (paramV A : ℝ)
      let vb : ℝ := (paramV (revComp A) : ℝ)
      paramE A + paramF A =
        (3 : ℝ) / 2 * (c + cb) ^ 2 - (2 * (n : ℝ) - 1) * (c + cb) +
          2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1 - (1 : ℝ) / 2 * (c - cb) ^ 2 - (c - cb) ∧
      ∀ x : ℝ, (4 * (n : ℝ) - 5) / 3 ≤ x →
        0 < (2 * x - v - vb + 2) ^ 2 - (paramE A + paramF A)

/-- Proposition 6.4 -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    (4 * (n : ℝ) - 5) / 3 ≤ (paramC A : ℝ) + (paramC (revComp A) : ℝ) →
    paramV A = n - paramC (revComp A) →
    paramV (revComp A) = n - paramC A - 1 →
      StrictMonoOn (polyG A) (Set.Ici ((4 * (n : ℝ) - 5) / 3))

/-- Proposition 6.5 -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), inSStar A →
    rho0 n ≤ matRadius A + matRadius (revComp A) →
    paramV A = n - paramC (revComp A) →
    paramV (revComp A) = n - paramC A - 1 →
    (∀ k : ℕ, ¬ (n = 3 * k + 2 ∧ paramC A + paramC (revComp A) = 4 * k + 1)) →
    (∀ k : ℕ, ¬ (n = 3 * k + 2 ∧ paramC A = 2 * k + 1 ∧ paramC (revComp A) = 2 * k + 1)) →
      0 ≤ polyG A (rho0 n) ∧
      (polyG A (rho0 n) = 0 ↔
        ∃ k : ℕ,
          (n = 3 * k ∧ paramC A = 2 * k - 1 ∧ paramC (revComp A) = 2 * k) ∨
          (n = 3 * k + 1 ∧ paramC A = 2 * k ∧ paramC (revComp A) = 2 * k))

end Audit.A9077
