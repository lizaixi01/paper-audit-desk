import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s51

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]

def wtVec (n : ℕ) (x : Fin n → Fq) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

def encodeWith {n k : ℕ} (c : Fin n → Fin k → Fq) (x : Fin k → Fq) : Fin n → Fq :=
  fun i => ∑ j, c i j * x j

noncomputable def codeDist {n k : ℕ} (c : Fin n → Fin k → Fq) : ℕ :=
  sInf {w | ∃ x : Fin k → Fq, x ≠ 0 ∧ wtVec n (encodeWith c x) = w}

noncomputable def locAt {n k : ℕ} (c : Fin n → Fin k → Fq) (i : Fin n) : ℕ :=
  sInf {r | ∃ R : Finset (Fin n), R.card = r ∧
    ∃ lam : Fin n → Fq, c i = ∑ j ∈ R, lam j • c j}

def isSystematic {n k : ℕ} (c : Fin n → Fin k → Fq) : Prop :=
  ∃ s : Fin k → Fin n, ∀ j j', c (s j) j' = if j' = j then 1 else 0

def hasInfoLocality {n k : ℕ} (c : Fin n → Fin k → Fq) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧
    LinearIndependent Fq (fun i : {x // x ∈ I} => c i) ∧
    ∀ i ∈ I, locAt c i ≤ r

def claim_1 : Prop :=
  ∀ (n k d r : ℕ) (c : Fin n → Fin k → Fq),
    r < d + 3 →
    r ∣ k →
    n = k + k / r + d - 2 →
    isSystematic c →
    codeDist c = d →
    hasInfoLocality c r →
    ∃ I C' C'' : Finset (Fin n),
      I ∪ C' ∪ C'' = Finset.univ ∧
      I ∩ C' = ∅ ∧ I ∩ C'' = ∅ ∧ C' ∩ C'' = ∅ ∧
      (∀ i ∈ I ∪ C', locAt c i = r) ∧
      (∀ i ∈ C'', r < locAt c i)

end Audit.A3713s51
