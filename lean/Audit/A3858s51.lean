import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s51

def wtVec {m : ℕ} {α : Type*} [Field α] [DecidableEq α] (v : Fin m → α) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => v i ≠ 0)).card

def dotP {k : ℕ} {α : Type*} [Field α] (x y : Fin k → α) : α :=
  ∑ i : Fin k, x i * y i

def nzVec {k : ℕ} {α : Type*} [Field α] (x : Fin k → α) : Prop :=
  ∃ j : Fin k, x j ≠ 0

def rep {k n : ℕ} {α : Type*} [Field α] (c : Fin n → Fin k → α) (i : Fin n)
    (R : Finset (Fin n)) (g : Fin n → α) : Prop :=
  i ∉ R ∧ ∀ j : Fin k, c i j = ∑ j' ∈ R, g j' * c j' j

def locLe {k n : ℕ} {α : Type*} [Field α] (c : Fin n → Fin k → α) (i : Fin n)
    (r : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (g : Fin n → α), R.card = r ∧ rep c i R g

def locExact {k n : ℕ} {α : Type*} [Field α] (c : Fin n → Fin k → α) (i : Fin n)
    (r : ℕ) : Prop :=
  locLe c i r ∧
    ∀ (R : Finset (Fin n)) (g : Fin n → α), R.card < r → ¬ rep c i R g

def locGreater {k n : ℕ} {α : Type*} [Field α] (c : Fin n → Fin k → α) (i : Fin n)
    (r : ℕ) : Prop :=
  ∀ (R : Finset (Fin n)) (g : Fin n → α), R.card ≤ r → ¬ rep c i R g

def systematicAt {k n : ℕ} {α : Type*} [Field α] (c : Fin n → Fin k → α)
    (hkn : k ≤ n) : Prop :=
  ∀ m : Fin k, ∀ j : Fin k,
    c (Fin.castLE hkn m) j = if j = m then 1 else 0

def infoLoc {k n : ℕ} {α : Type*} [Field α] (c : Fin n → Fin k → α)
    (hkn : k ≤ n) (r : ℕ) : Prop :=
  ∀ m : Fin k, ∃ (R : Finset (Fin n)) (g : Fin n → α),
    R.card ≤ r ∧ rep c (Fin.castLE hkn m) R g

def hasDist {k n : ℕ} {α : Type*} [Field α] [DecidableEq α]
    (c : Fin n → Fin k → α) (d : ℕ) : Prop :=
  (∀ x : Fin k → α, nzVec x → d ≤ wtVec (fun i : Fin n => dotP x (c i))) ∧
    (∃ x : Fin k → α, nzVec x ∧ wtVec (fun i : Fin n => dotP x (c i)) = d)

def claim_1 : Prop :=
  ∀ (k n d r q : ℕ) (α : Type*) [Field α] [Fintype α] [DecidableEq α],
    Fintype.card α = q →
    IsPrimePow q →
    ∀ (hkn : k ≤ n) (c : Fin n → Fin k → α),
      r ∣ k →
      r < k →
      r < d + 3 →
      n = k + k / r + (d - 2) →
      systematicAt c hkn →
      infoLoc c hkn r →
      hasDist c d →
      ∃ (I C' C'' : Finset (Fin n)),
        I.card = k ∧
        C'.card = k / r ∧
        C''.card = d - 2 ∧
        (∀ i ∈ I, locExact c i r) ∧
        (∀ i ∈ C', locExact c i r) ∧
        (∀ j ∈ C'', locGreater c j r) ∧
        Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'' ∧
        I ∪ C' ∪ C'' = Finset.univ

end Audit.A3858s51
