import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s9

def cfs_deg (V : Type*) [Fintype V] (D : V → ℤ) : ℤ := ∑ v, D v

def cfs_lapFun (V : Type*) [Fintype V] (w : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ u, (w v u : ℤ) * (f v - f u)

def cfs_linEquiv (V : Type*) [Fintype V] (w : V → V → ℕ) (D E : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v, D v - E v = cfs_lapFun V w f v

def cfs_outdeg (V : Type*) [Fintype V] [DecidableEq V] (w : V → V → ℕ)
    (A : Finset V) (v : V) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u => u ∉ A), w v u

def cfs_qReduced (V : Type*) [Fintype V] [DecidableEq V] (w : V → V → ℕ)
    (q : V) (D : V → ℤ) : Prop :=
  (∀ v, v ≠ q → 0 ≤ D v) ∧
  (∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) →
    ∃ v ∈ A, D v < (cfs_outdeg V w A v : ℤ))

def cfs_linSys (V : Type*) [Fintype V] [DecidableEq V] (w : V → V → ℕ)
    (q : V) (D E : V → ℤ) : Prop :=
  cfs_linEquiv V w E D ∧ ∀ v, v ≠ q → 0 ≤ E v

noncomputable def cfs_lapMatrix (V : Type*) [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) : Matrix V V ℚ :=
  fun i j => if i = j then ∑ k, (w i k : ℚ) else -(w i j : ℚ)

noncomputable def cfs_pinv (V : Type*) [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) : Matrix V V ℚ :=
  let J : Matrix V V ℚ := fun _ _ => 1
  let c : ℚ := 1 / (Fintype.card V : ℚ)
  (cfs_lapMatrix V w + c • J)⁻¹ - c • J

noncomputable def cfs_energyPairing (V : Type*) [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (d₁ d₂ : V → ℤ) : ℚ :=
  ∑ i, ∑ j, (d₁ i : ℚ) * cfs_pinv V w i j * (d₂ j : ℚ)

noncomputable def cfs_energyq (V : Type*) [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (q : V) (D : V → ℤ) : ℚ :=
  cfs_energyPairing V w
    (fun v => D v - if v = q then cfs_deg V D else 0)
    (fun v => D v - if v = q then cfs_deg V D else 0)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (w : V → V → ℕ),
    (∀ u v, w u v = w v u) →
    (∀ v, w v v = 0) →
    (∀ u v, Relation.ReflTransGen (fun a b => w a b ≠ 0) u v) →
    ∀ (q : V) (D : V → ℤ),
      cfs_qReduced V w q D ↔
        (cfs_linSys V w q D D ∧
          ∀ E : V → ℤ, cfs_linSys V w q D E → E ≠ D →
            cfs_energyq V w q D < cfs_energyq V w q E)

end Audit.A3560s9
