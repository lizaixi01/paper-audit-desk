import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s17

def KnnColor {n : ℕ} (S : Fin n → Fin n → Fin n) (e : Fin n × Fin n) : Fin n :=
  S e.1 e.2

def IsMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧
  (∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f)

def IsRainbow {n : ℕ} (S : Fin n → Fin n → Fin n)
    (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, KnnColor S e = KnnColor S f → e = f

def IsRainbowMatching {n : ℕ} (S : Fin n → Fin n → Fin n)
    (M : Finset (Fin n × Fin n)) : Prop :=
  IsMatching M ∧ IsRainbow S M

def IsTransversal {n : ℕ} (S : Fin n → Fin n → Fin n)
    (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ T, ∀ f ∈ T, e.1 = f.1 → e = f) ∧
  (∀ e ∈ T, ∀ f ∈ T, e.2 = f.2 → e = f) ∧
  (∀ e ∈ T, ∀ f ∈ T, S e.1 e.2 = S f.1 f.2 → e = f)

def claim_1 : Prop :=
  ∀ (n : ℕ) (S : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n)),
    IsTransversal S T ↔ IsRainbowMatching S T

end Audit.A2924s17
