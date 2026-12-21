import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9136

def emgrsWord {F : Type} [Field F] [Fintype F] (q k : ℕ) (hk : 0 < k)
    (alpha : Fin (q - 1) → {x : F // x ≠ 0}) (v : Fin (q + 1) → F)
    (eta : F) (c : Fin k → F) : Fin (q + 1) → F :=
  fun j =>
    if hj : j.val < q - 1 then
      v j * ∑ i : Fin k, c i * (alpha ⟨j.val, hj⟩).val ^ i.val
    else if hj : j.val = q - 1 then
      v j * (c ⟨0, hk⟩ + eta * c ⟨k - 1, by omega⟩)
    else
      v j * c ⟨k - 1, by omega⟩

noncomputable def emgrsCode {F : Type} [Field F] [Fintype F] (q k : ℕ) (hk : 0 < k)
    (alpha : Fin (q - 1) → {x : F // x ≠ 0}) (v : Fin (q + 1) → F)
    (eta : F) : Finset (Fin (q + 1) → F) := by
  classical
  exact Finset.univ.image (emgrsWord q k hk alpha v eta)

noncomputable def emgrsWeight (q : ℕ) {F : Type} [Field F] [Fintype F]
    (w : Fin (q + 1) → F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin (q + 1) => w j ≠ 0)).card

def emgrsIsNMDS {F : Type} [Field F] [Fintype F] (q k : ℕ) (hk : 0 < k)
    (alpha : Fin (q - 1) → {x : F // x ≠ 0}) (v : Fin (q + 1) → F)
    (eta : F) : Prop :=
  (∀ w ∈ emgrsCode q k hk alpha v eta, w ≠ 0 → q + 1 - k ≤ emgrsWeight q w) ∧
  (∃ w ∈ emgrsCode q k hk alpha v eta, w ≠ 0 ∧ emgrsWeight q w = q + 1 - k)

noncomputable def emgrsWeightFormula (q k t : ℕ) : ℤ :=
  ∑ r ∈ Nat.divisors (Nat.gcd (q - 1) (k - 1)),
    ((-1 : ℤ) ^ (k - 1 + (k - 1) / r) *
      (Nat.choose ((q - 1) / r) ((k - 1) / r) : ℤ) *
      ∑ d ∈ (Nat.divisors r).filter (fun d : ℕ =>
        (d : ℤ) ∣ (t : ℤ) - ((k * (q - 1) : ℤ) / 2)),
        (UniqueFactorizationMonoid.moebius (r / d) : ℤ) * (d : ℤ))

def claim_1 : Prop :=
  ∀ (q k t : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → 2 ≤ k → k ≤ q → 1 ≤ t → t ≤ q - 1 →
    ∀ hk : 0 < k,
      ∀ (omega : F) (alpha : Fin (q - 1) → {x : F // x ≠ 0})
        (v : Fin (q + 1) → F),
        (∀ x : F, x ≠ 0 → ∃ m : ℕ, omega ^ m = x) →
        Function.Bijective alpha → (∀ j, v j ≠ 0) →
        ∀ eta : F, eta = omega ^ t → emgrsIsNMDS q k hk alpha v eta →
          (((emgrsCode q k hk alpha v eta).filter
            (fun w => emgrsWeight q w = q - k)).card : ℤ) =
              emgrsWeightFormula q k t

end Audit.A9136
