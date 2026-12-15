import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s2

noncomputable def baxterShift (d : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.comp (Polynomial.X + Polynomial.C d)

noncomputable def baxterEqLHS (ℏ : ℂ) (L : ℕ) (Q : Polynomial ℂ) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C (ℏ / 2)) ^ L * baxterShift (-ℏ) Q +
    (Polynomial.X - Polynomial.C (ℏ / 2)) ^ L * baxterShift ℏ Q

noncomputable def baxterRemainderArg (ℏ : ℂ) (L : ℕ) (Q : Polynomial ℂ) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C ℏ) ^ L * baxterShift (-(ℏ / 2)) Q +
    (Polynomial.X - Polynomial.C ℏ) ^ L * baxterShift (ℏ / 2) Q

noncomputable def claim_1 : Prop :=
  ∀ (L M : ℕ) (ℏ : ℂ) (Q : Polynomial ℂ),
    Q.Monic → Q.natDegree = M →
      ((∃ (c : ℂ) (T : Polynomial ℂ), c ≠ 0 ∧
          baxterEqLHS ℏ L Q = Polynomial.C c * (T * Q)) ↔
        baxterRemainderArg ℏ L Q % Q = 0)

end Audit.A3559s2
