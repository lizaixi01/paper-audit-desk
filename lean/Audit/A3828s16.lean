import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s16

open scoped BigOperators
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
def shift (d : ℕ) : Mat d := fun a b => if a.val=(b.val+d-1)%d then 1 else 0
noncomputable def phase (d : ℕ) : Mat d :=
  fun a b => if a=b then Complex.exp ((2:ℂ)*Real.pi*Complex.I*(a.val:ℂ)/(d:ℂ)) else 0
noncomputable def weyl (d : ℕ) (j k : Fin d) : Mat d :=
  shift d^(j.val+1)*phase d^(k.val+1)
noncomputable def entangled (d : ℕ) : Matrix (Fin d×Fin d) (Fin d×Fin d) ℂ :=
  fun a b => if a.1=a.2 ∧ b.1=b.2 then (d:ℂ)⁻¹ else 0
noncomputable def rho (d : ℕ) : Mat d := Matrix.diagonal fun _ => (d:ℂ)⁻¹
def tensor {I J K L : Type} (A : Matrix I J ℂ) (B : Matrix K L ℂ) : Matrix (I×K) (J×L) ℂ :=
  fun a b => A a.1 b.1*B a.2 b.2
noncomputable def localAction (d : ℕ) (U : Mat d) (X : Matrix (Fin d×Fin d) (Fin d×Fin d) ℂ) :=
  let A := tensor U (1 : Mat d)
  A*X*A.conjTranspose
def applyChannel {d e m : ℕ} (K : Fin m → Matrix (Fin e) (Fin d) ℂ) (X : Mat d) : Mat e :=
  ∑ j,K j*X*(K j).conjTranspose
def tensorChannel {d e m : ℕ} (K : Fin m → Matrix (Fin e) (Fin d) ℂ)
    (X : Matrix (Fin d×Fin d) (Fin d×Fin d) ℂ) : Matrix (Fin e×Fin d) (Fin e×Fin d) ℂ :=
  ∑ j,tensor (K j) (1 : Mat d)*X*(tensor (K j) (1 : Mat d)).conjTranspose
def claim_1 : Prop :=
  ∀ d e m : ℕ,∀ K : Fin m → Matrix (Fin e) (Fin d) ℂ,
    (∑ j,(K j).conjTranspose*K j)=1 → 0<d →
      (∑ j : Fin d,∑ k : Fin d,tensorChannel K (localAction d (weyl d j k) (entangled d)))=
        tensor (applyChannel K (rho d)) (rho d)

end Audit.A3828s16
