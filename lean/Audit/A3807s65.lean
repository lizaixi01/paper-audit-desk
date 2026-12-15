import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s65

def GF4 := ZMod 2 × ZMod 2

def gf4_mul (x y : GF4) : GF4 :=
  (x.1 * y.1 + x.2 * y.2,
   x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def gf4_conj (x : GF4) : GF4 :=
  (x.1 + x.2, x.2)

def gf4_trace (x : GF4) : GF4 :=
  (x.1 + (gf4_conj x).1, 0)

def gf4_omega : GF4 :=
  (0, 1)

def gf4_omega_squared : GF4 :=
  gf4_mul gf4_omega gf4_omega

def gf4Vector_add {n : ℕ} (x y : Fin n → GF4) : Fin n → GF4 :=
  fun i =>
    ((x i).1 + (y i).1,
     (x i).2 + (y i).2)

def gf4Vector_mul {n : ℕ} (x y : Fin n → GF4) : Fin n → GF4 :=
  fun i => gf4_mul (x i) (y i)

def gf4_trace_vector {n : ℕ} (x : Fin n → GF4) : Fin n → GF4 :=
  fun i => gf4_trace (x i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (u : Fin n → GF4),
    gf4Vector_add
      (gf4Vector_mul (fun _ => gf4_omega)
        (gf4_trace_vector
          (gf4Vector_mul (fun _ => gf4_omega) u)))
      (gf4Vector_mul (fun _ => gf4_omega_squared)
        (gf4_trace_vector
          (gf4Vector_mul (fun _ => gf4_omega) u))) = u

end Audit.A3807s65
