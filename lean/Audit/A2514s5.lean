import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s5

open scoped BigOperators
open Finset
noncomputable def first (m : ℕ) : ℝ :=
  (∑ k∈range m,(-1:ℝ)^k*(Nat.choose (2*m) k:ℝ)*((m:ℝ)-k)^(2*m-1))+
  2*∑ k∈Ico 1 m,(-1:ℝ)^k*∑ j∈range (m-k),(-1:ℝ)^j*(Nat.choose (2*m) j:ℝ)*((m:ℝ)-k-j)^(2*m-1)
noncomputable def second (m : ℕ) : ℝ :=
  ∑ i∈range (2*m),let j := i+1
    (-1:ℝ)^j/2^j*(1/(j:ℝ)-1/((m:ℝ)+1))*(Nat.choose (2*m+1) j:ℝ)*
    ∑ q∈range (j+1),(Nat.choose j q:ℝ)*(2*(q:ℝ)-j)^(2*m)
noncomputable def B (m : ℕ) : ℝ := iteratedDeriv (2*m) (fun z : ℝ => if z=0 then 1 else z/(Real.exp z-1)) 0
noncomputable def Z (m : ℕ) : ℝ := ∑' k : ℕ,(1:ℝ)/((k:ℝ)+1)^(2*m)
noncomputable def G (m : ℕ) : ℝ := iteratedDeriv (2*m) (fun z : ℝ => 2*z/(Real.exp z+1)) 0
noncomputable def E (m : ℕ) : ℝ := iteratedDeriv (2*m-1) (fun z : ℝ => 2/(Real.exp z+1)) 0
noncomputable def bn (m : ℕ) : ℝ := ((2:ℝ)^(2*m)-1)/(2*m)*B m
noncomputable def zn (m : ℕ) : ℝ := (-1:ℝ)^m*((2*m).factorial:ℝ)*(2^(2*m)-1)/((2*Real.pi)^(2*m)*m)*Z m
noncomputable def gn (m : ℕ) : ℝ := G m/m
noncomputable def recSum (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k∈Icc 1 m,(Nat.choose (2*m) (2*k-1):ℝ)*f k*f (m-k+1)
def claim_1 : Prop :=
  ∀ m : ℕ,1 ≤ m →
    B m=(-1:ℝ)^(m-1)*m/(2^(2*m-1)*(2^(2*m)-1))*first m ∧
    B m= -(m:ℝ)/(2^(2*m-1)*(2^(2*m)-1))*second m ∧
    bn (m+1)= -recSum bn m ∧
    Z m=Real.pi^(2*m)*m/(((2*m).factorial:ℝ)*(2^(2*m)-1))*first m ∧
    Z m=(-1:ℝ)^m*Real.pi^(2*m)*m/(((2*m).factorial:ℝ)*(2^(2*m)-1))*second m ∧
    zn (m+1)=recSum zn m ∧
    G m=(-1:ℝ)^m*m/2^(2*(m-1))*first m ∧
    G m=2*(m:ℝ)/2^(2*m-1)*second m ∧
    gn (m+1)=1/4*recSum gn m ∧
    E m=(-1:ℝ)^m/2^(2*m-1)*first m ∧
    E m=1/2^(2*m-1)*second m ∧
    E (m+1)=1/2*recSum E m

end Audit.A2514s5
