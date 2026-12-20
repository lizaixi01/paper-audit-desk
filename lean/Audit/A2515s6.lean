import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s6

open Finset

noncomputable def he (u : ℂ) (n : ℕ) : ℂ := iteratedDeriv n (fun t : ℂ => (1-u)/(Complex.exp t-u)) 0
noncomputable def coeffProduct (u : ℂ) : ℕ → ℕ → ℂ
  | 0,n => if n=0 then 1 else 0
  | N+1,n => ∑ i ∈ range (n+1), he u i/(i.factorial:ℂ)*coeffProduct u N (n-i)
noncomputable def higher (u x : ℂ) (N n : ℕ) : ℂ :=
  (n.factorial:ℂ) * ∑ i ∈ range (n+1), coeffProduct u N i * (x^(n-i)/(Nat.factorial (n-i):ℂ))
noncomputable def reciprocalComps : ℕ → ℕ → ℂ
  | 0,n => if n=0 then 1 else 0
  | k+1,n => ∑ j ∈ range n, reciprocalComps k (n-(j+1))/((j:ℂ)+1)
def claim_1 : Prop := ∀ (u x : ℂ) (N n : ℕ), u ≠ 1 → u ≠ 0 → 1 ≤ N →
  higher u x N n = (N:ℂ)*((1-u)/u)^(N-1) *
    ∑ k ∈ range N, reciprocalComps (k+1) N / ((k+1).factorial : ℂ) *
      ∑ m ∈ range (n+1), (n.choose m : ℂ)*he u (m+k)*x^(n-m)

end Audit.A2515s6
