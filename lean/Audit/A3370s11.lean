import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s11

open scoped BigOperators Classical
noncomputable def support {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : Finset (ZMod N) :=
  Finset.univ.filter (fun t => f t≠0)
noncomputable def transform (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ t,f t*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k.val:ℂ)*(t.val:ℂ)/(N:ℂ))
noncomputable def unitSign {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  if f t=0 then 0 else f t/(‖f t‖:ℂ)
noncomputable def oneNorm {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ := ∑ t,‖f t‖
def unique (N : ℕ) [NeZero N] (Omega : Finset (ZMod N)) (f : ZMod N → ℂ) : Prop :=
  ∀ g : ZMod N → ℂ,(∀ k∈Omega,transform N g k=transform N f k) →
    oneNorm f≤oneNorm g ∧ (oneNorm g=oneNorm f → g=f)
def certificate (N : ℕ) [NeZero N] (Omega : Finset (ZMod N)) (f : ZMod N → ℂ) : Prop :=
  ∃ P : ZMod N → ℂ,(∀ k,k∉Omega → transform N P k=0) ∧
    (∀ t∈support f,P t=unitSign f t) ∧ (∀ t,t∉support f → ‖P t‖<1)
noncomputable def restriction (N : ℕ) [NeZero N] (T Omega : Finset (ZMod N)) (f : T → ℂ) : Omega → ℂ :=
  fun k => transform N (fun t => if h:t∈T then f ⟨t,h⟩ else 0) k
def claim_1 : Prop :=
  ∀ (N : ℕ) [NeZero N],1≤N → ∀ (Omega : Finset (ZMod N)) (f : ZMod N → ℂ),
    (certificate N Omega f → Function.Injective (restriction N (support f) Omega) → unique N Omega f) ∧
    (unique N Omega f → certificate N Omega f)

end Audit.A3370s11
