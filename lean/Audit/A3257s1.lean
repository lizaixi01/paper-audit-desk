import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s1

structure SymFuncData where
  Func : Type
  q : ℚ
  one : Func
  h : ℤ → Func → Func
  hperp : ℕ → Func → Func
  scale : ℕ → Func → Func

noncomputable def SymFuncData.cop (S : SymFuncData)
    [AddCommGroup S.Func] [Module ℚ S.Func]
    [TopologicalSpace S.Func] [T2Space S.Func]
    (m : ℤ) : S.Func → S.Func :=
  fun P => ∑' r : ℕ,
    (S.q ^ (-(r : ℤ))) • (S.h (m + r) (S.hperp r (S.scale r P)))

def claim_1 : Prop :=
  ∀ (S : SymFuncData)
    [AddCommGroup S.Func] [Module ℚ S.Func]
    [TopologicalSpace S.Func] [T2Space S.Func]
    (m n : ℤ) (P : S.Func),
    S.q • S.cop m (S.cop n P) - S.cop (m + 1) (S.cop (n - 1) P) =
      S.cop n (S.cop m P) - S.q • S.cop (n - 1) (S.cop (m + 1) P)

end Audit.A3257s1
