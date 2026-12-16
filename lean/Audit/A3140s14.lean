import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s14

noncomputable def hgIndex (m s i : ℕ) : ℕ := by
  classical
  exact
    let ell := (m - 1) / 2
    let j := (2 * i) % m
    let target := (m - j) % m
    if h : ∃ k, 1 ≤ k ∧ k ≤ ell ∧ ((k * s) % m = j ∨ (k * s) % m = target) then
      Nat.find h
    else
      0

noncomputable def hgU (p m s i : ℕ) : ZMod p :=
  if i = 0 then
    (((p + 1) / 2 : ℕ) : ZMod p)
  else if (hgIndex m s i) % 2 = 0 then
    1
  else
    -1

noncomputable def hgH (p m s : ℕ)
    (F : Type*) [CommRing F] [Algebra (ZMod p) F] (x : F) : ZMod p :=
  let ell := (m - 1) / 2
  Algebra.trace (ZMod p) F
    (∑ i ∈ Finset.range (ell + 1),
      algebraMap (ZMod p) F (hgU p m s i) *
        x ^ ((p ^ (2 * i) + 1) / 2))

noncomputable def codeWeight (p : ℕ) (D : Type*) (v : D → ZMod p) : ℕ :=
  Set.ncard {x : D | v x ≠ 0}

def claim_1 : Prop :=
  ∀ (p m s : ℕ) (hp : p.Prime) (hoddP : p % 2 = 1)
    (hm : 0 < m) (hoddM : m % 2 = 1)
    (hs : 1 ≤ s ∧ s ≤ m - 1) (hcop : Nat.Coprime s m)
    (F : Type*) [CommRing F] [Fintype F] [Algebra (ZMod p) F] [CharP F p]
    (hcard : Fintype.card F = p ^ m),
    let ell := (m - 1) / 2
    let Q : F → ZMod p := fun x => hgH p m s F (x ^ 2)
    let D_Q := {x : F // x ≠ 0 ∧ Q x = 0}
    let codeSet : Set (D_Q → ZMod p) :=
      Set.range fun b : F => fun x : D_Q =>
        Algebra.trace (ZMod p) F (b * (x : F))
    let codeModule : Submodule (ZMod p) (D_Q → ZMod p) :=
      Submodule.span (ZMod p) codeSet
    Set.ncard {x : F | x ≠ 0 ∧ Q x = 0} = p ^ (m - 1) - 1 ∧
    Module.rank (ZMod p) codeModule = (m : Cardinal) ∧
    Set.ncard {w : ℕ | ∃ v : D_Q → ZMod p, v ∈ codeSet ∧ v ≠ 0 ∧
      codeWeight p D_Q v = w} = 3 ∧
    Set.ncard {v : D_Q → ZMod p | v ∈ codeSet ∧ codeWeight p D_Q v = 0} = 1 ∧
    Set.ncard {v : D_Q → ZMod p | v ∈ codeSet ∧
      codeWeight p D_Q v = (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2))} =
      (p - 1) / 2 * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
    Set.ncard {v : D_Q → ZMod p | v ∈ codeSet ∧
      codeWeight p D_Q v = (p - 1) * p ^ (m - 2)} = p ^ (m - 1) - 1 ∧
    Set.ncard {v : D_Q → ZMod p | v ∈ codeSet ∧
      codeWeight p D_Q v = (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2))} =
      (p - 1) / 2 * (p ^ (m - 1) - p ^ ((m - 1) / 2))

end Audit.A3140s14
