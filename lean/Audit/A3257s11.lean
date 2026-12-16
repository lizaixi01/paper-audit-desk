import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s11

def compositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
      (Finset.Icc 1 (n + 1)).attach.biUnion fun ⟨k, hk⟩ =>
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlt : n + 1 - k < n + 1 := by omega
        (compositions (n + 1 - k)).image (k :: ·)
termination_by n => n

def compDes (α : List ℕ) : Finset ℕ :=
  (Finset.range (α.length - 1)).image fun k => (α.take (k + 1)).sum

def dpArm (β : List ℕ) : List ℕ :=
  β.flatMap List.range

def doff (α arm : List ℕ) : ℕ :=
  (Finset.range α.length).sum fun k =>
    let lo := (α.take k).sum
    let hi := lo + (α[k]?.getD 0)
    let rk := ((Finset.Ico lo hi).filter fun i => arm[i]? = some 0).card
    (α.length - 1 - k) * rk

def zFactor (μ : ℕ+ →₀ ℕ) : ℕ :=
  μ.support.prod fun i => Nat.factorial (μ i) * (i : ℕ) ^ (μ i)

noncomputable def weightedDeg (P : MvPolynomial ℕ+ (RatFunc ℚ)) : ℕ :=
  P.support.sup fun μ => μ.sum fun k c => (k : ℕ) * c

noncomputable def elemSym : ℕ → MvPolynomial ℕ+ (RatFunc ℚ)
  | 0 => 1
  | m + 1 =>
      (((m + 1 : ℕ) : RatFunc ℚ)⁻¹) •
        (Finset.Icc 1 (m + 1)).attach.sum fun ⟨k, hk⟩ =>
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hlt : m + 1 - k < m + 1 := by omega
          ((-1 : RatFunc ℚ) ^ (k - 1)) •
            (MvPolynomial.X ⟨k, hk1⟩ * elemSym (m + 1 - k))
termination_by m => m

noncomputable def homSym : ℕ → MvPolynomial ℕ+ (RatFunc ℚ)
  | 0 => 1
  | m + 1 =>
      (((m + 1 : ℕ) : RatFunc ℚ)⁻¹) •
        (Finset.Icc 1 (m + 1)).attach.sum fun ⟨k, hk⟩ =>
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hlt : m + 1 - k < m + 1 := by omega
          MvPolynomial.X ⟨k, hk1⟩ * homSym (m + 1 - k)
termination_by m => m

noncomputable def homSymOneMinusQ (r : ℕ) : MvPolynomial ℕ+ (RatFunc ℚ) :=
  MvPolynomial.aeval
    (fun k : ℕ+ => (1 - (RatFunc.X : RatFunc ℚ) ^ (k : ℕ)) • MvPolynomial.X k)
    (homSym r)

noncomputable def perp (f g : MvPolynomial ℕ+ (RatFunc ℚ)) :
    MvPolynomial ℕ+ (RatFunc ℚ) :=
  f.support.sum fun ν =>
    g.support.sum fun μ =>
      if ν ≤ μ then
        MvPolynomial.monomial (μ - ν)
          (f.coeff ν * g.coeff μ *
            ((zFactor μ : RatFunc ℚ) / (zFactor (μ - ν) : RatFunc ℚ)))
      else 0

noncomputable def Bop (m : ℕ) (P : MvPolynomial ℕ+ (RatFunc ℚ)) :
    MvPolynomial ℕ+ (RatFunc ℚ) :=
  (Finset.range (weightedDeg P + 1)).sum fun r =>
    ((-1 : RatFunc ℚ) ^ r) • (elemSym (m + r) * perp (homSymOneMinusQ r) P)

noncomputable def Cop (m : ℕ) (P : MvPolynomial ℕ+ (RatFunc ℚ)) :
    MvPolynomial ℕ+ (RatFunc ℚ) :=
  let q : RatFunc ℚ := RatFunc.X
  ((-1 / q) ^ ((m : ℤ) - 1)) •
    (Finset.range (weightedDeg P + 1)).sum fun r =>
      (q ^ (-(r : ℤ))) • (homSym (m + r) * perp (homSymOneMinusQ r) P)

noncomputable def BPoly (α : List ℕ) : MvPolynomial ℕ+ (RatFunc ℚ) :=
  α.foldl (fun acc m => Bop m acc) 1

noncomputable def CPoly (α : List ℕ) : MvPolynomial ℕ+ (RatFunc ℚ) :=
  α.foldr Cop 1

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : List ℕ),
    (∀ a ∈ α, 0 < a) → α.sum = n →
    CPoly α =
      ((compositions n).filter fun β => compDes α ⊆ compDes β).sum fun β =>
        let q : RatFunc ℚ := RatFunc.X
        ((-q) ^ ((α.length : ℤ) - (β.length : ℤ)) *
          q ^ (-(doff α.reverse (dpArm β.reverse) : ℤ))) • BPoly β

end Audit.A3257s11
