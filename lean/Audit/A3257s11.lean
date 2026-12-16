import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s11

abbrev PSym := MvPolynomial ℕ (RatFunc ℚ)

noncomputable def qv : RatFunc ℚ := RatFunc.X

noncomputable def hSymm (k : ℕ) : PSym :=
  ∑ b ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (k + 1))).filter
      (fun b => ∑ i, (i.val + 1) * b i = k),
    MvPolynomial.C (((∏ i, ((i.val + 1 : RatFunc ℚ) ^ (b i) *
      (Nat.factorial (b i) : RatFunc ℚ)))⁻¹)) *
      ∏ i, (MvPolynomial.X i.val) ^ (b i)

noncomputable def eSymm (k : ℕ) : PSym :=
  ∑ b ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (k + 1))).filter
      (fun b => ∑ i, (i.val + 1) * b i = k),
    MvPolynomial.C (((-1 : RatFunc ℚ) ^ (k - ∑ i, b i)) *
      ((∏ i, ((i.val + 1 : RatFunc ℚ) ^ (b i) *
      (Nat.factorial (b i) : RatFunc ℚ)))⁻¹)) *
      ∏ i, (MvPolynomial.X i.val) ^ (b i)

def wdegMono (b : ℕ →₀ ℕ) : ℕ :=
  ∑ i ∈ b.support, (i + 1) * b i

noncomputable def wdeg (P : PSym) : ℕ :=
  P.support.sup wdegMono

noncomputable def skewMono (a b : ℕ →₀ ℕ) : PSym :=
  if a ≤ b then
    MvPolynomial.C (∏ i ∈ a.support, ((i + 1 : RatFunc ℚ) ^ (a i) *
      (Nat.factorial (b i) : RatFunc ℚ) /
      (Nat.factorial (b i - a i) : RatFunc ℚ))) *
      MvPolynomial.monomial (b - a) 1
  else 0

noncomputable def skewOp (f P : PSym) : PSym :=
  ∑ a ∈ f.support, ∑ b ∈ P.support,
    MvPolynomial.C (f.coeff a * P.coeff b) * skewMono a b

noncomputable def hPleth (r : ℕ) : PSym :=
  MvPolynomial.aeval
    (fun i => MvPolynomial.C (1 - qv ^ (i + 1)) * MvPolynomial.X i)
    (hSymm r)

noncomputable def eInt (m : ℤ) : PSym :=
  if 0 ≤ m then eSymm m.toNat else 0

noncomputable def hInt (m : ℤ) : PSym :=
  if 0 ≤ m then hSymm m.toNat else 0

noncomputable def Bop (m : ℤ) (P : PSym) : PSym :=
  ∑ r ∈ Finset.range (wdeg P + 1),
    MvPolynomial.C (((-1 : RatFunc ℚ) ^ r)) *
      (eInt (m + r) * skewOp (hPleth r) P)

noncomputable def Cop (m : ℤ) (P : PSym) : PSym :=
  MvPolynomial.C (((-1) / qv) ^ (m - 1)) *
    ∑ r ∈ Finset.range (wdeg P + 1),
      MvPolynomial.C (qv ^ (-(r : ℤ))) *
        (hInt (m + r) * skewOp (hPleth r) P)

noncomputable def Bcomp (α : List ℕ) : PSym :=
  α.foldl (fun P a => Bop (a : ℤ) P) 1

noncomputable def Ccomp (α : List ℕ) : PSym :=
  α.foldr (fun a P => Cop (a : ℤ) P) 1

def desList : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: tl => x :: (desList (y :: tl)).map (· + x)

def armDP (γ : List ℕ) : List ℕ :=
  γ.flatMap List.range

def doff : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | s :: α, a => α.length * ((a.take s).count 0) + doff α (a.drop s)

def compsFinset (n : ℕ) : Finset (List ℕ) :=
  ((Finset.range (n + 1)).biUnion fun len =>
    (Fintype.piFinset fun _ : Fin len => Finset.Icc 1 n).image
      (fun f => List.ofFn f)).filter (fun α => α.sum = n)

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : List ℕ),
    (∀ x ∈ α, 0 < x) → α.sum = n →
    Ccomp α =
      ∑ β ∈ (compsFinset n).filter
          (fun β => (desList α).all (desList β).contains),
        MvPolynomial.C (((-qv) ^ ((α.length : ℤ) - (β.length : ℤ))) *
          (qv ^ (-((doff α.reverse (armDP β.reverse) : ℕ) : ℤ)))) *
          Bcomp β

end Audit.A3257s11
