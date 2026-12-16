import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s6

def listsLen : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | len + 1, maxVal => (List.range (maxVal + 1)).flatMap (fun v => (listsLen len maxVal).map (fun rest => v :: rest))

def listsBound : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | bound + 1, maxVal => listsBound bound maxVal ++ (listsLen (bound + 1) maxVal)

def sortedDesc : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (y ≤ x) && sortedDesc (y :: rest)

def partsOf (r : ℕ) : List (List ℕ) :=
  (listsBound r r).filter (fun l => (l.sum = r) && sortedDesc l && l.all (fun x => 0 < x))

def sortPart (l : List ℕ) : List ℕ :=
  l.insertionSort (fun x y => y ≤ x)

def mergePart (a b : List ℕ) : List ℕ :=
  sortPart (a ++ b)

noncomputable def zPart (l : List ℕ) : RatFunc ℚ :=
  ∏ i ∈ Finset.range (l.sum + 1), (if l.count i = 0 then 1 else ((i : RatFunc ℚ) ^ (l.count i)) * ((Nat.factorial (l.count i) : ℕ) : RatFunc ℚ))

abbrev Symm := List ℕ →₀ RatFunc ℚ

noncomputable def smulSymm (s : RatFunc ℚ) (f : Symm) : Symm :=
  f.sum (fun a ca => Finsupp.single a (s * ca))

noncomputable def oneSymm : Symm :=
  Finsupp.single [] 1

noncomputable def hSymm (r : ℕ) : Symm :=
  ((partsOf r).map (fun p => Finsupp.single p (zPart p)⁻¹)).sum

noncomputable def eSymm (r : ℕ) : Symm :=
  ((partsOf r).map (fun p => Finsupp.single p (((-1 : RatFunc ℚ) ^ (r - p.length)) * (zPart p)⁻¹))).sum

noncomputable def mulSymm (f g : Symm) : Symm :=
  f.sum (fun a ca => g.sum (fun b cb => Finsupp.single (mergePart a b) (ca * cb)))

def eraseSub (rho lam : List ℕ) : List ℕ :=
  rho.foldl (fun acc x => acc.erase x) lam

def subPartsOf (r : ℕ) (lam : List ℕ) : List (List ℕ) :=
  (listsBound r r).filter (fun rho => (rho.sum = r) && sortedDesc rho && rho.all (fun x => 0 < x) && (List.range (r + 1)).all (fun i => rho.count i ≤ lam.count i))

noncomputable def hperpScaled (q : RatFunc ℚ) (r : ℕ) (f : Symm) : Symm :=
  f.sum (fun lam ca => (((subPartsOf r lam).map (fun rho => Finsupp.single (sortPart (eraseSub rho lam)) (ca * (zPart lam / zPart rho) * ((1 - q) ^ r)))).sum))

def degBound (f : Symm) : ℕ :=
  (f.support.sum (fun p => p.sum)) + 1

noncomputable def copSymm (q : RatFunc ℚ) (m : ℕ) (f : Symm) : Symm :=
  smulSymm (((-1 : RatFunc ℚ) / q) ^ ((m : ℤ) - 1)) ((Finset.range (degBound f)).sum (fun r => mulSymm (hSymm (m + r)) (smulSymm ((q ^ r)⁻¹) (hperpScaled q r f))))

noncomputable def cFun (q : RatFunc ℚ) (alpha : List ℕ) : Symm :=
  alpha.foldr (fun a acc => copSymm q a acc) oneSymm

noncomputable def schurHook (n k : ℕ) : Symm :=
  (Finset.range (k + 1)).sum (fun i => smulSymm ((-1 : RatFunc ℚ) ^ i) (mulSymm (hSymm (n - k + i)) (eSymm (k - i))))

def compsOf (n : ℕ) : List (List ℕ) :=
  (listsBound n n).filter (fun l => (l.sum = n) && l.all (fun x => 0 < x))

def headPart (alpha : List ℕ) : ℕ :=
  alpha.headD 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (q : RatFunc ℚ), 0 ≤ k → k < n →
    schurHook n k = smulSymm ((-q) ^ (n - k - 1)) (((compsOf n).filter (fun alpha => n - k ≤ headPart alpha)).map (fun alpha => cFun q alpha)).sum

end Audit.A3257s6
