import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s18

open scoped BigOperators

def spin (b : Bool) : ℤ := if b then 1 else -1

def fixed (N m : ℕ) (i : Fin N) : Bool := decide (i.val < m ∨ N-m ≤ i.val)

def completions (N m : ℕ) (b : Fin N → Bool) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun s => ∀ i : Fin N, fixed N m i=true → s i=b i)

private theorem ownCompletion (N m : ℕ) (b : Fin N → Bool) : b ∈ completions N m b :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩

def correlation {N : ℕ} (s : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (N-k), spin (s ⟨i.val,i.isLt.trans_le (Nat.sub_le N k)⟩) *
    spin (s ⟨i.val+k,Nat.add_lt_of_lt_sub i.isLt⟩)

def fixedContribution (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (N-k),
    if fixed N m ⟨i.val,i.isLt.trans_le (Nat.sub_le N k)⟩ &&
       fixed N m ⟨i.val+k,Nat.add_lt_of_lt_sub i.isLt⟩ then
      spin (b ⟨i.val,i.isLt.trans_le (Nat.sub_le N k)⟩) *
      spin (b ⟨i.val+k,Nat.add_lt_of_lt_sub i.isLt⟩)
    else 0

def trueMinimum (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  (completions N m b).inf' ⟨b,ownCompletion N m b⟩ (fun s => |correlation s k|)

def stepSize (m k : ℕ) : ℕ := if k ≤ m then 4 else 2

def symmetricRemainder (x : ℤ) (g : ℕ) : ℤ :=
  if g=4 then
    let r := x%4
    if r=3 then -1 else r
  else x%2

def chainLength (N k j : ℕ) : ℕ := (N-1-j)/k
def freePositions (N m k j : ℕ) : Finset ℕ :=
  (Finset.range (chainLength N k j+1)).filter (fun q => m ≤ j+q*k ∧ j+q*k < N-m)

def freeChainExtrema (N m : ℕ) (b : Fin N → Bool) (k j : ℕ) : ℤ × ℤ :=
  let L := chainLength N k j
  let T := freePositions N m k j
  if hL : L=0 then (0,0)
  else if hT : T.Nonempty then
    let qmin := T.min' hT
    let qmax := T.max' hT
    let a := if qmin=0 then 0 else qmin-1
    let c := if qmax=L then L else qmax+1
    let n : ℤ := (c : ℤ)-(a : ℤ)
    if ha : 0 < qmin ∧ qmax < L then
      if hbd : j+a*k < N ∧ j+c*k < N then
        let sa := b ⟨j+a*k,hbd.1⟩
        let sb := b ⟨j+c*k,hbd.2⟩
        let umin := if (sa=sb) ↔ Even (c-a) then -n else -(n-2)
        let umax := if sa=sb then n else n-2
        (umin,umax)
      else (0,0)
    else (-n,n)
  else (0,0)

def lowerFree (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ j : Fin k, (freeChainExtrema N m b k j.val).1

def upperFree (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ j : Fin k, (freeChainExtrema N m b k j.val).2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (N m k : ℕ) (b : Fin N → Bool), 1 ≤ N → 2*m < N → 1 ≤ k → k < N-m →
    let c := fixedContribution N m b k
    let lo := lowerFree N m b k
    let hi := upperFree N m b k
    let v := if -c ≤ lo then c+lo else if hi ≤ -c then c+hi
      else |symmetricRemainder (-c-lo) (stepSize m k)|
    v = trueMinimum N m b k

end Audit.A3489s18
