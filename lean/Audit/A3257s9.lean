import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s9

open Classical

inductive Param
  | q
  | t
  | u
  | z
  deriving DecidableEq

abbrev F : Type := FractionRing (MvPolynomial Param ℚ)

noncomputable def qVal : F :=
  algebraMap (MvPolynomial Param ℚ) F (MvPolynomial.X Param.q)

abbrev SymFunc : Type := MvPolynomial ℕ+ F

def listSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let rest := listSublists xs
      rest ++ rest.map (x :: ·)

def diffAdj : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, prev => (x - prev) :: diffAdj xs x

def compositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
      (listSublists ((List.range (n + 1)).drop 1) |>.map fun s =>
        diffAdj (s ++ [n + 1]) 0).toFinset

def IsComposition (n : ℕ) (α : List ℕ) : Prop :=
  (∀ a ∈ α, 1 ≤ a) ∧ α.sum = n

def descentsAux : List ℕ → ℕ → Finset ℕ
  | [], _ => ∅
  | [_], _ => ∅
  | a :: b :: rest, acc => insert (acc + a) (descentsAux (b :: rest) (acc + a))

def des (α : List ℕ) : Finset ℕ :=
  descentsAux α 0

def compLe (β α : List ℕ) : Prop :=
  des α ⊆ des β

noncomputable def compToFinsupp : List ℕ → (ℕ+ →₀ ℕ)
  | [] => 0
  | a :: rest =>
      if h : 0 < a then Finsupp.single ⟨a, h⟩ 1 + compToFinsupp rest
      else compToFinsupp rest

noncomputable def partitions (m : ℕ) : Finset (ℕ+ →₀ ℕ) :=
  (compositions m).image compToFinsupp

def zOf (d : ℕ+ →₀ ℕ) : ℕ :=
  ∏ i ∈ d.support, Nat.factorial (d i) * (i : ℕ) ^ (d i)

def symDeg (d : ℕ+ →₀ ℕ) : ℕ :=
  ∑ i ∈ d.support, (i : ℕ) * d i

def symLen (d : ℕ+ →₀ ℕ) : ℕ :=
  ∑ i ∈ d.support, d i

noncomputable def hSym : ℤ → SymFunc
  | Int.ofNat m =>
      (partitions m).sum fun d =>
        MvPolynomial.monomial d ((1 : F) / (zOf d : F))
  | Int.negSucc _ => 0

noncomputable def eSym : ℤ → SymFunc
  | Int.ofNat m =>
      (partitions m).sum fun d =>
        MvPolynomial.monomial d (((-1 : F) ^ (m + symLen d)) / (zOf d : F))
  | Int.negSucc _ => 0

noncomputable def plethOneMinusQ : SymFunc →ₐ[F] SymFunc :=
  MvPolynomial.aeval fun r : ℕ+ =>
    ((1 - qVal ^ (r : ℕ)) : F) • MvPolynomial.X r

noncomputable def symCoeff (d : ℕ+ →₀ ℕ) (f : SymFunc) : F :=
  if h : ∃ c : (ℕ+ →₀ ℕ) → F,
      (∀ e ∉ MvPolynomial.support f, c e = 0) ∧
      f = (MvPolynomial.support f).sum fun e => MvPolynomial.monomial e (c e)
  then Classical.choose h d
  else 0

noncomputable def hallInner (f g : SymFunc) : F :=
  (MvPolynomial.support f ∩ MvPolynomial.support g).sum fun d =>
    symCoeff d f * symCoeff d g * (zOf d : F)

noncomputable def perp (f g : SymFunc) : SymFunc :=
  let cand := (MvPolynomial.support g).biUnion fun d =>
    (MvPolynomial.support f).image fun a => d - a
  cand.sum fun e =>
    MvPolynomial.monomial e (hallInner g (f * MvPolynomial.monomial e 1) / (zOf e : F))

noncomputable def maxSymDeg (p : SymFunc) : ℕ :=
  (MvPolynomial.support p).sup symDeg

noncomputable def bopOp (m : ℤ) (p : SymFunc) : SymFunc :=
  (Finset.range (maxSymDeg p + 1)).sum fun r =>
    ((-1 : F) ^ r) • (eSym (m + (r : ℤ)) * perp (plethOneMinusQ (hSym (r : ℤ))) p)

noncomputable def copOp (m : ℤ) (p : SymFunc) : SymFunc :=
  ((-1 / qVal) ^ (m - 1)) •
    (Finset.range (maxSymDeg p + 1)).sum fun r =>
      (qVal ^ (-(r : ℤ))) • (hSym (m + (r : ℤ)) * perp (plethOneMinusQ (hSym (r : ℤ))) p)

noncomputable def symB (α : List ℕ) : SymFunc :=
  α.foldl (fun p m => bopOp (m : ℤ) p) 1

noncomputable def symC (α : List ℕ) : SymFunc :=
  α.foldr (fun m p => copOp (m : ℤ) p) 1

inductive LatticeStep
  | north
  | east
  deriving DecidableEq

def dpPath (β : List ℕ) : List LatticeStep :=
  β.foldr (fun a acc => List.replicate a LatticeStep.north ++ List.replicate a LatticeStep.east ++ acc) []

def armSeqAux : List LatticeStep → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | LatticeStep.north :: rest, x, y => (y - x) :: armSeqAux rest x (y + 1)
  | LatticeStep.east :: rest, x, y => armSeqAux rest (x + 1) y

def armSeq (p : List LatticeStep) : List ℕ :=
  armSeqAux p 0 0

def doffAux (a : List ℕ) (ℓ : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | ak :: rest, k, lo =>
      let hi := lo + ak
      let rk := ((Finset.Ioc lo hi).filter fun i => 1 ≤ i ∧ a[i - 1]? = some 0).card
      (ℓ - k) * rk + doffAux a ℓ rest (k + 1) hi

def doff (α : List ℕ) (p : List LatticeStep) : ℕ :=
  doffAux (armSeq p) α.length α 1 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : List ℕ), IsComposition n α →
    symB α =
      ((compositions n).filter fun β => compLe β α).sum fun β =>
        (qVal ^ doff α (dpPath β)) • symC β

end Audit.A3257s9
