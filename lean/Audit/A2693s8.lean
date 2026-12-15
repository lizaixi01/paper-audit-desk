import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s8

def v4 (a b c d : Int) : Fin 4 → Int := ![a, b, c, d]

inductive Lab
  | z : Lab
  | zp : Lab
  | o : Lab
  | op : Lab
  | t : Lab
  | th : Lab
deriving DecidableEq

def labDigit : Lab → Int
  | .z => 0
  | .zp => 0
  | .o => 1
  | .op => 1
  | .t => 2
  | .th => 3

def digitLab (m : Int) : Lab :=
  if m = 0 then Lab.z else if m = 1 then Lab.o else if m = 2 then Lab.t else Lab.th

def S0 : Finset (Fin 4 → Int) :=
  {v4 0 0 0 0, v4 0 0 1 2, v4 0 2 1 3, v4 0 2 3 0, v4 0 3 3 2, v4 1 0 2 0,
   v4 2 1 0 0, v4 2 1 1 2, v4 2 2 2 0, v4 2 3 0 1, v4 2 3 2 2, v4 3 1 3 2}

def S0p : Finset (Fin 4 → Int) :=
  {v4 0 3 0 3, v4 1 0 1 1, v4 1 1 1 3, v4 1 1 3 0, v4 1 3 2 3, v4 1 3 3 1,
   v4 2 2 1 1, v4 3 0 0 1, v4 3 0 2 2, v4 3 1 0 3, v4 3 2 2 3, v4 3 2 3 1}

def S2 : Finset (Fin 4 → Int) :=
  {v4 0 2 1 1, v4 1 1 3 2, v4 2 3 0 3, v4 3 0 2 0}

def S1 : Finset (Fin 4 → Int) :=
  {v4 1 0 0 0, v4 1 0 1 2, v4 1 2 1 3, v4 1 2 3 0, v4 1 3 3 2, v4 2 0 2 0,
   v4 3 1 0 0, v4 3 1 1 2, v4 3 2 2 0, v4 3 3 0 1, v4 3 3 2 2, v4 0 1 3 2}

def S1p : Finset (Fin 4 → Int) :=
  {v4 1 3 0 3, v4 2 0 1 1, v4 2 1 1 3, v4 2 1 3 0, v4 2 3 2 3, v4 2 3 3 1,
   v4 3 2 1 1, v4 0 0 0 1, v4 0 0 2 2, v4 0 1 0 3, v4 0 2 2 3, v4 0 2 3 1}

def S3 : Finset (Fin 4 → Int) :=
  {v4 1 2 1 1, v4 2 1 3 2, v4 3 3 0 3, v4 0 0 2 0}

def blockSet : Lab → Finset (Fin 4 → Int)
  | .z => S0
  | .zp => S0p
  | .o => S1
  | .op => S1p
  | .t => S2
  | .th => S3

def S2lab : Finset (Fin 4 → Lab) :=
  {![Lab.z, Lab.t, Lab.op, Lab.o],
   ![Lab.o, Lab.op, Lab.th, Lab.t],
   ![Lab.t, Lab.th, Lab.zp, Lab.th],
   ![Lab.th, Lab.zp, Lab.t, Lab.z]}

def S0lab : Finset (Fin 4 → Lab) :=
  S0.image (fun v i => digitLab (v i))

def tildeTlab : Finset (Fin 4 → Lab) :=
  S0lab ∪ S2lab

def expand10 (b : Fin 4 → Lab) (w z : Fin 4 → Int) : Fin 10 → Int :=
  ![labDigit (b 0), w 0, w 1, w 2, w 3, z 0, z 1, z 2, z 3, labDigit (b 3)]

def tildeS : Finset (Fin 10 → Int) :=
  tildeTlab.biUnion (fun b =>
    (Finset.product (blockSet (b 1)) (blockSet (b 2))).image
      (fun p => expand10 b p.1 p.2))

def AdjG {n : Nat} (m m' : Fin n → Int) : Prop :=
  ∃ i, |m i - m' i| = 2

def AdjStar {n : Nat} (m m' : Fin n → Int) : Prop :=
  AdjG m m' ∧ ∃ i j, i ≠ j ∧ m i ≠ m' i ∧ m j ≠ m' j

def CliqueG {n : Nat} (S : Finset (Fin n → Int)) : Prop :=
  ∀ m ∈ S, ∀ m' ∈ S, m ≠ m' → AdjG m m'

def CliqueStar {n : Nat} (S : Finset (Fin n → Int)) : Prop :=
  ∀ m ∈ S, ∀ m' ∈ S, m ≠ m' → AdjStar m m'

def claim_1 : Prop :=
  (∀ l : Lab, CliqueStar (blockSet l)) ∧
  (∀ l₁ l₂ : Lab, l₁ ≠ l₂ → Disjoint (blockSet l₁) (blockSet l₂)) ∧
  CliqueG (S0 ∪ S2) ∧ CliqueG (S0p ∪ S2) ∧ CliqueG (S1 ∪ S3) ∧ CliqueG (S1p ∪ S3) ∧
  tildeS.card = 2 ^ 10 ∧ CliqueStar tildeS

end Audit.A2693s8
