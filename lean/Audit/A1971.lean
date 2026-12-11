import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A1971

def residue (q : Nat) (x : Int) : Nat := (x % (q:Int)).toNat

def character (q : Nat) (x : Int) : Int :=
  if residue q x = 0 then 0
  else if (List.range q).any (fun y => y*y % q == residue q x) then 1 else -1

def memberOne (q : Nat) (u : Int) : Bool := character q (u+1) == character q (u-1)

def memberTen (q : Nat) (u : Int) : Bool :=
  memberOne q u && (character q (u+1) == -character q (5*u+3))

def memberEleven (q : Nat) (u : Int) : Bool :=
  memberOne q u && (character q (u+1) == -character q (5*u-3))

def memberTwelve (q : Nat) (u : Int) : Bool :=
  memberOne q u && (character q (u+1) == character q (5*u+3)) &&
    (character q (u+1) == character q (5*u-3))

def values (q : Nat) : List Int := (List.range q).map Int.ofNat

def unionCard (q : Nat) : Nat :=
  ((values q).filter (fun u => memberTen q u || memberEleven q u)).length

def samples : List Nat := [7,11,19,23,31,43]

def claim_1 : Prop := (4*(unionCard 7 : Int)) = (7:Int)-1+2*character 7 5

def claim_2 : Prop :=
  samples.all (fun q =>
    (((values q).filter (memberOne q)).length == (q-3)/2) &&
    (((values q).filter (memberTen q)).length == ((values q).filter (memberEleven q)).length) &&
    (decide (q ≤ 19) || (values q).any (memberTwelve q))) = true

def gammaZero (q : Nat) (u : Int) : Int :=
  ((values q).map (fun x => character q ((u+1)*x^3-4*(u+1)*x^2+4*u^2*(u+1)))).sum

def claim_3 : Prop :=
  ([7,11,19] : List Nat).all (fun q =>
    ((values q).filter (memberOne q)).all (fun u => gammaZero q u + gammaZero q (-u) == 0)) = true

end Audit.A1971
