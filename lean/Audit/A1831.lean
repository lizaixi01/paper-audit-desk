import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1831

def triangleBags : List (List Nat) :=
  (List.range 6).flatMap (fun c => (List.range c).flatMap (fun b =>
    (List.range b).map (fun a => [a,b,c])))

def compatibleAttachment (earlier : List (List Nat)) (bag : List Nat) : Bool :=
  let shared := bag.filter (fun v => earlier.any (fun previous => previous.contains v))
  shared.length≤1 || (shared.length==2 && earlier.any (fun previous =>
    shared.all previous.contains))

def triangleForestOrder : List (List Nat) → Bool
  | [] => true
  | bag::tail =>
    let (ok,_) := tail.foldl (fun (good,earlier) next =>
      (good && compatibleAttachment earlier next,next::earlier)) (true,[bag])
    ok

def parentLists : Nat → List (List Nat)
  | 0 => [[]]
  | j+1 => (parentLists j).flatMap (fun prior =>
    (List.range (max 1 j)).map (fun p => prior++[p]))

def validRunningIntersection (bags : List (List Nat)) (parents : List Nat) : Bool :=
  let inds := List.range bags.length
  let edge := fun i j => (0<i && parents[i]! == j) || (0<j && parents[j]! == i)
  (List.range 6).all (fun v =>
    let holders := inds.filter (fun i => (bags[i]?.getD []).contains v)
    if holders.isEmpty then true else
      let connected := (List.range bags.length).foldl (fun seen _ =>
        holders.filter (fun i => seen.contains i || seen.any (edge i))) [holders.head!]
      connected.length==holders.length)

def triangleSequences : Nat → List (List (List Nat))
  | 0 => [[]]
  | n+1 => (triangleSequences n).flatMap (fun prior => triangleBags.map (fun tri => prior++[tri]))

def verifyWidthTwo (n : Nat) : Bool :=
  (triangleSequences n).all fun bags =>
    !triangleForestOrder bags ||
      (bags.all (fun b => b.length≤3) &&
        (parentLists n).any (validRunningIntersection bags))

def claim_1 : Prop := verifyWidthTwo 0 = true ∧ verifyWidthTwo 1 = true ∧
  verifyWidthTwo 2 = true ∧ verifyWidthTwo 3 = true

end Audit.A1831
