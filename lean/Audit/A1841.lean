import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1841

def fullEdges (n : Nat) : List (Nat×Nat) :=
  (List.range n).flatMap fun j => (List.range j).map (·,j)

def edgeCode (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  2^(j*(j-1)/2+i)

def graphAdjacent (m a b : Nat) : Bool :=
  a != b && m/edgeCode a b%2==1

def waysToChoose : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a::as => waysToChoose (k+1) as ++ (waysToChoose k as).map (a::·)

def insertVertex (v : Nat) : List Nat → List (List Nat)
  | [] => [[v]]
  | x::xs => (v::x::xs)::(insertVertex v xs).map (x::·)

def orderings : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (orderings xs).flatMap (insertVertex x)

def cycleCodes (n k : Nat) : List Nat :=
  ((List.range (n-k+1)).flatMap fun j =>
    (waysToChoose (k+j) (List.range n)).flatMap fun vs =>
      let root := vs.head!
      (orderings vs.tail).map fun path =>
        (((root::path).zip (path++[root])).map fun (a,b) => edgeCode a b).sum).eraseDups

def cliqueCodes (n s : Nat) : List Nat :=
  (waysToChoose s (List.range n)).map fun vs =>
    ((fullEdges n).filter (fun (a,b) => vs.contains a && vs.contains b)).map
      (fun (a,b) => edgeCode a b) |>.sum

def boundFormula (n k s a : Nat) : Nat :=
  Nat.choose (k-a) s + (n-k+a)*Nat.choose a (s-1)

def enumerateEdges (count : Nat) : List Nat × Nat :=
  (List.range count).foldl (fun (figures,allMasks) bit =>
    let shift := 2^bit
    (figures.map (fun f => Nat.lor f (f <<< shift)) ++ [allMasks <<< shift],
      Nat.lor allMasks (allMasks <<< shift))) ([],1)

def containEdges (patterns : List Nat) (allMasks required : Nat) : Nat :=
  (patterns.zipIdx).foldl (fun acc (p,i) => if required.testBit i then Nat.land acc p else acc)
    allMasks

def graphWithTwoConnections (n : Nat) (edges : List (Nat × Nat))
    (patterns : List Nat) (allMasks : Nat) : Nat :=
  (List.range n).foldl (fun surviving deleted =>
    let remaining := (List.range n).erase deleted
    ((List.range (2^remaining.length-2)).map (·+1)).foldl (fun good subset =>
      let left := (remaining.zipIdx.filter (fun (_,i) => subset.testBit i)).map Prod.fst
      let crossing := patterns.zip edges |>.foldl (fun union (p,(a,b)) =>
        if a == deleted || b == deleted || left.contains a == left.contains b then union
          else Nat.lor union p) 0
      Nat.land good crossing) surviving) allMasks

def violationBits (allMasks threshold : Nat) (events : List Nat) : Nat :=
  let counts := events.foldl (fun tally event =>
    allMasks :: (tally.zip tally.tail).map (fun (less,same) =>
      Nat.lor same (Nat.land less event))) (allMasks :: List.replicate threshold 0)
  counts.getLast!

def verifyCliqueBound (n k : Nat) : Bool :=
  let edges := fullEdges n
  let (patterns,allMasks) := enumerateEdges edges.length
  let withCycle := (cycleCodes n k).foldl (fun total c =>
    Nat.lor total (containEdges patterns allMasks c)) 0
  let withNoCycle := Nat.xor allMasks withCycle
  let relevant := Nat.land withNoCycle (graphWithTwoConnections n edges patterns allMasks)
  ((List.range (n-1)).map (·+2)).all fun size =>
    let limit := max (boundFormula n k size 2) (boundFormula n k size ((k-1)/2))
    let events := (cliqueCodes n size).map (containEdges patterns allMasks)
    Nat.land relevant (violationBits allMasks (limit+1) events) == 0

def claim_1 : Prop :=
  verifyCliqueBound 5 5 = true ∧ verifyCliqueBound 6 5 = true ∧ verifyCliqueBound 6 6 = true

end Audit.A1841
