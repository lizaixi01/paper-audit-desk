import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1723s1

def mulByRoot (r : ℚ) (cs : List ℚ) : List ℚ :=
  ((cs.map (fun a => -r*a))++[0]).zipWith (·+·) (0::cs)
def coefficients (rs : List ℚ) : List ℚ :=
  rs.foldl (fun cs r => mulByRoot r cs) [1]
def primitiveAt (cs : List ℚ) (x : ℚ) : ℚ :=
  (cs.zipIdx.map (fun (c,j) => c*x^(j+1)/Rat.ofInt (Int.ofNat (j+1)))).sum
def factors (before : List ℚ) (prev last : ℚ) : List ℚ :=
  let a := before++[prev,last]
  let n := a.length+1
  (a.headD prev/Rat.ofInt (Int.ofNat n))::a.drop 1
def claim_1 : Prop :=
  ∀ (before : List ℚ) (prev last : ℚ),(before++[prev,last]).Pairwise (·<·) →
    let a := before++[prev,last]
    let n := Rat.ofInt (Int.ofNat (a.length+1))
    let p := primitiveAt (coefficients (factors before prev last))
    n*(p last-p prev)=p prev-p last ∧ p prev-p last≠0

end Audit.A1723s1
