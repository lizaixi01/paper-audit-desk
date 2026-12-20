import Mathlib
import Audit.A5169
import Audit.A5169s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s27

-- Structural revalidation and bounded arithmetic normalization of Sub.S8291 by ysuny1172.
open Audit.A5169
open Audit.A5169s27
open scoped Classical

def rep (i : Node) : Dia1 := ⟨i⟩
noncomputable def F := encodeGen gen2

theorem sameOrder : ∀ i j : Node, rep i ≤ rep j ↔ below i j := by
  intro i j
  change Nat.testBit ((![65535,65534,65532,65304,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i) j.val = true ↔ j.val ∈ Audit.A5169s27.upper i
  have hrow : ((![65535,65534,65532,65304,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i).bitIndices = Audit.A5169s27.upper i := by
    fin_cases i <;> rfl
  rw [← Nat.mem_bitIndices,hrow]

theorem sameApart (i j : Node) : ¬related (rep i) (rep j) ↔ apart i j := by
  simp only [related,sameOrder,apart,not_or]

theorem sameNumber (i : Node) : F (rep i)=zReal (valF i) := rfl

theorem samePart (i j : Node) :
    properPart (Set.range F) (F (rep i)) (F (rep j)) ↔ termOf i j := by
  constructor
  · rintro ⟨_,_,pi,pj,_,⟨⟨k⟩,rfl⟩,a,b⟩
    change F (rep i)=F (rep j)+F (rep k) at a
    change 0 < F (rep j)*F (rep k) at b
    simp only [sameNumber,←zReal_zero,zReal_add,zReal_mul,zReal_lt,zReal_eq,ne_eq] at pi pj a b
    exact ⟨pi,pj,k,a,b⟩
  rintro ⟨pi,pj,k,a,b⟩
  refine ⟨Set.mem_range_self _,Set.mem_range_self _,?_,?_,F (rep k),Set.mem_range_self _,?_,?_⟩
  all_goals simp only [sameNumber,←zReal_zero,zReal_add,zReal_mul,zReal_lt,zReal_eq,ne_eq]; assumption

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_27 ↔ Audit.A5169s27.claim_1 :=
  and_congr (samePart 6 3) (and_congr (samePart 3 3) (sameApart 3 6))

end Sub.S5169s27
