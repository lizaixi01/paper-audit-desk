import Mathlib
import Audit.A5169
import Audit.A5169s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s31

-- Structural revalidation and bounded arithmetic normalization of Sub.S8316 by ysuny1172.
open Audit.A5169
open Audit.A5169s31
variable {M : Chart 16} {L : Levels} {g : Dot M → ℤ} {f : Node → ℤ}

def pt (M : Chart 16) (i : Node) : Dot M := ⟨i⟩

theorem allCodes {P : Dot M → Prop} : (∀ x, P x) ↔ ∀ i : Node, P (pt M i) :=
  ⟨fun a _ => a _,fun a x => a x.id⟩
theorem someCode {P : Dot M → Prop} : (∃ x, P x) ↔ ∃ i : Node, P (pt M i) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x.id,h⟩
  rintro ⟨i,h⟩
  exact ⟨_,h⟩

structure Key (g : Dot M → ℤ) (L : Levels) (f : Node → ℤ) : Prop where
  data (i : Node) : g (pt M i)=f i
  order (i j : Node) : pt M i ≤ pt M j ↔ leTab L i j
  base : (⊥ : Dot M)=pt M 0

theorem Key.cmp (a : Key g L f) (i j) : related (pt M i) (pt M j) ↔ comp L i j :=
  or_congr (a.order _ _) (a.order _ _)
theorem Key.strict (a : Key g L f) (i j) : pt M i < pt M j ↔ leTab L i j ∧ i≠j := by
  have e : pt M i = pt M j ↔ i=j := ⟨fun e => congrArg Dot.id e,congrArg (pt M)⟩
  rw [lt_iff_le_and_ne,a.order,ne_eq,ne_eq,e]
theorem Key.parts (a : Key g L f) (i j) :
    smallPart g (pt M i) (pt M j) ↔ commonTerm f i j := by
  simp only [smallPart,someCode,a.data,commonTerm]
  constructor
  · rintro ⟨z,e,p⟩
    refine ⟨?_,?_,_,e,p⟩
    · intro zero
      rw [show f z= -f j by omega] at p
      nlinarith [sq_nonneg (f j)]
    intro zero
    simp [zero] at p
  exact fun h => h.2.2

theorem Key.I (a : Key g L f) : upClosure (encodeGen g) (pt M 8) ↔ condI f := by
  rw [condOne]
  simp only [checkOne,allCodes,someCode,a.base,a.data,condI,zone,smallD]
theorem Key.II (a : Key g L f) :
    commonTest (encodeGen g) (pairUp (encodeGen g (pt M 8))) ↔ condII L f := by
  simp only [commonTest,allCodes,someCode,smallPart_iff,a.parts,a.cmp]
  simp only [condII,zone,pairUp,inUp,encodeGen,a.data,←zReal_zero,zReal_le]
theorem Key.III (a : Key g L f) :
    upCross (encodeGen g) (pt M 5) (pt M 8) ↔ condIII L f := by
  rw [condThree]
  simp only [checkThree,allCodes,a.data,a.cmp,a.strict,condIII,and_imp]
theorem Key.IV (a : Key g L f) :
    upCmp (encodeGen g) (pt M 8) ↔ condIV L f := by
  rw [condFour]
  simp only [checkFour,allCodes,a.data,a.cmp,condIV]
theorem Key.V (a : Key g L f) :
    upSumCmp (encodeGen g) (pt M 8) ↔ condV L f := by
  rw [condFive]
  simp only [checkFive,allCodes,a.data,a.cmp,condV]

theorem firstOrder : ∀ i j : Node, pt drawing1 i ≤ pt drawing1 j ↔ leTab firstUps i j := by
  intro i j
  change Nat.testBit ((![65535,65534,65532,65304,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i) j.val = true ↔ j.val ∈ Audit.A5169s31.firstUps i
  have hrow : ((![65535,65534,65532,65304,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i).bitIndices = Audit.A5169s31.firstUps i := by
    fin_cases i <;> rfl
  rw [← Nat.mem_bitIndices,hrow]

theorem link3 : Key gen3 secondUps third := by
  refine ⟨fun _ => rfl,?_,rfl⟩
  intro i j
  change Nat.testBit ((![65535,65534,64508,64280,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i) j.val = true ↔ j.val ∈ Audit.A5169s31.secondUps i
  have hrow : ((![65535,65534,64508,64280,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i).bitIndices = Audit.A5169s31.secondUps i := by
    fin_cases i <;> rfl
  rw [← Nat.mem_bitIndices,hrow]

theorem link4 : Key gen4 firstUps fourth := ⟨fun _ => rfl,firstOrder,rfl⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_31 ↔ Audit.A5169s31.claim_1 := by
  have tail : (gen4 a1 < gen4 ⟨11⟩ ∧ gen4 ⟨11⟩ < gen4 ⟨13⟩ ∧ ¬related (⟨10⟩ : Dia1) ⟨13⟩) ↔
      fourth 8 < fourth 11 ∧ fourth 11 < fourth 13 ∧ ¬comp firstUps 10 13 :=
    and_congr Iff.rfl (and_congr Iff.rfl (not_congr (link4.cmp 10 13)))
  exact and_congr link4.I (and_congr link4.II (and_congr link4.III
    (and_congr link4.V (and_congr (not_congr link3.IV) tail))))

end Sub.S5169s31
