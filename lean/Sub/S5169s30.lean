import Mathlib
import Audit.A5169
import Audit.A5169s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s30

-- Structural revalidation and bounded arithmetic normalization of Sub.S8294 by ysuny1172.
open Audit.A5169
open Audit.A5169s30
open scoped Classical

def rep (i : Node) : Dia2 := ⟨i⟩
noncomputable def F := encodeGen gen3

theorem sameOrder : ∀ i j : Node, rep i ≤ rep j ↔ below i j := by
  intro i j
  change Nat.testBit ((![65535,65534,64508,64280,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i) j.val = true ↔ j.val ∈ Audit.A5169s30.upper i
  have hrow : ((![65535,65534,64508,64280,64272,64496,63936,63616,63744,61952,50176,63488,61440,57344,49152,32768] : Fin 16 → ℕ) i).bitIndices = Audit.A5169s30.upper i := by
    fin_cases i <;> rfl
  rw [← Nat.mem_bitIndices,hrow]

theorem sameApart (i j : Node) : ¬related (rep i) (rep j) ↔ apart i j := by
  simp only [related,sameOrder,apart,not_or]

theorem sameNumber (i : Node) : F (rep i)=zReal (valF i) := rfl

theorem oneToOne : Function.Injective F := hInj laws3
theorem pointEq (i j) : rep i = rep j ↔ i=j :=
  ⟨fun e => congrArg Dot.id e,congrArg rep⟩

theorem invCorrespond {r} (hr : upInv F r) (q : ℤ) (i : Node) :
    r (zReal q)=rep i ↔ inverseAt q i := by
  by_cases avail : ∃ j, valF j=q
  · obtain ⟨j,rfl⟩ := avail
    have no : ¬∀ y, valF y≠valF j := fun f => f j rfl
    rw [←sameNumber,hr.1 (rep j),pointEq,inverseAt,iff_false_intro no,false_and,or_false]
    exact ⟨fun t => congrArg valF t.symm,fun e =>
      (pointEq _ _).mp (oneToOne (by rw [sameNumber,sameNumber,e]))⟩
  push Not at avail
  have no : zReal q ∉ Set.range F := by
    rintro ⟨⟨j⟩,e⟩
    exact avail j (zReal_eq.mp e)
  have bound := hr.2 (zReal q) no
  have trans (j) : rep j ∈ lowerBounds {x | zReal q < F x} ↔ lowBound j q := by
    constructor
    · intro b l h
      apply (sameOrder _ _).mp
      exact b (show zReal q < F (rep l) by rw [sameNumber,zReal_lt];exact h)
    rintro b ⟨l⟩ h
    exact (sameOrder _ _).mpr (b l (zReal_lt.mp h))
  rw [inverseAt,iff_false_intro (avail i),false_or,and_iff_right avail]
  constructor
  · intro e
    rw [e] at bound
    exact ⟨(trans _).mp bound.1,fun y g => (sameOrder _ _).mp (bound.2 ((trans _).mpr g))⟩
  rintro ⟨l,g⟩
  exact le_antisymm ((sameOrder _ _).mpr (g (r (zReal q)).id
    ((trans _).mp bound.1))) (bound.2 ((trans _).mpr l))

theorem inSpecial (i) : F (rep i) ∈ faSet F (rep 8) ↔ exceptional i := by
  constructor
  · rintro ⟨u,e,x,y,z⟩
    have := oneToOne e
    subst u
    exact ⟨zReal_lt.mp (by rw [zReal_zero];exact x),zReal_lt.mp y,(sameApart _ _).mp z⟩
  rintro ⟨x,y,z⟩
  exact ⟨rep i,rfl,by rw [←zReal_zero];exact zReal_lt.mpr x,
    zReal_lt.mpr y,(sameApart _ _).mpr z⟩

theorem formulaCorrespond {r} (hr : upInv F r) (i j k : Node) :
    upFormula F r (rep 8) (rep 12) (rep i) (rep j)=rep k ↔ product i j k := by
  have middle (l) : inUp (F (rep 8)) (F (rep l)) ↔ mid l := by
    simp only [inUp,mid,sameNumber,←zReal_zero,zReal_le]
  have cmp (l) : related (rep l) (rep 8) ↔ ¬apart l 8 := by
    rw [←sameApart,not_not]
  have cross : mixUp F (rep 8) (rep i) (rep j) ↔
      (mid i ∧ (valF 8 < valF j ∨ exceptional j)) ∨
      (mid j ∧ (valF 8 < valF i ∨ exceptional i)) := by
    simp only [mixUp,middle,inSpecial]
    simp only [sameNumber,zReal_lt]
    tauto
  have large : highPair (F (rep 8)) (F (rep 12)) (F (rep i)) (F (rep j)) ↔
      (valF 12 < valF i ∧ valF 8 < valF j) ∨ (valF 12 < valF j ∧ valF 8 < valF i) := by
    simp only [highPair,sameNumber,zReal_lt]
    have h : valF 8 < valF 12 := by norm_num [Audit.A5169s30.valF]
    constructor
    · rintro ⟨l,q,a|b⟩
      · exact Or.inl ⟨a,q⟩
      exact Or.inr ⟨b,l⟩
    rintro (⟨a,q⟩|⟨a,l⟩)
    · exact ⟨h.trans a,q,Or.inl a⟩
    exact ⟨l,h.trans a,Or.inr a⟩
  unfold upFormula product
  simp only [middle,cross,large,cmp]
  simp only [sameNumber,←zReal_zero,zReal_le,zReal_add,zReal_min,zReal_max]
  split_ifs <;> first | exact invCorrespond hr _ _ | exact (pointEq _ _).trans eq_comm

theorem witness (U : Bin Dia2) :
    (U (rep 2) (rep 10)=rep 2 ∧ U b2 (rep 10)=rep 10 ∧
      ¬related (U (rep 2) (rep 10)) (U b2 (rep 10)) ∧ rep 2 < b2 ∧ ¬twoAt U b2 a2 c2) ↔
    (U (rep 2) (rep 10)=rep 2 ∧ U b2 (rep 10)=rep 10 ∧ ¬related (rep 2) (rep 10) ∧
      rep 2 ≤ rep 5 ∧ (2:Node) ≠ 5) := by
  constructor
  · rintro ⟨i,j,w,s,_⟩
    rw [i,j] at w
    exact ⟨i,j,w,s.le,fun h => s.ne ((pointEq _ _).mpr h)⟩
  rintro ⟨i,j,w,s,n⟩
  have diff : rep 2 < b2 := lt_of_le_of_ne s (fun e => n ((pointEq _ _).mp e))
  refine ⟨i,j,by rwa [i,j],diff,?_⟩
  intro op
  have h := op.1.2.2.1 (rep 2) b2 (rep 10) diff.le
  rw [i,j] at h
  exact w (Or.inl h)

theorem perInverse {r} (h : upInv F r) :
    let U := upFormula F r a2 c2
    (U (rep 2) (rep 10)=rep 2 ∧ U b2 (rep 10)=rep 10 ∧
      ¬related (U (rep 2) (rep 10)) (U b2 (rep 10)) ∧ rep 2 < b2 ∧ ¬twoAt U b2 a2 c2) ↔
    Audit.A5169s30.claim_1 :=
  (witness _).trans (and_congr (formulaCorrespond h 2 10 2)
    (and_congr (formulaCorrespond h 5 10 10)
      (and_congr (sameApart 2 10) (and_congr (sameOrder 2 5) Iff.rfl))))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_30 ↔ Audit.A5169s30.claim_1 := by
  obtain ⟨r,h⟩ := dotsHaveInverse oneToOne
  exact ⟨fun t => (perInverse h).mp (t r h),fun s _ k => (perInverse k).mpr s⟩

end Sub.S5169s30
