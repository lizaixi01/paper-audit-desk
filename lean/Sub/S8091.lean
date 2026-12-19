import Mathlib
import Audit.A3350

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8091

open Audit.A3350 Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d D i a b : ℕ}

-- A jump across several degree thresholds costs strictly more than
-- the sum of the individual squared increments.
noncomputable def cost (a b : ℕ) := (1 / 2 : ℝ)*(gs a-gs b)^2
noncomputable def step (a : ℕ) := cost a (a+1)

theorem stepPos (ha : 1 ≤ a) : 0 < step a := by
  have p : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have h : gs (a+1) < gs a := by
    apply one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr p)
    exact Real.sqrt_lt_sqrt p.le (by exact_mod_cast Nat.lt_succ_self a)
  have := sub_pos.mpr h
  unfold step cost
  positivity

theorem stepsLe (ha : 1 ≤ a) (ab : a ≤ b) : F b-F a ≤ cost a b := by
  rw [F_sub_of_le ha ab,ico_eq_icc ha ab]
  exact core ha ab

theorem noJump (ha : 1 ≤ a) (ab : a < b) (eq : F b-F a = cost a b) : b=a+1 := by
  by_contra ne
  have gap : a+1 < b := by omega
  have strict : cost a (a+1)+cost (a+1) b < cost a b := by
    have e := Audit.A3350.prove_claim_2 a (a+1:ℕ) b
      (by exact_mod_cast ha) (by exact_mod_cast Nat.lt_succ_self a) (by exact_mod_cast gap)
    unfold cost gs
    linarith
  linarith [stepsLe ha (show a ≤ a+1 by omega),stepsLe (by omega : 1 ≤ a+1) gap.le]

-- Orient edges of unequal degrees from lower to higher. An edge
-- crossing [a,b) pays for every threshold it traverses.
noncomputable def up (G : SimpleGraph V) :=
  (mixedPairs G).filter (fun p => dg G p.1 < dg G p.2)

noncomputable def cut (G : SimpleGraph V) (i : ℕ) :=
  (up G).filter fun p => dg G p.1 ≤ i ∧ i < dg G p.2

theorem upMem {p : V × V} : p∈up G ↔ G.Adj p.1 p.2 ∧ dg G p.1 < dg G p.2 := by
  rw [up,mem_filter,mem_mixed]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.ne⟩,e.2⟩⟩

theorem cutMem {p : V × V} :
    p∈cut G i ↔ G.Adj p.1 p.2 ∧ dg G p.1 ≤ i ∧ i < dg G p.2 := by
  rw [cut,mem_filter,upMem]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.1.trans_lt e.2.2⟩,e.2⟩⟩

theorem orient (G : SimpleGraph V) :
    Dsum G = 4*∑ p∈up G, cost (dg G p.1) (dg G p.2) := by
  let down := (mixedPairs G).filter (fun p => ¬ dg G p.1 < dg G p.2)
  let f := fun p : V × V => (gs (dg G p.1)-gs (dg G p.2))^2
  have swap : (∑ p∈up G, f p) = ∑ p∈down, f p := by
    apply sum_nbij' Prod.swap Prod.swap
    · intro p hp
      obtain ⟨a,b⟩ := upMem.mp hp
      exact mem_filter.mpr ⟨mem_mixed.mpr ⟨a.symm,b.ne'⟩,b.not_gt⟩
    · intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨e,ne⟩ := mem_mixed.mp a
      exact upMem.mpr ⟨e.symm,lt_of_le_of_ne (not_lt.mp b) ne.symm⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro p _;simp only [f,Prod.fst_swap,Prod.snd_swap];ring
  have both : (∑ p∈up G, f p)+(∑ p∈down, f p) = Dsum G := by
    rw [dsum_mixed]
    exact sum_filter_add_sum_filter_not _ _ _
  rw [←swap] at both
  unfold cost f at *
  rw [←mul_sum,←both]
  ring

theorem cutExists {x y : V} (walk : G.Walk x y) (lo : dg G x ≤ i)
    (hi : i < dg G y) : (cut G i).Nonempty := by
  induction walk with
  | nil => exact (hi.not_ge lo).elim
  | @cons x z y edge path ih =>
    rcases le_or_gt (dg G z) i with l|l
    · exact ih l hi
    · exact ⟨(x,z),cutMem.mpr ⟨edge,lo,l⟩⟩

theorem thresholdSum (hd : 0<d) (hmin : ∀ x, d ≤ dg G x) (hmax : ∀ x, dg G x ≤ D) :
    (∑ p∈up G, (F (dg G p.2)-F (dg G p.1))) =
    ∑ i∈Ico d D, ((cut G i).card:ℝ)*step i := by
  let g := fun (p : V×V) (i : ℕ) => if dg G p.1 ≤ i ∧ i < dg G p.2 then step i else 0
  have point (p) (hp : p∈up G) :
      F (dg G p.2)-F (dg G p.1) = ∑ i∈Ico d D, g p i := by
    have lo := hmin p.1
    have hi := hmax p.2
    have eq : (Ico d D).filter (fun i => dg G p.1 ≤ i ∧ i < dg G p.2) =
        Ico (dg G p.1) (dg G p.2) := by
      ext i;simp only [mem_filter,mem_Ico];omega
    unfold g
    rw [←sum_filter,eq,F_sub_of_le (by omega : 1 ≤ dg G p.1) (upMem.mp hp).2.le]
    rfl
  rw [sum_congr rfl point,sum_comm]
  refine sum_congr rfl ?_
  intro i _
  unfold g
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

noncomputable def exactValue (V : Type) [Fintype V] (d D : ℕ) :=
  (Fintype.card V : ℝ)/2 - ∑ i∈Ico d D, step i

theorem budget (hd : 0<d) (hmin : ∀ x, d ≤ dg G x) (eq : R G=exactValue V d D) :
    (∑ p∈up G, cost (dg G p.1) (dg G p.2))=∑ i∈Ico d D, step i := by
  have original := Audit.A3350.prove_claim_1 V G (fun x => (hd.trans_le (hmin x)).ne')
  have ident : (∑ u : V, (nb G u).sum fun v => (hgt G u-hgt G v)^2) = Dsum G := rfl
  rw [ident,orient G] at original
  unfold exactValue at eq
  linarith

theorem structureAtEquality (hd : 0<d) (con : G.Connected)
    (hmin : ∀ x, d ≤ dg G x) (hmax : ∀ x, dg G x ≤ D)
    (ld : ∃ x, dg G x=d) (ud : ∃ x, dg G x=D)
    (eq : R G=exactValue V d D) :
    ∀ i∈Ico d D, ∃ x y, dg G x=i ∧ dg G y=i+1 ∧ cut G i={(x,y)} := by
  obtain ⟨x,hx⟩ := ld
  obtain ⟨y,hy⟩ := ud
  obtain ⟨walk⟩ := con x y
  have sum := thresholdSum hd hmin hmax
  have total := budget hd hmin eq
  have edgeLE (p) (hp : p∈up G) :
      F (dg G p.2)-F (dg G p.1) ≤ cost (dg G p.1) (dg G p.2) :=
    stepsLe (hd.trans_le (hmin p.1)) (upMem.mp hp).2.le
  have cutLE (i) (hi : i∈Ico d D) : step i ≤ ((cut G i).card:ℝ)*step i := by
    obtain ⟨lo,top⟩ := mem_Ico.mp hi
    have p := cutExists walk (show dg G x ≤ i by omega) (show i < dg G y by omega)
    exact le_mul_of_one_le_left (stepPos (hd.trans_le lo)).le (by exact_mod_cast card_pos.mpr p)
  have lower := sum_le_sum cutLE
  have upper := (sum_le_sum edgeLE).trans_eq total
  have ecut := (sum_eq_sum_iff_of_le cutLE).mp (le_antisymm lower (sum.symm.trans_le upper))
  have eedge := (sum_eq_sum_iff_of_le edgeLE).mp
    (le_antisymm (sum_le_sum edgeLE) (total.trans_le (lower.trans_eq sum.symm)))
  intro i hi
  have p := stepPos (hd.trans_le (mem_Ico.mp hi).1)
  have unique : (cut G i).card=1 := by
    have h : ((cut G i).card:ℝ)=1 := mul_right_cancel₀ p.ne'
      ((ecut i hi).symm.trans (one_mul _).symm)
    exact_mod_cast h
  obtain ⟨⟨a,b⟩,e⟩ := card_eq_one.mp unique
  have mem : (a,b)∈cut G i := by rw [e];simp
  obtain ⟨_,left,right⟩ := cutMem.mp mem
  change dg G a ≤ i at left
  change i < dg G b at right
  have jump := noJump (hd.trans_le (hmin a)) (left.trans_lt right)
    (eedge (a,b) (mem_filter.mp mem).1)
  exact ⟨a,b,by omega,by omega,e⟩

theorem prove_claim_6 : Audit.A3350.claim_6 := by
  intro V fv dec G d D hd lt con lo hi x y eq
  have value : R G=exactValue V d D := by
    unfold exactValue
    rw [ico_eq_icc hd lt.le,eq]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [step,cost,gs_succ]
    rfl
  intro i di id
  obtain ⟨a,b,ha,hb,one⟩ := structureAtEquality hd con lo hi x y value i
    (mem_Ico.mpr ⟨di,by omega⟩)
  have pair (u v) (adj : G.Adj u v) (lu : dg G u=i) (hv : dg G v=i+1) :
      u=a ∧ v=b := by
    have h : (u,v)∈cut G i := cutMem.mpr ⟨adj,lu.le,by change i < dg G v;omega⟩
    rw [one,mem_singleton] at h
    exact Prod.mk.inj h
  have ab : G.Adj a b := (cutMem.mp (show (a,b)∈cut G i by rw [one];simp)).1
  refine ⟨a,⟨ha,card_eq_one.mpr ⟨b,?_⟩⟩,?_⟩
  · ext v
    rw [mem_filter,mem_nb,mem_singleton]
    exact ⟨fun h => (pair a v h.1 ha h.2).2,by rintro rfl;exact ⟨ab,hb⟩⟩
  · intro u h
    obtain ⟨v,hv⟩ := card_pos.mp (h.2.symm ▸ (by decide : 0<1) :
      0 < ((nb G u).filter (fun w => dg G w=i+1)).card)
    obtain ⟨adj,deg⟩ := mem_filter.mp hv
    exact (pair u v (mem_nb.mp adj) h.1 deg).1

end Sub.S8091
