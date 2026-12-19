import Mathlib
import Audit.A1934

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8227

open Audit.A1934

-- Work at every prime. Both finite scans count precisely the
-- invertible matrices over ZMod p, with a,b as the two columns.
open Matrix
variable {p : ℕ} [Fact p.Prime]
abbrev Pair := ℕ × ℕ
abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

theorem residueList (p : ℕ) : residues p = (List.range p) ×ˢ (List.range p) := rfl
theorem present {p : ℕ} {a : Pair} : a∈residues p ↔ a.1<p ∧ a.2<p := by
  rw [residueList]
  exact List.mem_product.trans (and_congr List.mem_range List.mem_range)

def col (p : ℕ) (a : Pair) : Fin 2 → ZMod p := ![a.1,a.2]
def readCol (x : Fin 2 → ZMod p) : Pair := ((x 0).val,(x 1).val)
def cols (p : ℕ) (z : Pair × Pair) : Mat p := !![z.1.1,z.2.1;z.1.2,z.2.2]
def readMat (A : Mat p) := (readCol (fun i => A i 0),readCol (fun i => A i 1))

theorem readMem (x : Fin 2 → ZMod p) : readCol x ∈ residues p :=
  present.mpr ⟨ZMod.val_lt _,ZMod.val_lt _⟩

theorem recoverVec (x : Fin 2 → ZMod p) : col p (readCol x) = x := by
  funext i
  fin_cases i <;> simp [readCol,col]

omit [Fact p.Prime] in
theorem recoverInput {a : Pair} (ha : a ∈ residues p) : readCol (col p a) = a := by
  obtain ⟨h,k⟩ := present.mp ha
  simp [readCol,col,ZMod.val_natCast,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k]

theorem recoverMat (A : Mat p) : cols p (readMat A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [readMat,readCol,cols]

omit [Fact p.Prime] in
theorem recoverPair {z : Pair × Pair} (h : z∈residues p ×ˢ residues p) :
    readMat (cols p z) = z :=
  Prod.ext (recoverInput (List.mem_product.mp h).1) (recoverInput (List.mem_product.mp h).2)

theorem actCol (p : ℕ) (a b v : Pair) : col p (act p a b v) = (cols p (a,b)).mulVec (col p v) := by
  funext i
  fin_cases i <;> simp [col,cols,act,Matrix.mulVec,dotProduct,Fin.sum_univ_two,ZMod.natCast_mod]

theorem ontoIff (a b : Pair) : onto p a b = true ↔ IsUnit (cols p (a,b)) := by
  simp only [onto,List.all_eq_true,List.contains_iff_mem,List.mem_map,←Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro h x
    obtain ⟨v,_,hv⟩ := h _ (readMem x)
    exact ⟨col p v,by rw [←actCol,hv,recoverVec]⟩
  · intro h u hu
    obtain ⟨x,hx⟩ := h (col p u)
    have mem : act p a b (readCol x) ∈ residues p :=
      present.mpr ⟨Nat.mod_lt _ (Fact.out : p.Prime).pos,Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
    refine ⟨_,readMem x,?_⟩
    exact (recoverInput mem).symm.trans (by rw [actCol,recoverVec,hx,recoverInput hu])

theorem detIff (a b : Pair) : nonsingular p a b = true ↔ IsUnit (cols p (a,b)) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two,sub_ne_zero]
  change _ ↔ (a.1:ZMod p)*b.2 ≠ (b.1:ZMod p)*a.2
  rw [mul_comm (b.1:ZMod p),←Nat.cast_mul,←Nat.cast_mul,←(ZMod.val_injective p).ne_iff]
  rw [ZMod.val_natCast,ZMod.val_natCast]
  simp [nonsingular]

theorem anyCriterion (q : Pair → Pair → Bool) (criterion : ∀ a b, q a b=true ↔ IsUnit (cols p (a,b))) :
    ((residues p).flatMap (fun a =>
      ((residues p).filter (q a)).map (fun b => (a,b)))).length = printedCount p := by
  let L := residues p ×ˢ residues p
  let B := L.filter (fun z => q z.1 z.2)
  have eq : B = (residues p).flatMap (fun a =>
      ((residues p).filter (q a)).map (fun b => (a,b))) := by
    unfold B L
    change List.filter _ ((residues p).flatMap (fun a => (residues p).map fun b => (a,b)))=_
    rw [List.filter_flatMap]
    simp only [List.filter_map,Function.comp_def]
  have distinct : (residues p).Nodup := by rw [residueList];exact List.nodup_range.product List.nodup_range
  have nd : B.Nodup := (distinct.product distinct).filter _
  have spec (z : Pair × Pair) : z∈B.toFinset ↔ z∈L ∧ IsUnit (cols p z) := by
    rw [List.mem_toFinset,List.mem_filter,criterion]
  let U := (Mat p)ˣ
  have card : B.toFinset.card = (Finset.univ : Finset U).card := by
    apply Finset.card_bij (fun z hz => ((spec z).mp hz).2.unit)
    · intro z _;exact Finset.mem_univ _
    · intro z hz w hw same
      have h : cols p z = cols p w := congrArg Units.val same
      exact (recoverPair ((spec z).mp hz).1).symm.trans
        ((congrArg readMat h).trans (recoverPair ((spec w).mp hw).1))
    · intro A _
      have ha : readMat A.val ∈ B.toFinset := (spec _).mpr
        ⟨List.mem_product.mpr ⟨readMem _,readMem _⟩,by rw [recoverMat];exact A.isUnit⟩
      exact ⟨_,ha,Units.ext (recoverMat A.val)⟩
  rw [←eq,← List.toFinset_card_of_nodup nd,card,Finset.card_univ,←Nat.card_eq_fintype_card]
  change Nat.card (GL (Fin 2) (ZMod p)) = _
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two,ZMod.card,printedCount]

theorem surjectiveAll (p : ℕ) [Fact p.Prime] : surjectionCount p = printedCount p :=
  anyCriterion (onto p) ontoIff
theorem determinantAll (p : ℕ) [Fact p.Prime] : determinantCount p = printedCount p :=
  anyCriterion (nonsingular p) detIff

theorem prove_claim_1 : Audit.A1934.claim_1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨surjectiveAll 2,surjectiveAll 3⟩

theorem prove_claim_2 : Audit.A1934.claim_2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact determinantAll 5

end Sub.S8227
