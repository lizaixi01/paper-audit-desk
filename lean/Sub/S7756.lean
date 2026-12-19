import Mathlib
import Audit.A4336

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7756

open Audit.A4336

open Matrix
open scoped Classical
variable {n : ℕ}

abbrev RingIndex (n : ℕ) := Fin (2*n) ⊕ Fin n
abbrev ThreeParts (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def evenPlace (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def oddPlace (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

def arrange (n : ℕ) : ThreeParts n → RingIndex n
  | .inl i => .inl (evenPlace i)
  | .inr (.inl i) => .inl (oddPlace i)
  | .inr (.inr i) => .inr i

noncomputable def orderParts (n : ℕ) : ThreeParts n ≃ RingIndex n :=
  Equiv.ofBijective (arrange n) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j
      rcases i with i|i|i <;> rcases j with j|j|j <;>
        simp [arrange,evenPlace,oddPlace,Fin.ext_iff] <;> omega
    simp [ThreeParts,RingIndex]
    omega)

theorem separate (i j : Fin n) : evenPlace i ≠ oddPlace j := by
  simp [evenPlace,oddPlace,Fin.ext_iff]
  omega

theorem even_inj {i j : Fin n} : evenPlace i = evenPlace j ↔ i = j := by
  simp [evenPlace,Fin.ext_iff]

theorem odd_inj {i j : Fin n} : oddPlace i = oddPlace j ↔ i = j := by
  simp [oddPlace,Fin.ext_iff]

theorem even_next [NeZero (2*n)] (i : Fin n) : evenPlace i + 1 = oddPlace i := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt]
  · rfl
  simp only [evenPlace]
  omega

theorem doubled_step [NeZero n] (i : Fin n) :
    (2*i.val+2) % (2*n) = 2*(i+1).val := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,← Nat.mul_mod_mul_left]
  congr 1

theorem odd_next [NeZero n] [NeZero (2*n)] (i : Fin n) :
    oddPlace i + 1 = evenPlace (i+1) := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  exact doubled_step i

theorem next_ne [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i ≠ i+1 := by
  intro e
  have h : (0 : Fin n) = 1 := add_left_cancel ((add_zero i).trans e)
  have t := congrArg Fin.val h
  rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at t
  omega

noncomputable def shiftP (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j+1 then 1 else 0

noncomputable def crossBlock (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromCols (Complex.I • (1 - shiftP n)) (Complex.I • (1 + shiftP n))

theorem special_arc [NeZero n] (hn : 3 ≤ n) {i j : Fin n} :
    necklaceE n (.inl (evenPlace i)) (.inr j) ↔ i = j ∨ i = j+1 := by
  simp [necklaceE,show 0 < n by omega,evenPlace,doubled_step,Fin.ext_iff]

theorem no_special_arc [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    ¬ necklaceE n (.inl (oddPlace i)) (.inr j) := by
  simp [necklaceE,show 0 < n by omega,oddPlace,doubled_step]
  omega

theorem arcs_base [NeZero (2*n)] (hn : 3 ≤ n) (i j : Fin (2*n)) :
    necklaceE n (.inl i) (.inl j) ↔ j = i+1 := by
  simp [necklaceE,show 0 < n by omega]

theorem arcs_back (hn : 3 ≤ n) (i : Fin n) (j : RingIndex n) : ¬ necklaceE n (.inr i) j := by
  simp [necklaceE,show 0 < n by omega]

theorem necklace_blocks [NeZero n] (hn : 3 ≤ n) :
    Matrix.reindex (orderParts n).symm (orderParts n).symm (hermAdj (necklaceE n)) =
      Matrix.fromBlocks 0 (crossBlock n) (crossBlock n)ᴴ 0 := by
  let : NeZero (2*n) := ⟨by omega⟩
  have opp (i j : Fin n) : oddPlace i ≠ evenPlace j := (separate j i).symm
  ext a b
  rw [reindex_apply,submatrix_apply]
  change hermAdj (necklaceE n) (arrange n a) (arrange n b) = _
  rcases a with i|i|i <;> rcases b with j|j|j <;>
    simp [arrange,hermAdj,arcs_base hn,arcs_back hn,even_next,odd_next,even_inj,odd_inj,
      special_arc hn,no_special_arc hn,separate,opp,crossBlock,shiftP,Matrix.one_apply,
      Matrix.conjTranspose_apply]
  all_goals
    by_cases s : i = j
    · subst j; simp [next_ne hn]
    simp [s,Ne.symm s]
  all_goals split <;> simp

theorem shift_unit [NeZero n] : shiftP n * (shiftP n)ᴴ = 1 := by
  ext i j
  simp [Matrix.mul_apply,shiftP,Matrix.one_apply,← sub_eq_iff_eq_add]

theorem imaginary_pair {m : Type} [Fintype m] (A : Matrix m m ℂ) :
    (Complex.I • A) * (Complex.I • A)ᴴ = A * Aᴴ := by
  rw [conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem cross_sq [NeZero n] : crossBlock n * (crossBlock n)ᴴ =
    (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [crossBlock,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows,imaginary_pair,imaginary_pair,conjTranspose_sub,
    conjTranspose_add,conjTranspose_one]
  rw [mul_sub,mul_add,sub_mul,sub_mul,add_mul,add_mul,shift_unit]
  ext i j
  simp [Matrix.one_apply]
  split <;> ring

theorem block_cube {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (B : Matrix a b ℂ) (sq : B * Bᴴ = (4:ℂ) • (1 : Matrix a a ℂ)) :
    Matrix.fromBlocks 0 B Bᴴ 0 ^ 3 = 4 • Matrix.fromBlocks 0 B Bᴴ 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ 4,pow_succ,pow_two,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_smul]
  simp only [mul_zero,zero_add,add_zero,smul_zero]
  rw [Matrix.mul_assoc Bᴴ B Bᴴ,sq,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  norm_num

theorem prove_claim_19 : Audit.A4336.claim_19 := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  apply (Matrix.reindexAlgEquiv ℂ ℂ (orderParts n).symm).injective
  rw [map_pow,map_nsmul,Matrix.coe_reindexAlgEquiv,necklace_blocks hn]
  exact block_cube _ cross_sq

open Polynomial

theorem scalar_char (a : Type) [DecidableEq a] [Fintype a] (z : ℂ) :
    (z • (1 : Matrix a a ℂ)).charpoly = (X - C z)^Fintype.card a := by
  have d : z • (1 : Matrix a a ℂ) = diagonal (fun _ => z) := by
    ext i j
    simp [Matrix.one_apply,Matrix.diagonal_apply]
  rw [d,Matrix.charpoly_diagonal]
  simp

-- Swap the two factors of H so that their product is block triangular.
theorem block_char {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (B : Matrix a b ℂ) (sq : B * Bᴴ = (4:ℂ) • (1 : Matrix a a ℂ))
    (size : Fintype.card b = Fintype.card a + Fintype.card a) :
    (Matrix.fromBlocks 0 B Bᴴ 0).charpoly =
      X^Fintype.card a * (X - C (2:ℂ))^Fintype.card a * (X - C (-2:ℂ))^Fintype.card a := by
  let D := (1/2 : ℂ) • Bᴴ
  have bd : B * D = (2:ℂ) • (1 : Matrix a a ℂ) := by
    rw [show D = _ from rfl,Matrix.mul_smul,sq,smul_smul]
    norm_num
  have dbd : D * B * D = Bᴴ := by
    rw [Matrix.mul_assoc,bd,Matrix.mul_smul,Matrix.mul_one]
    unfold D
    rw [smul_smul]
    norm_num
  let L : Matrix (a ⊕ b) (a ⊕ b) ℂ := Matrix.fromBlocks 1 0 D 1
  let R : Matrix (a ⊕ b) (a ⊕ b) ℂ := Matrix.fromBlocks 0 B Bᴴ (-(D*B))
  have x : L * R = Matrix.fromBlocks 0 B Bᴴ 0 := by
    simp [L,R,Matrix.fromBlocks_multiply]
  have y : R * L = Matrix.fromBlocks ((2:ℂ) • (1 : Matrix a a ℂ)) B 0 (-(D*B)) := by
    simp [L,R,Matrix.fromBlocks_multiply,dbd,bd]
  have small : (-(D*B)).charpoly =
      X^Fintype.card a * (X - C (-2:ℂ))^Fintype.card a := by
    have e := Matrix.charpoly_mul_comm' (-D) B
    rw [Matrix.neg_mul,Matrix.mul_neg,bd,← neg_smul,scalar_char,size,pow_add,mul_assoc] at e
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e
  rw [← x,Matrix.charpoly_mul_comm,y,Matrix.charpoly_fromBlocks_zero₂₁,small,scalar_char]
  ring

theorem prove_claim_20 : Audit.A4336.claim_20 := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  rw [← Matrix.charpoly_reindex (orderParts n).symm,necklace_blocks hn,
    block_char _ cross_sq (by simp),Fintype.card_fin]
  have p : (X - C (2:ℂ))^n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have q : (X - C (-2:ℂ))^n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have a := mul_ne_zero (pow_ne_zero n X_ne_zero) p
  rw [roots_mul (mul_ne_zero a q),roots_mul a,roots_X_pow,roots_pow,roots_pow,
    roots_X_sub_C,roots_X_sub_C]
  simp [Multiset.nsmul_singleton]

def ringPos : RingIndex n → ℕ
  | .inl i => i.val
  | .inr i => 2*i.val + 1

def ringHeight (u : RingIndex n) : ℕ := min (ringPos u) (2*n - ringPos u)

theorem nearby_arc (hn : 3 ≤ n) {u v : RingIndex n} (arc : necklaceE n u v) :
    ringHeight v ≤ ringHeight u + 1 ∧ ringHeight u ≤ ringHeight v + 1 := by
  let : NeZero (2*n) := ⟨by omega⟩
  rcases u with i|i
  · rcases v with j|j
    · rw [arcs_base hn] at arc
      subst j
      simp only [ringHeight,ringPos,Fin.val_add_eq_ite,Fin.val_one',
        Nat.mod_eq_of_lt (show 1 < 2*n by omega)]
      split <;> omega
    simp only [ringHeight,ringPos]
    change (necklaceE n (.inl i) (.inr j)) at arc
    simp [necklaceE,show 0 < n by omega] at arc
    by_cases e : 2*j.val+2 < 2*n
    · rw [Nat.mod_eq_of_lt e] at arc
      omega
    rw [show 2*j.val+2 = 2*n by omega,Nat.mod_self] at arc
    omega
  exact (arcs_back hn i _ arc).elim

theorem height_length (hn : 3 ≤ n) {u v : RingIndex n}
    (p : (underlyingGraph (necklaceE n)).Walk u v) :
    ringHeight v ≤ ringHeight u + p.length := by
  induction p with
  | nil => simp
  | @cons i j k a p ih =>
    have link : ringHeight j ≤ ringHeight i + 1 := by
      rcases a.2 with h|h
      · exact (nearby_arc hn h).1
      exact (nearby_arc hn h).2
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem along_ring (hn : 3 ≤ n) (i : ℕ) (hi : i < 2*n) :
    (underlyingGraph (necklaceE n)).Reachable (.inl ⟨0,by omega⟩) (.inl ⟨i,hi⟩) := by
  let : NeZero (2*n) := ⟨by omega⟩
  induction i with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ i ih =>
    let x : Fin (2*n) := ⟨i,by omega⟩
    let y : Fin (2*n) := ⟨i+1,hi⟩
    have e : y = x+1 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt hi]
    have a : (underlyingGraph (necklaceE n)).Adj (.inl x) (.inl y) := by
      refine ⟨?_,Or.inl ((arcs_base hn _ _).mpr e)⟩
      simp [x,y]
    exact (ih (by omega)).trans a.reachable

-- Two antipodal cycle vertices are separated by at least n steps.
theorem prove_claim_21 : Audit.A4336.claim_21 := by
  intro k
  refine ⟨k,?_⟩
  intro n kn hn
  constructor
  · rw [prove_claim_20 n hn]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have set_eq :
        (Multiset.replicate (m+1) (0:ℂ) + Multiset.replicate (m+1) 2 +
          Multiset.replicate (m+1) (-2)).toFinset = {0,2,-2} := by
      ext z
      simp [show m ≠ 0 by omega]
    rw [set_eq]
    norm_num
  let u : RingIndex n := .inl ⟨0,by omega⟩
  let v : RingIndex n := .inl ⟨n,by omega⟩
  refine ⟨u,v,?_⟩
  obtain ⟨p,e⟩ := (along_ring hn n (by omega)).exists_walk_length_eq_dist
  have lower := height_length hn p
  change ringHeight v ≤ ringHeight u + p.length at lower
  have hu : ringHeight u = 0 := by simp [ringHeight,ringPos,u]
  have hv : ringHeight v = n := by simp [ringHeight,ringPos,v]; omega
  rw [hu,hv,zero_add] at lower
  exact kn.trans (lower.trans e.le)

end Sub.S7756
