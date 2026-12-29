import Mathlib
import Audit.A9077

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10910

open Audit.A9077 Finset
open scoped Classical

noncomputable def actionD7 {n : ℕ} {R : Type} [AddCommMonoid R]
    (G : SimpleGraph (Fin n)) (x : Fin n → R) (i : Fin n) : R :=
  ∑ j, if G.Adj i j then x j else 0

theorem eqActionD7 {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℂ) (i : Fin n) :
    (Matrix.toLin' (G.adjMatrix ℂ) x) i = actionD7 G x i := by
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,SimpleGraph.adjMatrix_apply,
    ite_mul,one_mul,zero_mul,actionD7]

theorem weightedD7 {n : ℕ} (G : SimpleGraph (Fin n)) (w y : Fin n → ℝ) :
    (∑ i, w i * actionD7 G y i) = ∑ j, actionD7 G w j * y j := by
  simp only [actionD7,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  by_cases h : G.Adj i j
  · simp [h,h.symm]
  simp [h,show ¬ G.Adj j i from fun e => h e.symm]

theorem radiusD7 {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) (hr : 0 ≤ r)
    (w : Fin n → ℝ) (pos : ∀ i, 0 < w i) (up : ∀ i, actionD7 G w i ≤ r*w i)
    (v : Fin n → ℝ) (nz : ∃ i, v i ≠ 0) (eig : ∀ i, actionD7 G v i = r*v i) :
    graphRadius G = r := by
  unfold graphRadius
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(r:ℂ),?_,by simp [abs_of_nonneg hr]⟩
    rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=fun i => (v i:ℂ))
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
    constructor
    · funext i
      rw [eqActionD7,Pi.smul_apply,smul_eq_mul,←Complex.ofReal_mul,←eig]
      simp [actionD7,Complex.ofReal_sum,apply_ite]
    obtain ⟨i,h⟩ := nz
    exact Function.ne_iff.mpr ⟨i,by simpa using h⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Module.End.hasEigenvector_iff.mp hx).2
  let y := fun j => ‖x j‖
  have py (j) : 0 ≤ y j := norm_nonneg _
  have p : 0 < ∑ j, w j * y j := by
    refine sum_pos' (fun j _ => mul_nonneg (pos j).le (py j)) ⟨i,mem_univ _,?_⟩
    exact mul_pos (pos i) (norm_pos_iff.mpr hi)
  have bound (j) : ‖z‖ * y j ≤ actionD7 G y j := by
    have a := congrFun hx.apply_eq_smul j
    rw [eqActionD7,Pi.smul_apply,smul_eq_mul] at a
    unfold y
    rw [←norm_mul,←a]
    unfold actionD7
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun k _ => by split <;> simp)))
  apply le_of_mul_le_mul_right _ p
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ j, w j * actionD7 G y j := by
      refine sum_le_sum (fun j _ => ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound j) (pos j).le
    _ = _ := weightedD7 G w y
    _ ≤ _ := by
      refine sum_le_sum (fun j _ => ?_)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (up j) (py j)

noncomputable def blockD7 {n : ℕ} (q : ℕ) (a b : ℝ) (j : Fin n) :=
  if j.val < q then a else b

theorem countsD7 {n q : ℕ} (h : q < n) (a b : ℝ) :
    (∑ j : Fin n, if j.val < q then a else 0) = (q:ℝ)*a ∧
    (∑ j : Fin n, if j.val < q then 0 else b) = ((n:ℝ)-q)*b := by
  have A : (univ.filter fun j : Fin n => j.val < q) = Iio (⟨q,h⟩ : Fin n) := by
    ext; simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
  have B : (univ.filter fun j : Fin n => ¬j.val < q) = Ici (⟨q,h⟩ : Fin n) := by
    ext; simp only [mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def,not_lt]
  constructor
  · rw [←sum_filter,A,sum_const,Fin.card_Iio,nsmul_eq_mul]
  · simp_rw [←ite_not _ b (0:ℝ)]
    rw [←sum_filter,B,sum_const,Fin.card_Ici,nsmul_eq_mul,Nat.cast_sub h.le]

theorem actSplitD7 {n q : ℕ} (h : q < n) (a b : ℝ) (i : Fin n) :
    actionD7 (splitGraph n q) (blockD7 q a b) i =
    blockD7 q (((q:ℝ)-1)*a + ((n:ℝ)-q)*b) (q*a) i := by
  obtain ⟨u,v⟩ := countsD7 h a b
  by_cases l : i.val < q
  · have target : actionD7 (splitGraph n q) (blockD7 q a b) i +
        (∑ j : Fin n, if i=j then a else 0) =
        (∑ j : Fin n, if j.val < q then a else 0) +
        (∑ j : Fin n, if j.val < q then 0 else b) := by
      unfold actionD7
      rw [← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      by_cases eq : i = j
      · subst j; simp [splitGraph,l]
      by_cases m : j.val < q <;> simp [splitGraph,blockD7,l,m,eq]
    rw [u,v] at target
    simp only [sum_ite_eq,mem_univ,ite_true] at target
    rw [blockD7,ite_eq_left l]
    linarith
  rw [blockD7,ite_eq_right l,←u]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases eq : i = j
  · subst j; simp [splitGraph,l]
  by_cases m : j.val < q <;> simp [splitGraph,blockD7,l,m,eq]

theorem actComplD7 {n q : ℕ} (h : q < n) (a b : ℝ) (i : Fin n) :
    actionD7 (splitGraph n q)ᶜ (blockD7 q a b) i =
    blockD7 q 0 (((n:ℝ)-q-1)*b) i := by
  by_cases l : i.val < q
  · rw [blockD7,ite_eq_left l]
    apply sum_eq_zero
    intro j _
    by_cases eq : i = j <;> simp [splitGraph,SimpleGraph.compl_adj,l,eq]
  have target : actionD7 (splitGraph n q)ᶜ (blockD7 q a b) i +
      (∑ j : Fin n, if i=j then b else 0) = ∑ j : Fin n, if j.val < q then 0 else b := by
    unfold actionD7
    rw [←sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases eq : i = j
    · subst j; simp [splitGraph,l]
    by_cases m : j.val < q <;> simp [SimpleGraph.compl_adj,splitGraph,blockD7,l,m,eq]
  rw [(countsD7 h a b).2] at target
  simp only [sum_ite_eq,mem_univ,ite_true] at target
  rw [blockD7,ite_eq_right l]
  linarith

theorem spectralD7 {n q : ℕ} (hq : 1 ≤ q) (h : q < n) :
    graphRadius (splitGraph n q) + graphRadius (splitGraph n q)ᶜ =
    (2*(n:ℝ)-3-q+Real.sqrt (((q:ℝ)-1)^2+4*q*((n:ℝ)-q)))/2 := by
  let D := ((q:ℝ)-1)^2+4*q*((n:ℝ)-q)
  let r := ((q:ℝ)-1+Real.sqrt D)/2
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q:ℝ) := by linarith
  have delta : 1 ≤ (n:ℝ)-q := by
    have : (q:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith
  have dp : 0 < D := by
    have : 0 < (n:ℝ)-q := by linarith
    unfold D
    positivity
  have rp : 0 < r := by unfold r; linarith [Real.sqrt_pos_of_pos dp]
  have eq : r*r = ((q:ℝ)-1)*r + ((n:ℝ)-q)*q := by
    unfold r
    have e := Real.sq_sqrt dp.le
    unfold D at *
    linarith only [e]
  have one : graphRadius (splitGraph n q) = r := by
    let x : Fin n → ℝ := blockD7 q r q
    have xp (i : Fin n) : 0 < x i := by
      unfold x blockD7
      split <;> assumption
    have eig (i : Fin n) : actionD7 (splitGraph n q) x i = r*x i := by
      unfold x
      rw [actSplitD7 h]
      unfold blockD7
      split <;> linarith only [eq]
    exact radiusD7 _ _ rp.le x xp (fun i => (eig i).le) x
      ⟨⟨q,h⟩,(xp _).ne'⟩ eig
  have two : graphRadius (splitGraph n q)ᶜ = (n:ℝ)-q-1 := by
    refine radiusD7 _ _ (by linarith) (blockD7 q 1 1) ?_ ?_ (blockD7 q 0 1) ?_ ?_
    · intro i
      simp [blockD7]
    · intro i
      rw [actComplD7 h]
      unfold blockD7
      split <;> linarith
    · exact ⟨⟨q,h⟩,by simp [blockD7]⟩
    · intro i
      rw [actComplD7 h]
      unfold blockD7
      split <;> ring
  rw [one,two]
  unfold r D
  ring

theorem tieD7 {n : ℕ} (hn : 3 ≤ n) (modulo : n%3=2) :
    rho0 n = graphRadius (splitGraph n ((n+2)/3)) + graphRadius (splitGraph n ((n+2)/3))ᶜ := by
  unfold rho0
  let a : ℝ := ((n/3:ℕ):ℝ)
  have p : 0 ≤ a := Nat.cast_nonneg _
  have form : (n:ℝ) = 3*a+2 := by
    unfold a
    exact_mod_cast (show n = 3*(n/3)+2 by omega)
  have alt : (((n+2)/3:ℕ):ℝ) = a+1 := by
    unfold a
    exact_mod_cast (show (n+2)/3 = n/3+1 by omega)
  rw [spectralD7 (q:=n/3) (by omega) (by omega),spectralD7 (q:=(n+2)/3) (by omega) (by omega)]
  rw [alt]
  have u : (a-1)^2+4*a*((n:ℝ)-a)=(3*a+1)^2 := by rw [form]; ring
  have v : (a+1-1)^2+4*(a+1)*((n:ℝ)-(a+1))=(3*a+2)^2 := by rw [form]; ring
  rw [u,v,Real.sqrt_sq (by linarith : 0 ≤ 3*a+1),Real.sqrt_sq (by linarith : 0 ≤ 3*a+2)]
  change (2*(n:ℝ)-3-a+(3*a+1))/2 = _
  ring

theorem discD7 (n : ℕ) :
    (((n/3:ℕ):ℝ)-1)^2 + 4*((n/3:ℕ):ℝ)*((n:ℝ)-((n/3:ℕ):ℝ)) =
    ((2*(n:ℝ)-1)/3+((n/3:ℕ):ℝ))^2 + 8*(if n%3=2 then (0:ℝ) else 1)/9 := by
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
  · have e : (n:ℝ) = 3*((n/3:ℕ):ℝ) := by exact_mod_cast (show n = 3*(n/3) by omega)
    rw [ite_eq_right (by omega : ¬ n%3=2),e]
    ring
  · have e : (n:ℝ) = 3*((n/3:ℕ):ℝ)+1 := by exact_mod_cast (show n = 3*(n/3)+1 by omega)
    rw [ite_eq_right (by omega : ¬ n%3=2),e]
    ring
  · have e : (n:ℝ) = 3*((n/3:ℕ):ℝ)+2 := by exact_mod_cast (show n = 3*(n/3)+2 by omega)
    rw [ite_eq_left h,e]
    ring

-- [REPAIR] DEFINITION_CORRECTION L496,L500-509: L496 prints only the radius of
-- the split graph in the definition of rho0. The frozen statement uses the sum
-- of that radius and the radius of its complement. This is the quantity in
-- Proposition 4.3 and its formula, obtained by adding both values from L491.
-- The order restriction n >= 3 applies throughout the paper by L94.
theorem resultR7 : Audit.A9077.claim_7 := by
  intro n hn
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro q h
    rcases h with rfl | ⟨m,rfl⟩
    · rfl
    · exact tieD7 hn m
  · unfold rho0
    rw [spectralD7 (by omega) (by omega),discD7]
  · let a := (2*(n:ℝ)-1)/3+((n/3:ℕ):ℝ)
    let k : ℝ := if n%3=2 then 0 else 1
    have p : 0 ≤ k := by unfold k; split <;> norm_num
    have h : a ≤ Real.sqrt (a^2+8*k/9) := by
      apply (le_abs_self a).trans
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    unfold a k at h
    linarith only [h]

open Audit.A9077 Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}

theorem bothE8 (h : inSStar A) : inSStar (revComp A) := by
  obtain ⟨hn,bit,diag,top,bot,down⟩ := h
  refine ⟨hn,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [revComp,Matrix.of_apply]
    split <;> omega
  · intro i
    simp [revComp]
  · intro i j hi hj
    obtain ⟨x,y⟩ := bot (Fin.rev j) (Fin.rev i) (by rw [Fin.val_rev];omega)
      (by rw [Fin.val_rev];omega)
    have ne : i ≠ j := by omega
    simp [revComp,ne,ne.symm,x,y]
  · intro i j hi hj
    obtain ⟨x,y⟩ := top (Fin.rev j) (Fin.rev i) (by rw [Fin.val_rev];omega)
      (by rw [Fin.val_rev];omega)
    have ne : i ≠ j := by omega
    simp [revComp,ne,ne.symm,x,y]
  intro i j u v eq a b ne
  have ij : i ≠ j := by
    rintro rfl
    simp [revComp] at eq

  rcases bit (Fin.rev v) (Fin.rev u) with z|o
  · simp [revComp,ne,z]
  have contra := down _ _ (Fin.rev j) (Fin.rev i) o
    (by simp only [Fin.val_rev];omega) (by simp only [Fin.val_rev];omega)
    (fun e => ij (Fin.rev_injective e.symm))
  simp [revComp,ij,contra] at eq

theorem prefixE8 (A : Matrix (Fin n) (Fin n) ℕ) {k : ℕ} (hk : k < n) :
    prefixRowSum A (k+1) = prefixRowSum A k + rowSum A ⟨k,hk⟩ := by
  have e : (univ.filter fun i : Fin n => i.val < k+1) =
      insert ⟨k,hk⟩ (univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [prefixRowSum,prefixRowSum,e,sum_insert (by simp),add_comm]

theorem paramE8 (h : inSStar A) :
    1 ≤ paramC A ∧ paramC A < n ∧ 1 ≤ paramS A ∧
    prefixRowSum A (paramC A) = paramC A*(paramC A-1)+paramS A ∧
    prefixRowSum A (paramC A+1) = paramC A*(paramC A-1)+paramS A+paramV A := by
  have hn := h.1
  have lim (i : Fin n) : rowSum A i ≤ n-1 := by
    have z : rowSum A i + 1 ≤ n := by
      rw [rowSum,← Fintype.sum_ite_eq i (fun _ => (1:ℕ)),←sum_add_distrib]
      calc
        _ ≤ ∑ _j : Fin n, 1 := by
          apply sum_le_sum
          intro j _
          by_cases eq : i = j
          · subst j; simp [h.2.2.1]
          have := h.2.1 i j
          rw [ite_eq_right eq]
          omega
        _ = _ := by simp
    omega
  let T := (Icc 1 n).filter fun k => k*(k-1) < prefixRowSum A k
  have non : T.Nonempty := by
    refine ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,?_⟩⟩
    have k : 0 < n := by omega
    rw [prefixE8 A k]
    have eq := (h.2.2.2.1 ⟨0,k⟩ ⟨1,by omega⟩ rfl rfl).1
    have le := single_le_sum (f:=fun i => A ⟨0,k⟩ i) (fun _ _ => Nat.zero_le _)
      (mem_univ (⟨1,by omega⟩ : Fin n))
    unfold rowSum
    omega
  have mem : paramC A ∈ T := by
    obtain ⟨k,m,u⟩ := exists_mem_eq_sup T non id
    change paramC A = k at u
    exact u.symm ▸ m
  obtain ⟨u,w⟩ := mem_filter.mp mem
  obtain ⟨pos,le⟩ := mem_Icc.mp u
  have lt : paramC A < n := by
    by_contra! no
    rw [le_antisymm le no,prefixRowSum] at w
    apply w.not_ge
    refine (sum_le_sum (g:=fun _ => n-1) (fun i _ => lim i)).trans ?_
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    simp
  refine ⟨pos,lt,?_,?_,?_⟩
  · unfold paramS;omega
  · unfold paramS;omega
  rw [prefixE8 A lt,paramV,dite_eq_left lt,paramS]
  omega

theorem cutCountE8 {k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  rcases hk.eq_or_lt with rfl|lt
  · simp
  have e : (univ.filter fun i : Fin n => i.val < k) = Iio (⟨k,lt⟩ : Fin n) := by
    ext i; simp [Fin.lt_def]
  exact e ▸ Fin.card_Iio _

theorem tailCountE8 {k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n => k ≤ i.val).card = n-k := by
  have x := card_filter_add_card_filter_not (s:=univ) (fun i : Fin n => i.val < k)
  simp only [cutCountE8 hk,card_univ,Fintype.card_fin,not_lt] at x
  omega

theorem prefixFormE8 (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) :
    prefixRowSum A k = ∑ i, ∑ j, if i.val < k then A i j else 0 := by
  rw [prefixRowSum,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases lt : i.val < k <;> simp [lt,rowSum]

theorem reverseFormE8 (A : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) :
    prefixRowSum (revComp A) l =
    ∑ i : Fin n, ∑ j : Fin n, if n-l ≤ j.val then revComp A j.rev i.rev else 0 := by
  rw [prefixFormE8,←Equiv.sum_comp Fin.revPerm,sum_comm (f:=fun (i j : Fin n) =>
    if n-l ≤ j.val then revComp A j.rev i.rev else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [←Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply]
  simp only [show j.rev.val < l ↔ n-l ≤ j.val by rw [Fin.val_rev];omega]

def cellE8 (A : Matrix (Fin n) (Fin n) ℕ) (k l : ℕ) (i j : Fin n) :=
  (if i.val < k then A i j else 0) +
  (if n-l ≤ j.val then revComp A j.rev i.rev else 0) +
  (if i = j then 1 else 0) +
  (if k ≤ i.val then if j.val < n-l then 1 else 0 else 0)

theorem sumCellE8 (A : Matrix (Fin n) (Fin n) ℕ) {k : ℕ} (hk : k ≤ n) (l : ℕ) :
    (∑ i, ∑ j, cellE8 A k l i j) =
    prefixRowSum A k + prefixRowSum (revComp A) l + n + (n-k)*(n-l) := by
  have r (i : Fin n) :
      (∑ j : Fin n, if k ≤ i.val then if j.val < n-l then (1:ℕ) else 0 else 0) =
      if k ≤ i.val then n-l else 0 := by
    by_cases hi : k ≤ i.val
    · simp only [hi,ite_true,←card_filter,cutCountE8 (Nat.sub_le n l)]
    simp [hi]
  simp only [cellE8,sum_add_distrib,←prefixFormE8,←reverseFormE8,r,Fintype.sum_ite_eq]
  rw [←sum_filter]
  simp only [sum_const,tailCountE8 hk,smul_eq_mul,card_univ,Fintype.card_fin,mul_one]

theorem cellLeE8 (h : inSStar A) {k l : ℕ} (cover : n ≤ k+l) (i j : Fin n) :
    cellE8 A k l i j ≤ 1 := by
  have b := h.2.1 i j
  by_cases same : i = j
  · subst j
    simp only [cellE8,h.2.2.1,revComp,Matrix.of_apply,ite_true]
    split_ifs <;> omega
  have ne := Fin.rev_injective.ne (Ne.symm same)
  simp only [cellE8,revComp,Matrix.of_apply,ite_eq_right ne,ite_eq_right same,Fin.rev_rev]
  split_ifs <;> omega

theorem countRowsE8 (h : inSStar A) {k l : ℕ} (hk : k ≤ n) (cover : n ≤ k+l) :
    prefixRowSum A k + prefixRowSum (revComp A) l + n + (n-k)*(n-l) ≤ n*n := by
  rw [←sumCellE8 A hk l]
  exact (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => cellLeE8 h cover i j))).trans_eq (by simp)

theorem colE8 (h : inSStar A) (b : Fin n) :
    rowSum (revComp A) b =
      (univ.filter fun i : Fin n => i ≠ b.rev ∧ A i b.rev = 0).card := by
  rw [rowSum,←Equiv.sum_comp Fin.revPerm,card_filter]
  refine sum_congr rfl fun i _ => ?_
  have eq : b = i.rev ↔ i = b.rev := by
    constructor
    · intro e;rw [e,Fin.rev_rev]
    intro e;rw [e,Fin.rev_rev]
  simp only [Fin.revPerm_apply,revComp,Matrix.of_apply,Fin.rev_rev,eq]
  have bit := h.2.1 i b.rev
  split_ifs <;> grind

theorem filledE8 (h : inSStar A) (b : Fin n) {k : ℕ} (hk : k ≤ n)
    (gap : b.rev.val < k) (hv : rowSum (revComp A) b = n-k) :
    ∀ i : Fin n, (i.val < k → i ≠ b.rev → A i b.rev = 1) ∧
      (k ≤ i.val → A i b.rev = 0) := by
  let S := univ.filter fun i : Fin n => i ≠ b.rev ∧ A i b.rev = 0
  let T := univ.filter fun i : Fin n => k ≤ i.val
  have hc : S.card = T.card := (colE8 h b).symm.trans (hv.trans (tailCountE8 hk).symm)
  have sub : S ⊆ T := by
    intro x hx
    obtain ⟨ne,zero⟩ := (mem_filter.mp hx).2
    by_contra no
    have e : x.val < k := by simpa [T] using no
    have sup : T ⊆ S := by
      intro i hi
      have a := (mem_filter.mp hi).2
      have xle : x.val ≤ i.val := e.le.trans a
      refine mem_filter.mpr ⟨mem_univ _,by omega,?_⟩
      rcases h.2.1 i b.rev with z|o
      · exact z
      have := h.2.2.2.2.2 _ _ _ _ o xle (le_refl _) ne
      omega
    exact no (eq_of_subset_of_card_le sup hc.le ▸ hx)
  have eq := eq_of_subset_of_card_le sub hc.ge
  intro i
  constructor
  · intro a ne
    rcases h.2.1 i b.rev with z|o
    · exact (a.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,ne,z⟩))).2).elim
    exact o
  intro a
  have m : i ∈ S := by rw [eq];exact mem_filter.mpr ⟨mem_univ _,a⟩
  exact (mem_filter.mp m).2.2

theorem cellEqE8 (h : inSStar A) (b : Fin n) {k : ℕ} (hk : k ≤ n)
    (cover : n < k+b.val) (hv : rowSum (revComp A) b = n-k) (i j : Fin n) :
    cellE8 A k b.val i j = 1 := by
  have gap : b.rev.val < k := by rw [Fin.val_rev];omega
  have full := filledE8 h b hk gap hv
  have bit := h.2.1 i j
  by_cases same : i = j
  · subst j
    simp only [cellE8,h.2.2.1,revComp,Matrix.of_apply,ite_true]
    split_ifs <;> omega
  have ne := Fin.rev_injective.ne (Ne.symm same)
  have top (a : i.val < k) (left : j.val < n-b.val) : A i j = 1 := by
    let z : Fin n := ⟨k-1,by omega⟩
    have ante : z.val < k := by simp [z];omega
    have zn : z ≠ b.rev := by simp only [z,Ne,Fin.ext_iff,Fin.val_rev];omega
    exact h.2.2.2.2.2 _ _ _ _ ((full z).1 ante zn)
      (by change i.val ≤ k-1;omega) (by rw [Fin.val_rev];omega) same
  have bot (a : k ≤ i.val) (right : n-b.val ≤ j.val) : A i j = 0 := by
    rcases bit with z|o
    · exact z
    have u := (full i).2 a
    have w := h.2.2.2.2.2 i j i b.rev o le_rfl (by rw [Fin.val_rev];omega) (by omega)
    omega
  simp only [cellE8,revComp,Matrix.of_apply,ite_eq_right ne,ite_eq_right same,Fin.rev_rev]
  split_ifs <;> grind

theorem boundE8 {c d s t N : ℝ} (hn : 3 ≤ N) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h : c*(c-1)+s + (d*(d-1)+t) + N + (N-c)*(N-d) ≤ N*N) :
    c+d < 4*N/3 + 1/3 := by
  by_contra! high
  have up : 0 ≤ 3/4 * ((c+d)+(4*N/3+1/3)) - (N+1) := by linarith
  linarith only [h,hs,ht,sq_nonneg (c-d),mul_nonneg (sub_nonneg.mpr high) up]

-- [REPAIR] PROOF_COMPLETION L523-524,L540-559: no fixed orientation is
-- needed. In addition to the first c+1 rows count the first c rows alone,
-- both times using the last barred c columns for the opposite matrix.
theorem resultR8 : Audit.A9077.claim_8 := by
  intro n A h big
  obtain ⟨cp,cl,sp,ce,ce'⟩ := paramE8 h
  obtain ⟨dp,dl,tp,de,_⟩ := paramE8 (bothE8 h)
  have c : paramC A+1 ≤ n := cl
  have b := countRowsE8 h c (l:=paramC (revComp A)) (by omega)
  have z := countRowsE8 h cl.le big
  have eq (v : paramV (revComp A) = n - paramC A - 1) :
      prefixRowSum A (paramC A+1) + prefixRowSum (revComp A) (paramC (revComp A)) +
      n + (n-(paramC A+1))*(n-paramC (revComp A)) = n*n := by
    let j : Fin n := ⟨paramC (revComp A),dl⟩
    rw [paramV,dite_eq_left dl] at v
    have start : n < paramC A+1+j.val := by change n < _ + paramC (revComp A);omega
    have edge : rowSum (revComp A) j = n-(paramC A+1) := by
      rw [← Nat.sub_sub]
      exact v
    rw [←sumCellE8 A c _]
    have all (i k : Fin n) : cellE8 A (paramC A+1) (paramC (revComp A)) i k = 1 :=
      cellEqE8 h j c start edge i k
    simp [all]
  rw [ce',de] at b
  rw [ce,de] at z
  have bc := (Nat.cast_le (α:=ℝ)).mpr b
  have zc := (Nat.cast_le (α:=ℝ)).mpr z
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub cp,Nat.cast_sub dp,
    Nat.cast_sub c,Nat.cast_sub cl.le,Nat.cast_sub dl.le,Nat.cast_one] at bc zc
  refine ⟨?_,?_,boundE8 (by exact_mod_cast h.1)
    (by exact_mod_cast sp) (by exact_mod_cast tp) zc⟩
  · linarith only [bc]
  intro v
  have e := eq v
  rw [ce',de] at e
  have ec := congrArg Nat.cast (α:=ℕ) (β:=ℝ) e
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub cp,Nat.cast_sub dp,
    Nat.cast_sub c,Nat.cast_sub dl.le,Nat.cast_one] at ec
  linarith only [ec]

-- [REPAIR] DEFINITION_CORRECTION L496,L500-509,L574-577: rho0 denotes the
-- sum for the split graph and its complement, as in the bound used in L574.
theorem resultR9 : Audit.A9077.claim_9 := by
  intro n A h lb
  have hn := h.1
  obtain ⟨_,eq,ine⟩ := resultR7 n hn
  have low : 4*n ≤ 3*(paramC A + paramC (revComp A)) + 5 := by
    have r := ine.trans (eq.symm.le.trans lb)
    exact_mod_cast (show (4:ℝ)*n ≤ 3*((paramC A:ℝ) + paramC (revComp A)) + 5 by linarith only [r])
  have hn' : n ≤ paramC A + paramC (revComp A) := by omega
  obtain ⟨_,_,up⟩ := resultR8 n A h hn'
  have bound : 3*(paramC A+paramC (revComp A)) < 4*n+1 := by
    exact_mod_cast (show (3:ℝ)*((paramC A:ℝ)+paramC (revComp A)) < 4*n+1 by linarith only [up])
  omega

open Audit.A9077

theorem totalE13 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    (large : (4*(n:ℝ)-5)/3 ≤ (paramC A:ℝ) + paramC (revComp A)) :
    n ≤ paramC A + paramC (revComp A) := by
  have r : 4*(n:ℝ) ≤ 3*((paramC A:ℝ) + paramC (revComp A)) + 5 := by linarith
  have k : 4*n ≤ 3*(paramC A + paramC (revComp A)) + 5 := by exact_mod_cast r
  have := h.1
  omega

theorem castsE13 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    (v : paramV A = n - paramC (revComp A))
    (w : paramV (revComp A) = n - paramC A - 1) :
    (paramV A : ℝ) = (n:ℝ) - paramC (revComp A) ∧
    (paramV (revComp A) : ℝ) = (n:ℝ) - paramC A - 1 := by
  have a := (paramE8 h).2.1
  have b := (paramE8 (bothE8 h)).2.1
  rw [v,w,Nat.cast_sub b.le,Nat.cast_sub (by omega : 1 ≤ n-paramC A),Nat.cast_one,
    Nat.cast_sub a.le]
  exact ⟨rfl,rfl⟩

theorem positiveE13 {c d N x : ℝ} (hn : 3 ≤ N) (up : c+d ≤ 2*N)
    (large : (4*N-5)/3 ≤ c+d) (hx : (4*N-5)/3 ≤ x) :
    0 < (2*x-(N-d)-(N-c-1)+2)^2 -
      (3/2*(c+d)^2-(2*N-1)*(c+d) + 2*N^2-2*N+1-1/2*(c-d)^2-(c-d)) := by
  let t := (4*N-5)/3
  have u : 0 ≤ 2*t-(N-d)-(N-c-1)+2 := by
    unfold t
    linarith
  have lower : 2*t-(N-d)-(N-c-1)+2 ≤ 2*x-(N-d)-(N-c-1)+2 := by
    unfold t
    linarith
  have diff : 0 ≤ (10*N-5)/3 - ((c+d)+t)/2 := by
    unfold t
    linarith
  have pt : 0 ≤ ((c+d)-t) * ((10*N-5)/3 - ((c+d)+t)/2) :=
    mul_nonneg (sub_nonneg.mpr large) diff
  have pp := pow_le_pow_left₀ u lower 2
  unfold t at pt pp
  linarith only [pt,pp,sq_nonneg (c-d+1),mul_pos (by linarith : 0 < N) (by linarith : 0 < N-2)]

-- [REPAIR] SAFE_GENERALIZATION L611-614,L688-712: no restriction to the
-- five congruence cases is needed. We prove the estimates on the entire
-- domain of the printed lemma, including its lower endpoint.
theorem resultR13 : Audit.A9077.claim_13 := by
  intro n A h large v w
  have a := (paramE8 h).2.1
  have b := (paramE8 (bothE8 h)).2.1
  obtain ⟨vc,wc⟩ := castsE13 h v w
  have se := (resultR8 n A h (totalE13 h large)).2.1 w
  rw [vc] at se
  have e : paramE A + paramF A =
      3/2*((paramC A:ℝ)+paramC (revComp A))^2 -
        (2*(n:ℝ)-1)*((paramC A:ℝ)+paramC (revComp A)) +
        2*(n:ℝ)^2-2*n+1-1/2*((paramC A:ℝ)-paramC (revComp A))^2 -
        ((paramC A:ℝ)-paramC (revComp A)) := by
    unfold paramF paramE
    rw [vc,wc]
    linarith only [se]
  refine ⟨e,?_⟩
  intro x hx
  rw [vc,wc,e]
  exact positiveE13 (by exact_mod_cast h.1)
    (by exact_mod_cast (show paramC A+paramC (revComp A) ≤ 2*n by omega)) large hx

theorem compareE14 {x y u t : ℝ} (pos : 0 ≤ x) (lt : x < y) (p : 0 < x^2-u) :
    x^2*(x^2-2*u)+t < y^2*(y^2-2*u)+t := by
  have k := pow_lt_pow_left₀ lt pos (show (2:ℕ) ≠ 0 by decide)
  have r : 0 < x^2+y^2-2*u := by linarith
  linarith only [mul_pos (sub_pos.mpr k) r]

-- [REPAIR] PROOF_COMPLETION L715-724: compare two values by factoring the
-- quartic difference, using precisely the positive quantities in the proof.
-- As in Lemma 6.3, no congruence restriction is needed.
theorem resultR14 : Audit.A9077.claim_14 := by
  intro n A h large v w x hx y _ lt
  have le : (4*(n:ℝ)-5)/3 ≤ x := hx
  have hn : (3:ℝ) ≤ n := by exact_mod_cast h.1
  obtain ⟨vc,wc⟩ := castsE13 h v w
  have pos : 0 ≤ 2*x-(paramV A:ℝ)-paramV (revComp A)+2 := by
    rw [vc,wc]
    linarith
  have p := (resultR13 n A h large v w).2 x le
  unfold polyG
  exact compareE14 pos (by linarith) p

open Audit.A9077 Finset

theorem rowLo11E {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {i j k : Fin n} (o : A i j = 1) (le : k.val ≤ i.val) :
    j.val ≤ rowSum A k ∧ (j.val < k.val → j.val+1 ≤ rowSum A k) := by
  let S := univ.filter (fun z : Fin n => z.val < j.val+1)
  have eq : (∑ _z ∈ S, 1) = j.val+1 := by
    rw [sum_const,smul_eq_mul,mul_one]
    exact cutCountE8 j.isLt
  have u (z) (hz : z ∈ S) (ne : k ≠ z) : A k z = 1 :=
    h.2.2.2.2.2 i j k z o le (Nat.lt_succ_iff.mp (mem_filter.mp hz).2) ne
  constructor
  · have ub : j.val+1 ≤ rowSum A k+1 := by
      rw [rowSum,←eq,← Fintype.sum_ite_eq k (fun _ => (1:ℕ)),←sum_add_distrib]
      refine le_trans ?_ (sum_le_sum_of_subset (subset_univ S))
      apply sum_le_sum
      intro z hz
      by_cases ne : k = z
      · subst z; simp
      rw [u z hz ne,ite_eq_right ne,add_zero,Fintype.sum_ite_eq]
    omega
  intro lt
  rw [rowSum,←eq]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ S))
  refine sum_le_sum fun z hz => le_of_eq (u z hz ?_).symm
  have := (mem_filter.mp hz).2
  omega

theorem cap11E {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) :
    prefixRowSum A (paramC A+1) ≤ (paramC A+1)*paramC A := by
  have lt := (paramE8 h).2.1
  by_contra! bad
  have imp : paramC A+1 ≤ paramC A := by
    change id (paramC A+1) ≤ _
    unfold paramC at *
    exact le_sup (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,lt⟩,by simpa using bad⟩)
  omega

theorem smallV11E {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) :
    paramV A ≤ paramC A ∧ paramS A + paramV A ≤ 2*paramC A ∧ phi A ≤ (paramC A:ℝ) := by
  obtain ⟨cp,cl,_,_,ce⟩ := paramE8 h
  have bound := cap11E h
  have v : paramV A ≤ paramC A := by
    let i : Fin n := ⟨paramC A,cl⟩
    have iv : i.val = paramC A := rfl
    have small (j : Fin n) (z : A i j = 1) : j.val < paramC A := by
      have low : (paramC A+1)*j.val ≤ prefixRowSum A (paramC A+1) := by
        let T := univ.filter fun k : Fin n => k.val < paramC A+1
        have sz : T.card = paramC A+1 := cutCountE8 cl
        calc
          _ = ∑ _k ∈ T, j.val := by rw [sum_const,smul_eq_mul,sz]
          _ ≤ _ := by
            refine sum_le_sum fun k hk => (rowLo11E h z ?_).1
            have := (mem_filter.mp hk).2
            omega
      have le := Nat.le_of_mul_le_mul_left (low.trans bound) (Nat.succ_pos _)
      refine lt_of_le_of_ne le ?_
      intro e
      have same : i = j := Fin.ext (iv.trans e.symm)
      rw [←same,h.2.2.1] at z
      contradiction
    rw [paramV,dite_eq_left cl]
    change rowSum A i ≤ _
    calc
      _ ≤ ∑ j : Fin n, if j.val < paramC A then 1 else 0 := by
        apply sum_le_sum
        intro j _
        rcases h.2.1 i j with z|z
        · rw [z];exact Nat.zero_le _
        rw [ite_eq_left (small j z),z]
      _ = _ := by rw [←card_filter,cutCountE8 cl.le]
  have sv : paramS A + paramV A ≤ 2*paramC A := by
    rw [ce] at bound
    have e : (paramC A+1)*paramC A = paramC A*(paramC A-1)+2*paramC A := by
      rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
      have := Nat.mul_le_mul_left (paramC A) cp
      omega
    omega
  refine ⟨v,sv,?_⟩
  have s : (paramS A:ℝ) + paramV A ≤ 2*(paramC A:ℝ) := by exact_mod_cast sv
  have lo : 0 ≤ (paramS A:ℝ) := Nat.cast_nonneg _
  have sq : Real.sqrt ((2*(paramC A:ℝ)-paramV A-1)^2+4*paramS A)
      ≤ 2*paramC A-paramV A+1 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  unfold phi
  linarith



open Audit.A9077 Finset
open scoped Classical

theorem symRowR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (i j : Fin n) (le : i.val ≤ j.val) : rowSum A j ≤ rowSum A i := by
  have eq : A i j = A j i := h.2.apply j i
  by_cases same : i = j
  · subst j; exact le_rfl
  have s : rowSum A j + A i j ≤ rowSum A i + A j i := by
    unfold rowSum
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq j (fun _ => A i j)]
    conv_rhs => rhs; rw [← Fintype.sum_ite_eq i (fun _ => A j i)]
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases a : i = k
    · subst k; simp [Ne.symm same,h.1.2.2.1]
    by_cases b : j = k
    · subst k; simp [same,h.1.2.2.1]
    rw [ite_eq_right a,ite_eq_right b]
    rcases h.1.2.1 j k with t|t
    · rw [t];omega
    rw [t,h.1.2.2.2.2.2 j k i k t le le_rfl a]
  omega

theorem quadraticR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) :
    (paramC A:ℝ) - 1 < phi A ∧
    (phi A - (paramV A:ℝ))*(phi A + 1) =
       (paramC A:ℝ)*((paramC A:ℝ)-1)+paramS A-(paramC A:ℝ)*(paramV A:ℝ) ∧
    (phi A = (paramC A:ℝ) ↔ paramS A + paramV A = 2*paramC A) := by
  obtain ⟨cp,_,sp,_⟩ := paramE8 h
  have sp' : 0 < (paramS A:ℝ) := by exact_mod_cast sp
  have vc : (paramV A:ℝ) ≤ paramC A := by exact_mod_cast (smallV11E h).1
  have cp' : 1 ≤ (paramC A:ℝ) := by exact_mod_cast cp
  let x := 2*(paramC A:ℝ)-paramV A-1
  have sq : (Real.sqrt (x^2+4*paramS A))^2 = x^2+4*paramS A :=
    Real.sq_sqrt (by positivity)
  have lo : x < Real.sqrt (x^2+4*paramS A) := Real.lt_sqrt_of_sq_lt (by linarith)
  have pos := Real.sqrt_nonneg (x^2+4*paramS A)
  unfold x at *
  unfold phi
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  constructor
  · intro e
    have r : Real.sqrt ((2*(paramC A:ℝ)-paramV A-1)^2+4*paramS A)
        = 2*(paramC A:ℝ)-paramV A+1 := by linarith
    rw [r] at sq
    have : (paramS A:ℝ)+paramV A = 2*(paramC A:ℝ) := by linarith
    exact_mod_cast this
  intro e
  have r : (paramS A:ℝ)+paramV A = 2*(paramC A:ℝ) := by exact_mod_cast e
  have t : (2*(paramC A:ℝ)-paramV A-1)^2+4*paramS A =
      (2*(paramC A:ℝ)-paramV A+1)^2 := by linarith
  rw [t,Real.sqrt_sq (by linarith)]
  ring

theorem phiPosR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) : 0 < phi A := by
  have cp : 1 ≤ (paramC A:ℝ) := by exact_mod_cast (paramE8 h).1
  linarith [(quadraticR h).1]

noncomputable def deltaR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℝ :=
  if i.val < paramC A then (rowSum A i:ℝ) - paramV A else 0

noncomputable def weightR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℝ :=
  phi A + 1 + deltaR A i

theorem deltaSumR (h : inSStar A) :
    ∑ i, deltaR A i = (phi A - (paramV A:ℝ))*(phi A + 1) := by
  obtain ⟨cp,cl,_,ep,_⟩ := paramE8 h
  have e : ∑ i ∈ univ.filter (fun i : Fin n => i.val < paramC A), (rowSum A i:ℝ) =
      (paramC A:ℝ)*((paramC A:ℝ)-1)+paramS A := by
    rw [←Nat.cast_sum,←prefixRowSum,ep,Nat.cast_add,Nat.cast_mul,Nat.cast_sub cp,Nat.cast_one]
  unfold deltaR
  rw [←sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,cutCountE8 cl.le,e,(quadraticR h).2.1]

theorem deltaBoundR (h : inSStar A) (j : Fin n) (hj : j.val < paramC A)
    (b : Fin n) (hb : b.val = paramC A) :
    paramV A ≤ rowSum A j + A b j := by
  have e : paramV A = rowSum A b := by
    have lt := (paramE8 h).2.1
    rw [paramV,dite_eq_left lt,show (⟨paramC A,lt⟩:Fin n) = b from Fin.ext hb.symm]
  rw [e,rowSum,rowSum]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq j (fun _ => A b j)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases jk : j = k
  · subst k; simp
  rw [ite_eq_right jk,add_zero]
  rcases h.2.1 b k with z|z
  · rw [z];omega
  rw [z,h.2.2.2.2.2 b k j k z (by omega) le_rfl jk]

theorem weightPosR (h : inSStar A) (i : Fin n) : 0 < weightR A i := by
  have pos := phiPosR h
  unfold weightR deltaR
  split
  · next l =>
    let b : Fin n := ⟨paramC A,(paramE8 h).2.1⟩
    have lim := deltaBoundR h i l b rfl
    have bi := h.2.1 b i
    have u : (paramV A:ℝ) ≤ rowSum A i + 1 := by
      exact_mod_cast (show paramV A ≤ rowSum A i + 1 by omega)
    linarith
  linarith

theorem deltaEntryR (h : inSStar A) (i : Fin n) (hi : i.val ≤ paramC A)
    (j : Fin n) : (A i j:ℝ) * deltaR A j + (if i = j then deltaR A j else 0) ≤ deltaR A j := by
  by_cases ij : i = j
  · subst j; simp [h.2.2.1]
  rw [ite_eq_right ij,add_zero]
  rcases h.2.1 i j with z|o
  · rw [z,Nat.cast_zero,zero_mul]
    unfold deltaR
    split
    · next l =>
      let b : Fin n := ⟨paramC A,(paramE8 h).2.1⟩
      have lim := deltaBoundR h j l b rfl
      have bi : A b j = 0 := by
        rcases h.2.1 b j with r|r
        · exact r
        rw [h.2.2.2.2.2 b j i j r hi le_rfl ij] at z
        contradiction
      apply sub_nonneg.mpr
      exact_mod_cast (show paramV A ≤ rowSum A j by omega)
    exact le_rfl
  rw [o,Nat.cast_one,one_mul]

noncomputable def actionR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (A i j:ℝ) * x j

theorem firstRowsR (h : inSStar A) (i : Fin n) (hi : i.val ≤ paramC A) :
    actionR A (weightR A) i ≤ phi A * weightR A i ∧
    (actionR A (weightR A) i = phi A * weightR A i →
    ∀ j : Fin n, j.val < paramC A → paramV A < rowSum A j → i ≠ j → A i j = 1) := by
  have d : deltaR A i = (rowSum A i:ℝ) - paramV A := by
    unfold deltaR
    split
    · rfl
    next l =>
      have lt := (paramE8 h).2.1
      rw [paramV,dite_eq_left lt,show (⟨paramC A,lt⟩:Fin n) = i from Fin.ext (by dsimp;omega)]
      ring
  let f := fun j => (A i j:ℝ) * deltaR A j + (if i = j then deltaR A j else 0)
  have le (j) (_ : j ∈ univ) : f j ≤ deltaR A j := deltaEntryR h i hi j
  have q : actionR A (weightR A) i - phi A * weightR A i =
      ∑ j, f j - ∑ j, deltaR A j := by
    unfold actionR weightR f
    simp only [mul_add,sum_add_distrib,←sum_mul,←Nat.cast_sum,
      Fintype.sum_ite_eq,d,deltaSumR h,rowSum]
    ring
  constructor
  · linarith [sum_le_sum le]
  intro eq j l big ne
  have e : ∑ k, f k = ∑ k, deltaR A k := by linarith
  have v := (sum_eq_sum_iff_of_le le).mp e j (mem_univ j)
  have pos : 0 < deltaR A j := by
    unfold deltaR
    rw [ite_eq_left l]
    exact sub_pos.mpr (by exact_mod_cast big)
  rcases h.2.1 i j with z|o
  · simp [f,z,ne] at v
    linarith
  exact o


def GoodR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i b : Fin n, paramC A ≤ i.val → b.val = paramC A → A i b = 0

theorem symGoodR (h : inSSymStar A) : GoodR A := by
  intro i b hi hb
  rcases h.1.2.1 i b with z|o
  · exact z
  have ne : b ≠ i := by
    intro a
    subst i
    rw [h.1.2.2.1] at o
    contradiction
  have lt := (paramE8 h.1).2.1
  have bv : rowSum A b = paramV A := by
    rw [paramV,dite_eq_left lt,show (⟨paramC A,lt⟩:Fin n) = b from Fin.ext hb.symm]
  have le := (smallV11E h.1).1
  rw [h.2.apply b i] at o
  have r := (rowLo11E h.1 o le_rfl).1
  omega

theorem allRowsR (h : inSStar A) (g : GoodR A) (i : Fin n) :
    actionR A (weightR A) i ≤ phi A * weightR A i ∧
    (actionR A (weightR A) i = phi A * weightR A i →
    (paramC A ≤ i.val → rowSum A i = paramV A) ∧
    ∀ j : Fin n, j.val < paramC A → paramV A < rowSum A j → i ≠ j → A i j = 1) := by
  by_cases l : i.val < paramC A
  · have r := firstRowsR h i l.le
    exact ⟨r.1,fun eq => ⟨fun hi => False.elim (Nat.not_le.mpr l hi),r.2 eq⟩⟩
  have lt := (paramE8 h).2.1
  let b : Fin n := ⟨paramC A,lt⟩
  have hb : b.val = paramC A := rfl
  have wb : weightR A i = weightR A b := by simp [weightR,deltaR,l,hb]
  have top := firstRowsR h b (le_of_eq hb)
  have comp (j : Fin n) (_ : j ∈ univ) : (A i j:ℝ)*weightR A j ≤ (A b j:ℝ)*weightR A j := by
    apply mul_le_mul_of_nonneg_right _ (weightPosR h j).le
    rcases h.2.1 i j with z|o
    · rw [z,Nat.cast_zero]; positivity
    have ne : b ≠ j := by
      intro e
      subst j
      rw [g i b (by omega) hb] at o
      contradiction
    rw [o,h.2.2.2.2.2 i j b j o (by omega) le_rfl ne]
  have le : actionR A (weightR A) i ≤ actionR A (weightR A) b := sum_le_sum comp
  rw [wb]
  refine ⟨le.trans top.1,?_⟩
  intro e
  have tb : actionR A (weightR A) b = phi A * weightR A b := le_antisymm top.1 (e.symm.le.trans le)
  have eq : actionR A (weightR A) i = actionR A (weightR A) b := e.trans tb.symm
  have same (j : Fin n) : A i j = A b j := by
    have u := (sum_eq_sum_iff_of_le comp).mp eq j (mem_univ j)
    exact_mod_cast (mul_right_cancel₀ (weightPosR h j).ne' u)
  constructor
  · intro _
    rw [paramV,dite_eq_left lt]
    exact sum_congr rfl fun j _ => same j
  intro j hj big _
  rw [same j]
  exact top.2 tb j hj big (by omega)

-- A nonsymmetric staircase may have a further 1 below the diagonal
-- in column c+1. Then the sum of the first c+1 rows saturates its cap.
theorem exceptionR (h : inSStar A) (bad : ¬ GoodR A) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∀ i, actionR A w i ≤ phi A * w i) := by
  unfold GoodR at bad
  push Not at bad
  obtain ⟨i,b,hi,hb,ne⟩ := bad
  have o : A i b = 1 := by rcases h.2.1 i b with z|z <;> omega
  obtain ⟨cp,cl,_,_,ep⟩ := paramE8 h
  let S := univ.filter fun j : Fin n => j.val < paramC A + 1
  have low (k : Fin n) (hk : k ∈ S) : paramC A ≤ rowSum A k := by
    have l := (mem_filter.mp hk).2
    exact hb ▸ (rowLo11E h o (show k.val ≤ i.val by omega)).1
  have sz : (∑ _j ∈ S, paramC A) = (paramC A+1)*paramC A := by
    rw [sum_const,smul_eq_mul,show S.card = paramC A + 1 from cutCountE8 cl]
  have eq : (∑ _j ∈ S, paramC A) = ∑ j ∈ S, rowSum A j :=
    le_antisymm (sum_le_sum low) ((cap11E h).trans sz.ge)
  have row (j : Fin n) (hj : j.val ≤ paramC A) : rowSum A j = paramC A :=
    ((sum_eq_sum_iff_of_le low).mp eq j (mem_filter.mpr ⟨mem_univ _,by omega⟩)).symm
  have top : phi A = (paramC A:ℝ) := by
    apply (quadraticR h).2.2.mpr
    have e : prefixRowSum A (paramC A+1) = (paramC A+1)*paramC A := eq.symm.trans sz
    have cap : (paramC A+1)*paramC A = paramC A*(paramC A-1)+2*paramC A := by
      rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
      have := Nat.mul_le_mul_left (paramC A) cp
      omega
    omega
  have cols (k j : Fin n) (l : paramC A < j.val) : A k j = 0 := by
    rcases h.2.1 k j with z|z
    · exact z
    let a : Fin n := ⟨0,by omega⟩
    have u := (rowLo11E h z (show a.val ≤ k.val from Nat.zero_le _)).1
    rw [row a (Nat.zero_le _)] at u
    omega
  let w := fun j : Fin n => if j.val ≤ paramC A then (1:ℝ) else (n:ℝ)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨w,fun j => by unfold w; split <;> positivity,?_⟩
  intro k
  have act : actionR A w k = (rowSum A k:ℝ) := by
    rw [actionR,rowSum,Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases u : j.val ≤ paramC A
    · simp [w,u]
    simp [cols k j (lt_of_not_ge u)]
  rw [act,top]
  by_cases hk : k.val ≤ paramC A
  · simp [row k hk,w,hk]
  have lim : rowSum A k ≤ n := by
    calc
      _ ≤ ∑ _j : Fin n, 1 := sum_le_sum (fun j _ => by rcases h.2.1 k j with z|z <;> omega)
      _ = _ := by simp
  have le : rowSum A k ≤ paramC A * n := by
    exact lim.trans (by simpa using Nat.mul_le_mul_right n cp)
  rw [show w k = (n:ℝ) by simp [w,hk]]
  exact_mod_cast le

theorem topRootR (h : inSStar A) :
    ∃ z : ℂ, (A.map (Nat.cast : ℕ → ℂ)).charpoly.IsRoot z ∧ matRadius A = ‖z‖ := by
  have hn := h.1
  let _ : NeZero n := ⟨by omega⟩
  let M := A.map (Nat.cast : ℕ → ℂ)
  let R := {z : ℂ | M.charpoly.IsRoot z}
  have fin : R.Finite := Polynomial.finite_setOfPred_isRoot M.charpoly_monic.ne_zero
  obtain ⟨u,hu⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin'] at hu
  have ur : u ∈ R := hu
  obtain ⟨z,hz,big⟩ := exists_max_image fin.toFinset (fun z => ‖z‖)
    ⟨u,fin.mem_toFinset.mpr ur⟩
  have root : M.charpoly.IsRoot z := fin.mem_toFinset.mp hz
  refine ⟨z,root,?_⟩
  unfold matRadius
  apply IsGreatest.csSup_eq
  refine ⟨⟨z,root,rfl⟩,?_⟩
  rintro _ ⟨b,r,rfl⟩
  exact big b (fin.mem_toFinset.mpr r)

theorem normVecR (h : inSStar A) (w : Fin n → ℝ) (pw : ∀ i, 0 < w i) :
    ∃ y : Fin n → ℝ, (∀ i, y i ≤ w i) ∧ (∃ i, y i = w i) ∧
      ∀ i, matRadius A * y i ≤ actionR A y i := by
  obtain ⟨z,hz,e⟩ := topRootR h
  rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (Module.End.hasEigenvector_iff.mp hx).2
  obtain ⟨a,_,mx⟩ := exists_max_image univ (fun i => ‖x i‖ / w i)
    ⟨k,mem_univ _⟩
  let m := ‖x a‖ / w a
  have pm : 0 < m := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hk) (pw k)) (mx k (mem_univ _))
  have le (i : Fin n) : ‖x i‖ / m ≤ w i := by
    apply (div_le_iff₀ pm).mpr
    rw [mul_comm]
    exact (div_le_iff₀ (pw i)).mp (mx i (mem_univ _))
  refine ⟨fun i => ‖x i‖ / m,le,⟨a,?_⟩,?_⟩
  · apply (div_eq_iff pm.ne').mpr
    unfold m
    rw [mul_div_cancel₀ _ (pw a).ne']
  intro i
  have eig := congrFun hx.apply_eq_smul i
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,
    Pi.smul_apply,smul_eq_mul] at eig
  unfold actionR
  simp only [←mul_div_assoc,←sum_div]
  apply div_le_div_of_nonneg_right _ pm.le
  rw [e,← norm_mul,←eig]
  exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun j _ => by simp)))

theorem actLeR (y w : Fin n → ℝ) (le : ∀ i, y i ≤ w i) (i : Fin n) :
    actionR A y i ≤ actionR A w i :=
  sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg _))

theorem matrixUpperR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) :
    matRadius A ≤ phi A := by
  have b : ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∀ i, actionR A w i ≤ phi A * w i) := by
    by_cases g : GoodR A
    · exact ⟨weightR A,weightPosR h,fun i => (allRowsR h g i).1⟩
    exact exceptionR h g
  obtain ⟨w,pw,up⟩ := b
  obtain ⟨y,le,⟨i,eq⟩,lo⟩ := normVecR h w pw
  apply le_of_mul_le_mul_right _ (pw i)
  calc
    _ = matRadius A * y i := by rw [eq]
    _ ≤ actionR A y i := lo i
    _ ≤ actionR A w i := actLeR y w le i
    _ ≤ _ := up i

theorem rowTightR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (r : matRadius A = phi A) (i : Fin n) (hi : 0 < rowSum A i) :
    (paramC A ≤ i.val → rowSum A i = paramV A) ∧
    ∀ j : Fin n, j.val < paramC A → paramV A < rowSum A j → i ≠ j → A i j = 1 := by
  obtain ⟨y,le,⟨k,eq⟩,lo⟩ := normVecR h.1 (weightR A) (weightPosR h.1)
  have g := symGoodR h
  have tight (a : Fin n) (e : y a = weightR A a) :
      actionR A (weightR A) a = phi A * weightR A a ∧
      ∀ b : Fin n, A a b = 1 → y b = weightR A b := by
    have u := (allRowsR h.1 g a).1
    have d := lo a
    rw [r,e] at d
    have c := actLeR (A:=A) y (weightR A) le a
    refine ⟨le_antisymm u (d.trans c),?_⟩
    intro b o
    have s := (sum_eq_sum_iff_of_le (s:=univ)
      (fun j _ => mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg (A a j)))).mp
      (le_antisymm c (u.trans d)) b (mem_univ _)
    simpa [o] using s
  have hn := h.1.1
  let z : Fin n := ⟨0,by omega⟩
  have zv : z.val = 0 := rfl
  have first : y z = weightR A z := by
    by_cases e : k = z
    · exact e ▸ eq
    apply (tight k eq).2
    by_contra bad
    have no (j : Fin n) : A k j = 0 := by
      rcases h.1.2.1 k j with u|o
      · exact u
      exact False.elim (bad (h.1.2.2.2.2.2 k j k z o le_rfl (by omega) e))
    have same := (tight k eq).1
    have nul : actionR A (weightR A) k = 0 := by simp [actionR,no]
    exact (mul_pos (phiPosR h.1) (weightPosR h.1 k)).ne (nul.symm.trans same)
  have yi : y i = weightR A i := by
    by_cases e : i = z
    · exact e.symm ▸ first
    apply (tight z first).2
    rw [h.2.apply i z]
    by_contra bad
    have no (j : Fin n) : A i j = 0 := by
      rcases h.1.2.1 i j with u|o
      · exact u
      exact False.elim (bad (h.1.2.2.2.2.2 i j i z o le_rfl (by omega) e))
    simp [rowSum,no] at hi
  exact (allRowsR h.1 g i).2 (tight i yi).1

open Audit.A9077 Finset
open scoped Classical

theorem zeroCapF1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {i j : Fin n} (ne : i ≠ j) (z : A i j = 0) :
    rowSum A i + (if i.val < j.val then 1 else 0) ≤ j.val := by
  have cap (k : Fin n) (e : A i k = 1) : k.val < j.val := by
    by_contra! f
    have := h.2.2.2.2.2 i k i j e le_rfl f ne
    omega
  rw [rowSum]
  conv_lhs => rhs; rw [← Fintype.sum_ite_eq i (fun _ => if i.val < j.val then 1 else 0)]
  rw [←sum_add_distrib]
  calc
    _ ≤ ∑ k : Fin n, if k.val < j.val then 1 else 0 := by
      refine sum_le_sum fun k _ => ?_
      by_cases l : i = k
      · subst k; simp [h.2.2.1]
      rw [ite_eq_right l,add_zero]
      rcases h.2.1 i k with v|v
      · rw [v];exact Nat.zero_le _
      rw [ite_eq_left (cap k v),v]
    _ = _ := by rw [←card_filter,cutCountE8 j.isLt.le]

theorem activeF1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A) :
    paramC A ≤ firstRowSum A ∧ firstRowSum A < n ∧
    ∀ i : Fin n, 0 < rowSum A i ↔ i.val ≤ firstRowSum A := by
  obtain ⟨cp,cl,sp,ce,_⟩ := paramE8 h.1
  have hn : 0 < n := by omega
  let z : Fin n := ⟨0,hn⟩
  have zv : z.val = 0 := rfl
  have rz : firstRowSum A = rowSum A z := by rw [firstRowSum,dite_eq_left hn]
  have c : paramC A ≤ firstRowSum A := by
    by_contra! u
    have ub : prefixRowSum A (paramC A) ≤ paramC A * (paramC A-1) := by
      unfold prefixRowSum
      calc
        _ ≤ ∑ _i ∈ univ.filter (fun i : Fin n => i.val < paramC A), (paramC A-1) := by
          refine sum_le_sum fun i _ => ?_
          have := symRowR h z i (by omega)
          omega
        _ = _ := by rw [sum_const,smul_eq_mul,cutCountE8 cl.le]
    omega
  have lim : firstRowSum A + 1 ≤ n := by
    rw [rz,rowSum]
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq z (fun _ => (1:ℕ))]
    rw [←sum_add_distrib]
    calc
      _ ≤ ∑ _i : Fin n, 1 := by
        refine sum_le_sum fun i _ => ?_
        by_cases q : z = i
        · subst i; simp [h.1.2.2.1]
        rw [ite_eq_right q,add_zero]
        rcases h.1.2.1 z i with v|v <;> omega
      _ = _ := by simp
  refine ⟨c,lim,?_⟩
  intro i
  constructor
  · intro p
    by_contra! t
    have zero (k : Fin n) : A i k = 0 := by
      rcases h.1.2.1 i k with v|v
      · exact v
      have e : A k i = 1 := (h.2.apply i k).trans v
      have := (rowLo11E h.1 e (k:=z) (by omega)).1
      omega
    simp [rowSum,zero] at p
  intro l
  by_cases eq : z = i
  · subst i;omega
  have e : A z i = 1 := by
    rcases h.1.2.1 z i with v|v
    · have t := zeroCapF1 h.1 eq v
      rw [ite_eq_left (show z.val < i.val by omega)] at t
      omega
    exact v
  have t : A i z = 1 := (h.2.apply z i).trans e
  exact lt_of_lt_of_le (show 0 < A i z by omega)
    (single_le_sum (f:=fun k => A i k) (fun _ _ => Nat.zero_le _) (mem_univ z))

-- The last nonisolated vertex has degree v. Any vertex of larger degree
-- must be adjacent to it, and hence belongs to the initial block of size v.
-- With v equal to the first row sum this representation also gives a clique.
theorem forwardR1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (r : matRadius A = phi A) :
    A = adjMat (cliquePlusNull n (firstRowSum A + 1)) ∨
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ paramC A + 1 ∧
      A = adjMat (splitPlusNull n (t - 1) (firstRowSum A + 1)) := by
  obtain ⟨cr,rl,active⟩ := activeF1 h
  let b : Fin n := ⟨firstRowSum A,rl⟩
  have bv : b.val = firstRowSum A := rfl
  have bp : 0 < rowSum A b := (active b).mpr le_rfl
  have bt := rowTightR h r b bp
  have be : rowSum A b = paramV A := bt.1 cr
  have more (i : Fin n) (big : paramV A < rowSum A i) : i.val < paramV A := by
    have ip : 0 < rowSum A i := by omega
    have it := (rowTightR h r i ip).1
    have il : i.val < paramC A := by
      by_contra! t
      exact big.ne (it t).symm
    have e := bt.2 i il big (by omega)
    have := (rowLo11E h.1 e le_rfl).2 (show i.val < b.val by omega)
    omega
  have ordered (i j : Fin n) (lt : j.val < i.val) :
      A i j = 1 ↔ i.val ≤ firstRowSum A ∧ j.val < paramV A := by
    constructor
    · intro e
      have l := (rowLo11E h.1 e le_rfl).2 lt
      refine ⟨(active i).mp (by omega),?_⟩
      by_cases big : paramV A < rowSum A i
      · exact lt.trans (more i big)
      omega
    rintro ⟨l,t⟩
    have u := symRowR h i b l
    rcases h.1.2.1 i j with z|z
    · have := zeroCapF1 h.1 (show i ≠ j by omega) z
      omega
    exact z
  have charac (i j : Fin n) : A i j = 1 ↔
      i ≠ j ∧ i.val < firstRowSum A + 1 ∧ j.val < firstRowSum A + 1 ∧
        (i.val < paramV A ∨ j.val < paramV A) := by
    rcases lt_trichotomy i.val j.val with t|t|t
    · rw [h.2.apply j i,ordered j i t];omega
    · have eq : i = j := Fin.ext t
      subst j
      simp [h.1.2.2.1]
    rw [ordered i j t];omega
  have vc := (smallV11E h.1).1
  right
  refine ⟨paramV A+1,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel]
  ext i j
  rw [adjMat,SimpleGraph.adjMatrix_apply]
  split
  · exact (charac i j).mpr (by assumption)
  next hh =>
    rcases h.1.2.1 i j with z|z
    · exact z
    exact False.elim (hh ((charac i j).mp z))

open Audit.A9077 Finset
open scoped Classical

theorem flatBackR1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (eq : A = adjMat (cliquePlusNull n (firstRowSum A + 1)) ∨
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ paramC A + 1 ∧ A = adjMat (splitPlusNull n (t - 1) (firstRowSum A + 1)))
    (i : Fin n) (hi : i.val ≤ firstRowSum A)
    (test : paramC A ≤ i.val ∨ ∃ j : Fin n, j.val ≤ firstRowSum A ∧ j ≠ i ∧ A j i = 0) :
    rowSum A i = paramV A := by
  obtain ⟨cr,rl,_⟩ := activeF1 h
  have cl := cr.trans_lt rl
  let k : Fin n := ⟨paramC A,cl⟩
  have kv : k.val = paramC A := rfl
  rw [paramV,dite_eq_left cl]
  change rowSum A i = rowSum A k
  rcases eq with u|⟨t,_,lt,u⟩
  · have row (b : Fin n) (hb : b.val ≤ firstRowSum A) :
        rowSum A b + 1 = firstRowSum A + 1 := by
      rw [rowSum]
      conv_lhs => rhs; rw [← Fintype.sum_ite_eq b (fun _ => (1:ℕ))]
      rw [←sum_add_distrib]
      calc
        _ = ∑ j : Fin n, if j.val < firstRowSum A + 1 then 1 else 0 := by
          refine sum_congr rfl fun j _ => ?_
          have entry : A b j = if b ≠ j ∧ b.val < firstRowSum A + 1 ∧
              j.val < firstRowSum A + 1 then 1 else 0 := by
            apply (congrArg (fun M : Matrix (Fin n) (Fin n) ℕ => M b j) u).trans
            rw [adjMat,SimpleGraph.adjMatrix_apply]
            split <;> split <;> first | rfl | contradiction
          rw [entry]
          split_ifs <;> omega
        _ = _ := by rw [←card_filter,cutCountE8 rl]
    exact Nat.add_right_cancel ((row i hi).trans (row k cr).symm)
  have entry (a b : Fin n) : A a b = if a ≠ b ∧ a.val < firstRowSum A + 1 ∧
      b.val < firstRowSum A + 1 ∧ (a.val < t - 1 ∨ b.val < t - 1) then 1 else 0 := by
    apply (congrArg (fun M : Matrix (Fin n) (Fin n) ℕ => M a b) u).trans
    rw [adjMat,SimpleGraph.adjMatrix_apply]
    split <;> split <;> first | rfl | contradiction
  have il : t - 1 ≤ i.val := by
    rcases test with l|⟨j,jl,ne,v⟩
    · omega
    rw [entry] at v
    split at v <;> omega
  refine sum_congr rfl fun j _ => ?_
  rw [entry, entry]
  split_ifs <;> omega

theorem backEigenR1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    (w : Fin n → ℝ) (nz : ∃ i, w i ≠ 0) (e : ∀ i, actionR A w i = phi A * w i) :
    matRadius A = phi A := by
  refine le_antisymm (matrixUpperR h) ?_
  let M := A.map (Nat.cast : ℕ → ℂ)
  have root : M.charpoly.IsRoot (phi A:ℂ) := by
    rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun i => (w i:ℂ))
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · funext i
      rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← e]
      simp [M, Matrix.mulVec, dotProduct, actionR, Complex.ofReal_sum]
    obtain ⟨i,hi⟩ := nz
    exact Function.ne_iff.mpr ⟨i,by simpa using hi⟩
  have fin : {z : ℂ | M.charpoly.IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot M.charpoly_monic.ne_zero
  unfold matRadius
  apply le_csSup
  · apply (fin.image (fun z => ‖z‖)).bddAbove.mono
    rintro _ ⟨z,zr,rfl⟩
    exact ⟨z,zr,rfl⟩
  exact ⟨(phi A : ℂ),root,by simp [abs_of_pos (phiPosR h)]⟩

-- On nonisolated vertices the staircase upper-bound vector now attains equality.
-- Extend it by zero on the isolated vertices to obtain an eigenvector.
theorem backR1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (eq : A = adjMat (cliquePlusNull n (firstRowSum A + 1)) ∨
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ paramC A + 1 ∧ A = adjMat (splitPlusNull n (t - 1) (firstRowSum A + 1))) :
    matRadius A = phi A := by
  obtain ⟨cr,rl,active⟩ := activeF1 h
  have outside (j : Fin n) (jout : ¬ j.val ≤ firstRowSum A) (i : Fin n) : A j i = 0 := by
    have nr : ¬ 0 < rowSum A j := mt (active j).mp jout
    have le : A j i ≤ rowSum A j :=
      single_le_sum (f:=fun k => A j k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  let w := fun i : Fin n => if i.val ≤ firstRowSum A then weightR A i else 0
  apply backEigenR1 h.1 w
  · let k : Fin n := ⟨firstRowSum A,rl⟩
    refine ⟨k,?_⟩
    simpa [w,k] using (weightPosR h.1 k).ne'
  intro i
  by_cases hi : i.val ≤ firstRowSum A
  · have aw : actionR A w i = actionR A (weightR A) i := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j.val ≤ firstRowSum A
      · simp [w,hj]
      rw [h.2.apply j i, outside j hj]
      simp
    have d : deltaR A i = (rowSum A i:ℝ) - paramV A := by
      unfold deltaR
      split
      · rfl
      next l => rw [flatBackR1 h eq i hi (Or.inl (by omega)),sub_self]
    have f (j : Fin n) : (A i j:ℝ) * deltaR A j + (if i = j then deltaR A j else 0) = deltaR A j := by
      by_cases ij : i = j
      · subst j; simp [h.1.2.2.1]
      rw [ite_eq_right ij,add_zero]
      rcases h.1.2.1 i j with z|o
      · rw [z,Nat.cast_zero,zero_mul]
        unfold deltaR
        split
        · next l =>
          rw [flatBackR1 h eq j (by omega) (Or.inr ⟨i,hi,ij,z⟩),sub_self]
        rfl
      rw [o,Nat.cast_one,one_mul]
    have total := sum_congr (s₁ := univ) rfl (fun j _ => f j)
    simp only [sum_add_distrib, Fintype.sum_ite_eq, d, deltaSumR h.1] at total
    rw [aw,show w i = weightR A i from ite_eq_left hi]
    unfold actionR weightR
    simp only [mul_add,sum_add_distrib,←sum_mul,←Nat.cast_sum,d]
    unfold rowSum at *
    linarith
  simp [w,hi,actionR,outside i hi]


open Audit.A9077 Finset
open scoped Classical

theorem revTwiceR6 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) :
    revComp (revComp A) = A := by
  ext i j
  by_cases eq : i = j
  · subst j; simp [revComp,h.2.2.1]
  rcases h.2.1 i j with z|o
  · simp [revComp,eq,Ne.symm eq,z]
  simp [revComp,eq,o]

theorem symRevR6 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A) :
    inSSymStar (revComp A) := by
  refine ⟨bothE8 h.1,Matrix.IsSymm.ext_iff.mpr ?_⟩
  intro i j
  by_cases eq : i = j
  · subst j; rfl
  simp only [revComp,Matrix.of_apply,ite_eq_right eq,ite_eq_right (Ne.symm eq),
    h.2.apply j.rev i.rev]

theorem revAdjR6 {n : ℕ} (G : SimpleGraph (Fin n)) :
    revComp (adjMat G) = adjMat (Gᶜ.map Fin.revPerm.toEmbedding) := by
  ext i j
  have e : (Gᶜ.map Fin.revPerm).Adj i j ↔ Gᶜ.Adj i.rev j.rev := by
    have u := SimpleGraph.map_adj_apply (G:=Gᶜ) (f:=Fin.revPerm.toEmbedding)
      (a:=i.rev) (b:=j.rev)
    simp only [Equiv.toEmbedding_apply,Fin.revPerm_apply,Fin.rev_rev] at u
    exact u
  simp only [revComp,Matrix.of_apply,adjMat,SimpleGraph.adjMatrix_apply]
  by_cases eq : i = j
  · subst j; simp
  have ne : i.rev ≠ j.rev := fun u => eq (Fin.rev_injective u)
  by_cases a : G.Adj j.rev i.rev
  · simp [eq,e,SimpleGraph.compl_adj,a,a.symm]
  have b : ¬ G.Adj i.rev j.rev := fun u => a u.symm
  simp [eq,e,SimpleGraph.compl_adj,a,b,ne]

theorem injAdjR6 {n : ℕ} {G H : SimpleGraph (Fin n)} (e : adjMat G = adjMat H) : G = H := by
  apply SimpleGraph.ext
  funext i j
  have same : adjMat G i j = adjMat H i j := by rw [e]
  simp only [adjMat,SimpleGraph.adjMatrix_apply] at same
  by_cases a : G.Adj i j <;> by_cases b : H.Adj i j <;> simp_all

theorem isoShapeR6 {n q : ℕ} (G : SimpleGraph (Fin n))
    (s : adjMat G = adjMat (splitGraph n q) ∨ revComp (adjMat G) = adjMat (splitGraph n q)) :
    Nonempty (G ≃g splitGraph n q) ∨ Nonempty (Gᶜ ≃g splitGraph n q) := by
  rcases s with a|b
  · left; rw [injAdjR6 a]; exact ⟨SimpleGraph.Iso.refl⟩
  right
  rw [revAdjR6] at b
  rw [←injAdjR6 b]
  exact ⟨SimpleGraph.Iso.map Fin.revPerm Gᶜ⟩

theorem splitTopR6 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : inSSymStar A) (r : matRadius A = phi A)
    (z v : Fin n) (hz : z.val = 0) (hv : v.val+1 = n) (top : A z v = 1) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ n-2 ∧ A = adjMat (splitGraph n q) := by
  have hn := h.1.1
  have np : 0 < n := by omega
  have full : firstRowSum A + 1 = n := by
    rw [firstRowSum,dite_eq_left np,show (⟨0,np⟩:Fin n) = z from Fin.ext hz.symm,rowSum]
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq z (fun _ => (1:ℕ))]
    rw [←sum_add_distrib]
    calc
      _ = ∑ _j : Fin n, 1 := by
        refine sum_congr rfl fun j _ => ?_
        by_cases eq : z = j
        · subst j; simp [h.1.2.2.1]
        rw [h.1.2.2.2.2.2 z v z j top le_rfl (by omega) eq,ite_eq_right eq,add_zero]
      _ = _ := by simp
  let u : Fin n := ⟨n-2,by omega⟩
  have hu : u.val = n-2 := rfl
  have uv : u ≠ v := by omega
  have zero := (h.1.2.2.2.2.1 u v (by omega) hv).1
  have a := forwardR1 h r
  rw [full] at a
  rcases a with a|⟨t,lo,_,a⟩
  · rw [a] at zero
    simp [adjMat,SimpleGraph.adjMatrix_apply,cliquePlusNull,uv] at zero
  have cap : t-1 ≤ n-2 := by
    by_contra! bad
    have small : u.val < t-1 := by omega
    rw [a] at zero
    simp [adjMat,SimpleGraph.adjMatrix_apply,splitPlusNull,uv,small] at zero
  refine ⟨t-1,by omega,cap,?_⟩
  rw [a]
  apply congrArg adjMat
  apply SimpleGraph.ext
  funext i j
  simp [splitPlusNull,splitGraph]

theorem matShapeR6 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (r : matRadius A + matRadius (revComp A) = phi A + phi (revComp A)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ n-2 ∧
      (A = adjMat (splitGraph n q) ∨ revComp A = adjMat (splitGraph n q)) := by
  have hn := h.1.1
  have hc := symRevR6 h
  have up := matrixUpperR h.1
  have uc := matrixUpperR hc.1
  let z : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨n-1,by omega⟩
  have hz : z.val = 0 := rfl
  have hv : v.val+1 = n := by dsimp [v];omega
  rcases h.1.2.1 z v with a|a
  · have vz : v.rev = z := Fin.ext (by rw [Fin.val_rev];omega)
    have zv : z.rev = v := Fin.ext (by rw [Fin.val_rev])
    have ne : z ≠ v := by omega
    have o : revComp A z v = 1 := by simp [revComp,ne,vz,zv,a]
    obtain ⟨q,lo,hi,s⟩ := splitTopR6 hc (by linarith) z v hz hv o
    exact ⟨q,lo,hi,Or.inr s⟩
  obtain ⟨q,lo,hi,s⟩ := splitTopR6 h (by linarith) z v hz hv a
  exact ⟨q,lo,hi,Or.inl s⟩

theorem shapeR6 {n : ℕ} (G : SimpleGraph (Fin n)) (h : inSSymStar (adjMat G))
    (r : matRadius (adjMat G) + matRadius (revComp (adjMat G)) =
      phi (adjMat G) + phi (revComp (adjMat G))) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ n-2 ∧
      (Nonempty (G ≃g splitGraph n q) ∨ Nonempty (Gᶜ ≃g splitGraph n q)) := by
  obtain ⟨q,lo,hi,s⟩ := matShapeR6 h r
  exact ⟨q,lo,hi,isoShapeR6 G s⟩

-- [REPAIR] PROOF_COMPLETION L287-316: the general bound uses a positive
-- comparison vector and the complex eigenvector norm, without assuming that
-- the row sums are sorted for a nonsymmetric staircase. For equality we work
-- on the nonzero rows and extend the corresponding eigenvector by zero.
theorem prove_claim_1 : Audit.A9077.claim_1 := by
  intro n A h
  obtain ⟨v,sv,up⟩ := smallV11E h
  obtain ⟨lo,_,eq⟩ := quadraticR h
  have sp := (paramE8 h).2.2.1
  exact ⟨⟨matrixUpperR h,fun a => ⟨forwardR1 a,backR1 a⟩⟩,⟨v,sp,by omega⟩,lo,up,eq⟩

-- [REPAIR] PROOF_COMPLETION L473-491: the parameter range 1 through n-2 is
-- explicit at L490 and follows from the nonempty, noncomplete staircase.
-- Obtain each ceiling from c-1 < phi ≤ c and the exact spectral formulas.
open Audit.A9077 Finset
open scoped Classical

theorem graphMatSpec6 {n : ℕ} (G : SimpleGraph (Fin n)) :
    matRadius (adjMat G) = graphRadius G := by
  have eq : (adjMat G).map (Nat.cast : ℕ → ℂ) = G.adjMatrix ℂ := by
    ext i j
    by_cases z : G.Adj i j <;> simp [adjMat,SimpleGraph.adjMatrix_apply,z]
  unfold matRadius graphRadius
  rw [eq]

theorem revMatSpec6 {n : ℕ} (G : SimpleGraph (Fin n)) :
    matRadius (revComp (adjMat G)) = graphRadius Gᶜ := by
  have eq : (revComp (adjMat G)).map (Nat.cast : ℕ → ℂ) =
      Matrix.reindex Fin.revPerm Fin.revPerm ((adjMat Gᶜ).map (Nat.cast : ℕ → ℂ)) := by
    ext i j
    simp only [Matrix.map_apply,revComp,Matrix.of_apply,Matrix.reindex_apply,
      Matrix.submatrix_apply,Fin.revPerm_symm,Fin.revPerm_apply,adjMat,
      SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj]
    by_cases h : i = j
    · subst j;simp
    have ne : i.rev ≠ j.rev := fun e => h (Fin.rev_injective e)
    rw [SimpleGraph.adj_comm G j.rev i.rev]
    by_cases a : G.Adj i.rev j.rev <;> simp [h,ne,a]
  rw [← graphMatSpec6 Gᶜ]
  unfold matRadius
  rw [eq,Matrix.charpoly_reindex]

theorem splitSpec6 {n q : ℕ} (hq : 1 ≤ q) (h : q < n) :
    Nat.ceil (matRadius (revComp (adjMat (splitGraph n q)))) = n-q-1 ∧
    Nat.ceil (matRadius (adjMat (splitGraph n q))) =
      Nat.ceil ((((q:ℝ)-1)+Real.sqrt (((q:ℝ)-1)^2+4*q*((n:ℝ)-q)))/2) := by
  rw [revMatSpec6,graphMatSpec6]
  have delta : (n:ℝ) - q - 1 = ((n-q-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub h.le,Nat.cast_one]
  have compl : graphRadius (splitGraph n q)ᶜ = (n:ℝ)-q-1 := by
    refine radiusD7 _ _ (by rw [delta]; positivity) (blockD7 q 1 1) ?_ ?_ (blockD7 q 0 1) ?_ ?_
    · intro i
      simp [blockD7]
    · intro i
      rw [actComplD7 h]
      unfold blockD7
      split <;> linarith
    · exact ⟨⟨q,h⟩,by simp [blockD7]⟩
    · intro i
      rw [actComplD7 h]
      unfold blockD7
      split <;> ring
  constructor
  · rw [compl,delta,Nat.ceil_natCast]
  have e := spectralD7 hq h
  rw [compl] at e
  exact congrArg Nat.ceil (by linarith only [e])

theorem ceilSpec6 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    (t : matRadius A = phi A) : paramC A = Nat.ceil (matRadius A) := by
  have cp := (paramE8 h).1
  rw [t]
  symm
  apply (Nat.ceil_eq_iff (by omega)).mpr
  rw [Nat.cast_sub cp,Nat.cast_one]
  exact ⟨(quadraticR h).1,(smallV11E h).2.2⟩

-- Lemma 4.1. After identifying the split graph, use the strict lower
-- and weak upper bounds of Lemma 3.1(iii) to recover each integer c.
theorem prove_claim_6 : Audit.A9077.claim_6 := by
  intro n G
  dsimp only
  intro h r
  obtain ⟨q,qp,ql,s⟩ := matShapeR6 h r
  refine ⟨q,qp,ql,isoShapeR6 G s,?_⟩
  have hn := h.1.1
  have b := bothE8 h.1
  have m := matrixUpperR h.1
  have w := matrixUpperR b
  rw [ceilSpec6 b (by linarith only [m,w,r]),ceilSpec6 h.1 (by linarith only [m,w,r])]
  obtain ⟨u,v⟩ := splitSpec6 qp (show q < n by omega)
  rcases s with s|s
  · rw [s,u,v]
  have e := revTwiceR6 h.1
  rw [s] at e
  rw [s,v,←e,u,Set.pair_comm]


open Audit.A9077 Finset
open scoped Classical

theorem compSplitR10 {n q : ℕ} :
    revComp (adjMat (splitGraph n q)) = adjMat (cliquePlusNull n (n-q)) := by
  ext i j
  simp only [revComp,Matrix.of_apply,adjMat,SimpleGraph.adjMatrix_apply]
  have split (a b : Fin n) : (splitGraph n q).Adj a b ↔ a ≠ b ∧ (a.val < q ∨ b.val < q) := Iff.rfl
  have cl : (cliquePlusNull n (n-q)).Adj i j ↔ i ≠ j ∧ i.val < n-q ∧ j.val < n-q := Iff.rfl
  simp only [split,cl,Fin.val_rev]
  by_cases eq : i = j
  · simp [eq]
  have ne : j.rev ≠ i.rev := fun e => eq (Fin.rev_injective e.symm)
  split_ifs <;> omega

theorem cliqueDataR10 {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : inSSymStar A) (hm : 1 ≤ m) (ml : m ≤ n) (a : A = adjMat (cliquePlusNull n m)) :
    paramC A + 1 = m ∧ paramV A = paramC A := by
  have hn := h.1.1
  have pos : 0 < n := by omega
  have row (i : Fin n) (hi : i.val < m) : rowSum A i + 1 = m := by
    unfold rowSum
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq i (fun _ => (1:ℕ))]
    rw [← sum_add_distrib]
    calc
      _ = ∑ j : Fin n, if j.val < m then 1 else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [a,adjMat,SimpleGraph.adjMatrix_apply]
        have cl : (cliquePlusNull n m).Adj i j ↔ i ≠ j ∧ i.val < m ∧ j.val < m := Iff.rfl
        simp only [cl]
        split_ifs <;> omega
      _ = _ := by rw [←card_filter,cutCountE8 ml]
  have f : firstRowSum A + 1 = m := by
    rw [firstRowSum,dite_eq_left pos]
    exact row ⟨0,pos⟩ hm
  have b := (activeF1 h).1
  have cl : paramC A < n := by omega
  have v : paramV A + 1 = m := by
    rw [paramV,dite_eq_left cl]
    exact row ⟨paramC A,cl⟩ (show paramC A < m by omega)
  have u := (smallV11E h.1).1
  omega

theorem splitDataR10 {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h : inSSymStar A) (ql : q ≤ n-2) (a : A = adjMat (splitGraph n q)) :
    paramV A = q := by
  have hn := h.1.1
  have cl := (paramE8 h.1).2.1
  let i : Fin n := ⟨paramC A,cl⟩
  have iv : i.val = paramC A := rfl
  have row : paramV A = rowSum A i := by rw [paramV,dite_eq_left cl]
  have ent (j : Fin n) : A i j = if i ≠ j ∧ (i.val < q ∨ j.val < q) then 1 else 0 := by
    rw [a,adjMat,SimpleGraph.adjMatrix_apply]
    split <;> split <;> first | rfl | contradiction
  have l : q ≤ i.val := by
    by_contra! small
    have full : rowSum A i + 1 = n := by
      unfold rowSum
      conv_lhs => rhs; rw [← Fintype.sum_ite_eq i (fun _ => (1:ℕ))]
      rw [← sum_add_distrib]
      calc
        _ = ∑ _j : Fin n, 1 := by
          refine sum_congr rfl fun j _ => ?_
          rw [ent]
          split_ifs <;> omega
        _ = _ := by simp
    have u := (smallV11E h.1).1
    omega
  rw [row,rowSum]
  calc
    _ = ∑ j : Fin n, if j.val < q then 1 else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [ent]
      split_ifs <;> omega
    _ = _ := by rw [←card_filter,cutCountE8 (by omega : q ≤ n)]

theorem cliqueR10 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSSymStar A)
    (r : matRadius A + matRadius (revComp A) = phi A + phi (revComp A))
    (v : n - paramC (revComp A) ≤ paramV A) :
    A = adjMat (cliquePlusNull n (paramC A + 1)) ∧ paramV A = paramC A ∧
    paramV (revComp A) = n - paramC A - 1 := by
  obtain ⟨q,lo,hi,a⟩ := matShapeR6 h r
  have hn := h.1.1
  have hc := symRevR6 h
  rcases a with s|s
  · have ca : revComp A = adjMat (cliquePlusNull n (n-q)) := by rw [s,compSplitR10]
    have u := (cliqueDataR10 hc (by omega) (by omega) ca).1
    have z := splitDataR10 h hi s
    omega
  have ca : A = adjMat (cliquePlusNull n (n-q)) := by
    calc
      _ = revComp (revComp A) := (revTwiceR6 h.1).symm
      _ = _ := by rw [s,compSplitR10]
  obtain ⟨u,z⟩ := cliqueDataR10 h (by omega) (by omega) ca
  have w := splitDataR10 hc hi s
  exact ⟨by rw [u];exact ca,z,by omega⟩

theorem sidesR10 {n c b k : ℕ} (hn : n=3*k+2) (hc : c+b=4*k+1)
    (up : 2*((c:ℝ)+b)-n+1 ≤
      -3/4*((c:ℝ)+b)^2 + ((n:ℝ)+1)*((c:ℝ)+b) - 1/4*((c:ℝ)-b)^2-c-b) :
    c+1=2*k+2 ∨ c+1=2*k+1 := by
  have a : (n:ℝ)=3*k+2 := by exact_mod_cast hn
  have e : (c:ℝ)+b=4*k+1 := by exact_mod_cast hc
  rw [a,e] at up
  have p : ((c:ℝ)-b)^2 ≤ 1 := by linarith only [up,e]
  by_contra! no
  rcases (show c+2 ≤ b ∨ b+2 ≤ c by omega) with r|r
  · have t : (c:ℝ)+2 ≤ b := by exact_mod_cast r
    linarith only [p,t,sq_nonneg ((c:ℝ)-b+2)]
  have t : (b:ℝ)+2 ≤ c := by exact_mod_cast r
  linarith only [p,t,sq_nonneg ((c:ℝ)-b-2)]

-- [REPAIR] DEFINITION_CORRECTION L496,L500-509,L589: rho0 uses the radius sum.
-- [REPAIR] PROOF_COMPLETION L590: the assumed inequality on v selects the
-- clique side, since on the other side v=q while the required lower bound is q+1.
theorem prove_claim_10 : Audit.A9077.claim_10 := by
  intro n k A h hr v hn hc
  have ha := h.1
  have hb := bothE8 ha
  have r := matrixUpperR ha
  have t := matrixUpperR hb
  have a := (smallV11E ha).2.2
  have b := (smallV11E hb).2.2
  obtain ⟨_,formula,floor⟩ := resultR7 n ha.1
  have l := floor.trans (formula.symm.le.trans hr)
  have e : (paramC A:ℝ) + paramC (revComp A) = 4*(k:ℝ)+1 := by exact_mod_cast hc
  have f : (n:ℝ)=3*k+2 := by exact_mod_cast hn
  have p : phi A = (paramC A:ℝ) := by linarith only [a,b,r,t,l,e,f]
  have q : phi (revComp A) = (paramC (revComp A):ℝ) := by linarith only [a,b,r,t,l,e,f]
  have eq : matRadius A + matRadius (revComp A) = phi A + phi (revComp A) := by
    linarith only [a,b,r,t,l,e,f]
  obtain ⟨shape,va,vb⟩ := cliqueR10 h eq v
  have sa := (quadraticR ha).2.2.mp p
  have sb := (quadraticR hb).2.2.mp q
  have lt := (paramE8 ha).2.1
  have z : paramS A+paramS (revComp A)+n = 2*(paramC A+paramC (revComp A))+1 := by omega
  have zr : (paramS A:ℝ)+paramS (revComp A)+n =
      2*((paramC A:ℝ)+paramC (revComp A))+1 := by exact_mod_cast z
  have bound := (resultR8 n A ha (by omega)).1
  rw [va] at bound
  rcases sidesR10 hn hc (by linarith only [zr,bound]) with g|g
  · left; rwa [g] at shape
  right; rwa [g] at shape

theorem squareR15 (L z : ℝ) :
    (L+z)^2*((L+z)^2-2*(L^2+z^2)) + (z^2-L^2)^2 = 0 := by ring

theorem compareR15 {L z E F y : ℝ} (pos : 0 ≤ L*z)
    (gap : (z^2-L^2)^2 < 2*(L^2+z^2))
    (eq : y=(L+z)^2*((L+z)^2-2*(E+F))+(E-F)^2)
    (hy : y ≤ 0) :
    L^2+z^2-1 < E+F ∧
    (E+F = L^2+z^2 → ∀ t : ℝ, (t=z^2-L^2 ∨ t=L^2-z^2) → t ≤ F-E → 0 ≤ t →
        F-E=t ∧ y=0) := by
  have h := squareR15 L z
  constructor
  · by_contra! no
    have w := mul_le_mul_of_nonneg_left no (sq_nonneg (L+z))
    linarith only [h,w,eq,hy,gap,pos,sq_nonneg (E-F)]
  intro e t ht small pt
  rw [e] at eq
  have a : t^2=(z^2-L^2)^2 := by rcases ht with rfl|rfl <;> ring
  have b : (F-E)^2 ≤ t^2 := by linarith only [eq,h,hy,a]
  have c : F-E=t := le_antisymm (le_of_sq_le_sq b pt) small
  exact ⟨c,by linarith only [h,eq,a,congrArg (fun u : ℝ => u^2) c]⟩

theorem casesR15 {k n u q : ℝ} (kp : 1 ≤ k)
    (h : (n=3*k ∧ u+1=4*k) ∨ (n=3*k ∧ u=4*k) ∨
      (n=3*k+1 ∧ u=4*k) ∨ (n=3*k+1 ∧ u=4*k+1) ∨
      (n=3*k+2 ∧ u=4*k+2))
    (hq : q = (k-1)^2+4*k*(n-k)) :
    0 ≤ u-k ∧ (q-(u-k)^2)^2 < 2*((u-k)^2+q) ∧
      3/2*u^2-(2*n-1)*u + 2*n^2-2*n+1 ≤ (u-k)^2+q := by
  have kp2 := sq_nonneg (k-1)
  rcases h with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show u=4*k-1 by linarith,hq]
    refine ⟨by linarith only [kp],?_,?_⟩ <;> linarith only [kp,kp2]
  all_goals
    rw [hq]
    refine ⟨by linarith only [kp],?_,?_⟩ <;> linarith only [kp,kp2]

theorem closeR15 {c b P E F : ℝ}
    (est : E+F ≤ P-1/2*(c-b)^2-(c-b)) (low : P-1 < E+F)
    (h : c+3 ≤ b ∨ b+1 ≤ c) : False := by
  rcases h with k|k
  · linarith only [est,low,k,sq_nonneg (c-b+3)]
  · linarith only [est,low,k,sq_nonneg (c-b-1)]

theorem endCase1R15 {k E F z s y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k)-k))
    (sum : E+F = 3/2*((2*k-1)+(2*k))^2-(2*(3*k)-1)*((2*k-1)+(2*k)) +
      2*(3*k)^2-2*(3*k)+1-1/2*((2*k-1)-(2*k))^2-((2*k-1)-(2*k)))
    (ef : E = (2*(2*k-1)-((3*k)-(2*k))-1)^2+4*s)
    (up : s+((3*k)-(2*k)) ≤ 2*(2*k-1))
    (tight : E+F = ((2*k-1)+(2*k)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k-1)+(2*k)-k)^2 ∨ t=((2*k-1)+(2*k)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : y=0 := by
  have h := tight (by linarith only [hq,sum]) (4*k)
    (Or.inl (by linarith only [hq]))
    (by linarith only [kp,sum,ef,up]) (by linarith only [kp])
  exact h.2

theorem endCase2R15 {k E F z w y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k)-k))
    (sum : E+F = 3/2*((2*k-1)+(2*k+1))^2-(2*(3*k)-1)*((2*k-1)+(2*k+1)) +
      2*(3*k)^2-2*(3*k)+1-1/2*((2*k-1)-(2*k+1))^2-((2*k-1)-(2*k+1)))
    (ff : F = (2*(2*k+1)-((3*k)-(2*k-1)-1)-1)^2+4*w)
    (low : 1 ≤ w)
    (tight : E+F = ((2*k-1)+(2*k+1)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k-1)+(2*k+1)-k)^2 ∨ t=((2*k-1)+(2*k+1)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : False := by
  have h := tight (by linarith only [hq,sum]) (2*k-1)
    (Or.inr (by linarith only [hq]))
    (by linarith only [kp,sum,ff,low]) (by linarith only [kp])
  linarith only [kp,sum,ff,low,h.1]

theorem endCase3R15 {k E F z w y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k)-k))
    (sum : E+F = 3/2*((2*k)+(2*k))^2-(2*(3*k)-1)*((2*k)+(2*k)) +
      2*(3*k)^2-2*(3*k)+1-1/2*((2*k)-(2*k))^2-((2*k)-(2*k)))
    (ff : F = (2*(2*k)-((3*k)-(2*k)-1)-1)^2+4*w)
    (low : 1 ≤ w)
    (tight : E+F = ((2*k)+(2*k)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k)+(2*k)-k)^2 ∨ t=((2*k)+(2*k)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : False := by
  have h := tight (by linarith only [hq,sum]) (2*k-1)
    (Or.inr (by linarith only [hq]))
    (by linarith only [kp,sum,ff,low]) (by linarith only [kp])
  linarith only [kp,sum,ff,low,h.1]

theorem endCase4R15 {k E F z s y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k+1)-k))
    (sum : E+F = 3/2*((2*k-1)+(2*k+1))^2-(2*(3*k+1)-1)*((2*k-1)+(2*k+1)) +
      2*(3*k+1)^2-2*(3*k+1)+1-1/2*((2*k-1)-(2*k+1))^2-((2*k-1)-(2*k+1)))
    (ef : E = (2*(2*k-1)-((3*k+1)-(2*k+1))-1)^2+4*s)
    (up : s+((3*k+1)-(2*k+1)) ≤ 2*(2*k-1))
    (tight : E+F = ((2*k-1)+(2*k+1)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k-1)+(2*k+1)-k)^2 ∨ t=((2*k-1)+(2*k+1)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : False := by
  have h := tight (by linarith only [hq,sum]) (2*k+1)
    (Or.inl (by linarith only [hq]))
    (by linarith only [kp,sum,ef,up]) (by linarith only [kp])
  linarith only [kp,sum,ef,up,h.1]

theorem endCase5R15 {k E F z s y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k+1)-k))
    (sum : E+F = 3/2*((2*k)+(2*k))^2-(2*(3*k+1)-1)*((2*k)+(2*k)) +
      2*(3*k+1)^2-2*(3*k+1)+1-1/2*((2*k)-(2*k))^2-((2*k)-(2*k)))
    (ef : E = (2*(2*k)-((3*k+1)-(2*k))-1)^2+4*s)
    (up : s+((3*k+1)-(2*k)) ≤ 2*(2*k))
    (tight : E+F = ((2*k)+(2*k)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k)+(2*k)-k)^2 ∨ t=((2*k)+(2*k)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : y=0 := by
  have h := tight (by linarith only [hq,sum]) (2*k+1)
    (Or.inl (by linarith only [hq]))
    (by linarith only [kp,sum,ef,up]) (by linarith only [kp])
  exact h.2

theorem endCase6R15 {k E F z w y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k+1)-k))
    (sum : E+F = 3/2*((2*k)+(2*k+1))^2-(2*(3*k+1)-1)*((2*k)+(2*k+1)) +
      2*(3*k+1)^2-2*(3*k+1)+1-1/2*((2*k)-(2*k+1))^2-((2*k)-(2*k+1)))
    (ff : F = (2*(2*k+1)-((3*k+1)-(2*k)-1)-1)^2+4*w)
    (low : 1 ≤ w)
    (tight : E+F = ((2*k)+(2*k+1)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k)+(2*k+1)-k)^2 ∨ t=((2*k)+(2*k+1)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : False := by
  have h := tight (by linarith only [hq,sum]) (4*k)
    (Or.inr (by linarith only [hq]))
    (by linarith only [kp,sum,ff,low]) (by linarith only [kp])
  linarith only [kp,sum,ff,low,h.1]

theorem endCase7R15 {k E F z w y : ℝ} (kp : 1 ≤ k)
    (hq : z^2 = (k-1)^2+4*k*((3*k+2)-k))
    (sum : E+F = 3/2*((2*k)+(2*k+2))^2-(2*(3*k+2)-1)*((2*k)+(2*k+2)) +
      2*(3*k+2)^2-2*(3*k+2)+1-1/2*((2*k)-(2*k+2))^2-((2*k)-(2*k+2)))
    (ff : F = (2*(2*k+2)-((3*k+2)-(2*k)-1)-1)^2+4*w)
    (low : 1 ≤ w)
    (tight : E+F = ((2*k)+(2*k+2)-k)^2+z^2 → ∀ t : ℝ,
      (t=z^2-((2*k)+(2*k+2)-k)^2 ∨ t=((2*k)+(2*k+2)-k)^2-z^2) →
      t ≤ F-E → 0 ≤ t → F-E=t ∧ y=0) : False := by
  have h := tight (by linarith only [hq,sum]) (6*k+3)
    (Or.inr (by linarith only [hq]))
    (by linarith only [kp,sum,ff,low]) (by linarith only [kp])
  linarith only [kp,sum,ff,low,h.1]

set_option maxHeartbeats 2500000 in
theorem numericR15 {n c b k : ℕ} {z E F s w y : ℝ} (hn : 3 ≤ n) (hk : k=n/3)
    (hc : c+b=4*n/3 ∨ c+b=4*n/3-1)
    (no : ¬ (n=3*k+2 ∧ c+b=4*k+1)) (neq : ¬ (n=3*k+2 ∧ c=2*k+1 ∧ b=2*k+1))
    (pz : 0 ≤ z) (hq : z^2 = ((k:ℝ)-1)^2+4*k*((n:ℝ)-k))
    (sum : E+F = 3/2*((c:ℝ)+b)^2-(2*(n:ℝ)-1)*((c:ℝ)+b) +
      2*(n:ℝ)^2-2*n+1-1/2*((c:ℝ)-b)^2-((c:ℝ)-b))
    (ef : E = (2*(c:ℝ)-((n:ℝ)-b)-1)^2+4*s)
    (ff : F = (2*(b:ℝ)-((n:ℝ)-c-1)-1)^2+4*w)
    (up : s+((n:ℝ)-b) ≤ 2*(c:ℝ)) (low : 1 ≤ w)
    (eq : y=((c:ℝ)+b-k+z)^2*(((c:ℝ)+b-k+z)^2-2*(E+F))+(E-F)^2)
    (hy : y ≤ 0) :
    y=0 ∧ ((n=3*k ∧ c=2*k-1 ∧ b=2*k) ∨ (n=3*k+1 ∧ c=2*k ∧ b=2*k)) := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have opt : (n=3*k ∧ c+b+1=4*k) ∨ (n=3*k ∧ c+b=4*k) ∨
      (n=3*k+1 ∧ c+b=4*k) ∨ (n=3*k+1 ∧ c+b=4*k+1) ∨
      (n=3*k+2 ∧ c+b=4*k+2) := by
    clear * - hn hk hc no
    omega
  obtain ⟨p,g,est⟩ := casesR15 (u:=(c:ℝ)+b) kp (by exact_mod_cast opt) hq
  obtain ⟨near,tight⟩ := compareR15 (mul_nonneg p pz) g eq hy
  have ne : ¬ (c+3 ≤ b ∨ b+1 ≤ c) := by
    intro bad
    exact closeR15 (c:=(c:ℝ)) (b:=(b:ℝ)) (by linarith only [est,sum]) near (by exact_mod_cast bad)
  have all : (n=3*k ∧ c+1=2*k ∧ b=2*k) ∨
      (n=3*k ∧ c+1=2*k ∧ b=2*k+1) ∨
      (n=3*k ∧ c=2*k ∧ b=2*k) ∨
      (n=3*k+1 ∧ c+1=2*k ∧ b=2*k+1) ∨
      (n=3*k+1 ∧ c=2*k ∧ b=2*k) ∨
      (n=3*k+1 ∧ c=2*k ∧ b=2*k+1) ∨
      (n=3*k+2 ∧ c=2*k ∧ b=2*k+2) := by
    clear * - ne neq opt
    rcases opt with a|a|a|a|a
    · left; omega
    · right; by_cases h : c=b
      · right; left; omega
      · left; omega
    · right; right; right; by_cases h : c=b
      · right; left; omega
      · left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; right; right; right; omega
  rcases all with ⟨u,v,h⟩|⟨u,v,h⟩|⟨u,v,h⟩|⟨u,v,h⟩|⟨u,v,h⟩|⟨u,v,h⟩|⟨u,v,h⟩
  · have a₁ : (n:ℝ)=3*k := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k-1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast v
    have a₃ : (b:ℝ)=2*k := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ef
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    rw [a₁,a₃,a₂] at up
    exact ⟨endCase1R15 kp hq sum ef up tight, Or.inl ⟨u,by omega,h⟩⟩
  · have a₁ : (n:ℝ)=3*k := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k-1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast v
    have a₃ : (b:ℝ)=2*k+1 := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ff
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    exact False.elim (endCase2R15 kp hq sum ff low tight)
  · have a₁ : (n:ℝ)=3*k := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k := by exact_mod_cast v
    have a₃ : (b:ℝ)=2*k := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ff
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    exact False.elim (endCase3R15 kp hq sum ff low tight)
  · have a₁ : (n:ℝ)=3*k+1 := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k-1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast v
    have a₃ : (b:ℝ)=2*k+1 := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ef
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    rw [a₁,a₃,a₂] at up
    exact False.elim (endCase4R15 kp hq sum ef up tight)
  · have a₁ : (n:ℝ)=3*k+1 := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k := by exact_mod_cast v
    have a₃ : (b:ℝ)=2*k := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ef
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    rw [a₁,a₃,a₂] at up
    exact ⟨endCase5R15 kp hq sum ef up tight, Or.inr ⟨u,v,h⟩⟩
  · have a₁ : (n:ℝ)=3*k+1 := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k := by exact_mod_cast v
    have a₃ : (b:ℝ)=2*k+1 := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ff
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    exact False.elim (endCase6R15 kp hq sum ff low tight)
  · have a₁ : (n:ℝ)=3*k+2 := by exact_mod_cast u
    have a₂ : (c:ℝ)=2*k := by exact_mod_cast v
    have a₃ : (b:ℝ)=2*k+2 := by exact_mod_cast h
    rw [a₁,a₂,a₃] at sum ff
    rw [a₁] at hq
    rw [a₂,a₃] at tight
    exact False.elim (endCase7R15 kp hq sum ff low tight)

theorem zeroQuarticR15 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    polyG A (phi A + phi (revComp A)) = 0 := by
  let L := Real.sqrt (paramE A)
  let z := Real.sqrt (paramF A)
  have a : L^2=paramE A := Real.sq_sqrt (by unfold paramE; positivity)
  have b : z^2=paramF A := Real.sq_sqrt (by unfold paramF paramE; positivity)
  have e : 2*(phi A + phi (revComp A)) - paramV A - paramV (revComp A) + 2 = L+z := by
    unfold L z paramF paramE phi
    ring
  unfold polyG
  dsimp only
  rw [e,←a,←b]
  rw [add_comm L z,add_comm (L^2) (z^2)]
  exact squareR15 z L

-- [REPAIR] DEFINITION_CORRECTION L496,L500-509,L733-739: the reference value
-- is the sum of radii, including the omitted complement as in Proposition 4.3.
-- [REPAIR] PROOF_COMPLETION L727-908: compare with the exact reference pair
-- of squares ((c+cb-k)^2, (k-1)^2+4*k*(n-k)). This bypasses the estimates
-- for u_n and does not use the inequality direction for barred s at L837
-- or the substitution of (3k-1)^2 for (3k)^2 in the second part of Case 3.
theorem prove_claim_15 : Audit.A9077.claim_15 := by
  intro n A h hr v w no neq
  have hb := bothE8 h
  have le := hr.trans (add_le_add (matrixUpperR h) (matrixUpperR hb))
  obtain ⟨_,up,ca⟩ := smallV11E h
  have bound := le.trans (add_le_add ca (smallV11E hb).2.2)
  have options := (resultR9 n A h bound).2
  obtain ⟨_,formula,floor⟩ := resultR7 n h.1
  have lo := floor.trans formula.symm.le
  have big := lo.trans bound
  have sum := (resultR13 n A h big v w).1
  have small := (resultR14 n A h big v w).monotoneOn
      (Set.mem_Ici.mpr lo) (Set.mem_Ici.mpr (lo.trans le)) le
  rw [zeroQuarticR15] at small
  obtain ⟨vc,wc⟩ := castsE13 h v w
  let k := n/3
  let z := Real.sqrt (((k:ℝ)-1)^2 + 4*k*((n:ℝ)-k))
  have kp : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n from Nat.div_le_self _ _)
  have q : z^2 = ((k:ℝ)-1)^2+4*k*((n:ℝ)-k) := by
    have pos := sub_nonneg.mpr kp
    exact Real.sq_sqrt (by positivity)
  have shift : 2*rho0 n - paramV A - paramV (revComp A) + 2 =
      (paramC A:ℝ)+paramC (revComp A)-k+z := by
    rw [formula,vc,wc]
    unfold z k
    rw [discD7]
    ring
  have out := numericR15 (s:=paramS A) (w:=paramS (revComp A)) (y:=polyG A (rho0 n))
    h.1 (show k=n/3 from rfl) options (no k) (neq k) (Real.sqrt_nonneg _) q sum
    (by unfold paramE; rw [vc]) (by unfold paramF paramE; rw [wc])
    (by rw [←vc]; exact_mod_cast up) (by exact_mod_cast (paramE8 hb).2.2.1)
    (by unfold polyG; dsimp only; rw [shift]) small
  exact ⟨out.1.ge,fun _ => ⟨k,out.2⟩,fun _ => out.1⟩

end Sub.S10910
