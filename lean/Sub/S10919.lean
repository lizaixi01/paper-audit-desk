import Mathlib
import Audit.A9077

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10919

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

open Audit.A9077 Finset

-- Every 1 in the tail forces a lower bound on each of the first d+1 row sums.
theorem tailIndexR3 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {d : ℕ} (lt : d < n) (up : prefixRowSum A (d+1) ≤ (d+1)*d)
    {i j : Fin n} (hi : d ≤ i.val) (e : A i j = 1) : j.val ≤ d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  refine le_trans ?_ up
  let T := univ.filter fun k : Fin n => k.val < d+1
  have sz : T.card = d+1 := cutCountE8 lt
  calc
    _ = ∑ _k ∈ T, j.val := by rw [sum_const,smul_eq_mul,sz]
    _ ≤ _ := by
      refine sum_le_sum fun k hk => (rowLo11E h e ?_).1
      have := (mem_filter.mp hk).2
      omega

theorem tailRowR3 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {d : ℕ} (lt : d < n) (up : prefixRowSum A (d+1) ≤ (d+1)*d)
    (i : Fin n) (hi : d ≤ i.val) : rowSum A i ≤ i.val := by
  calc
    _ ≤ ∑ j : Fin n, if j.val < i.val then 1 else 0 := by
      refine sum_le_sum fun j _ => ?_
      rcases h.2.1 i j with z|e
      · rw [z];exact Nat.zero_le _
      have le := (tailIndexR3 h lt up hi e).trans hi
      have ne : i ≠ j := by
        rintro rfl
        rw [h.2.2.1] at e
        contradiction
      rw [ite_eq_left (show j.val < i.val by omega),e]
    _ = _ := by rw [←card_filter,cutCountE8 i.isLt.le]

theorem identifyR3 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {d : ℕ} (pos : 1 ≤ d) (lt : d < n) (lo : d*(d-1) < prefixRowSum A d)
    (up : prefixRowSum A (d+1) ≤ (d+1)*d) : paramC A = d := by
  have bound (k : ℕ) (hk : d+1 ≤ k) (kn : k ≤ n) : prefixRowSum A k ≤ k*(k-1) := by
    induction k, hk using Nat.le_induction with
    | base => simpa using up
    | succ k hk ih =>
      have row := tailRowR3 h lt up ⟨k,kn⟩ (by simpa using (Nat.le_of_succ_le hk))
      change rowSum A ⟨k,kn⟩ ≤ k at row
      rw [prefixE8 A kn,Nat.add_sub_cancel]
      calc
        _ ≤ k*(k-1)+k := Nat.add_le_add (ih (by omega)) row
        _ ≤ k*k+k := Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.sub_le _ _)) _
        _ = (k+1)*k := by ring
  apply le_antisymm
  · by_contra! f
    obtain ⟨_,cl,sp,eq,_⟩ := paramE8 h
    have := bound (paramC A) f cl.le
    omega
  change id d ≤ _
  unfold paramC
  exact le_sup (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,lt.le⟩,lo⟩)

theorem identifyValuesR3 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {d s v : ℕ} (pos : 1 ≤ d) (lt : d < n) (sp : 1 ≤ s) (cap : s+v ≤ 2*d)
    (lo : prefixRowSum A d = d*(d-1)+s) (row : rowSum A ⟨d,lt⟩ = v) :
    paramC A = d ∧ paramS A = s ∧ paramV A = v := by
  have upper : prefixRowSum A (d+1) ≤ (d+1)*d := by
    have eq : (d+1)*d = d*(d-1)+2*d := by
      rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
      have := Nat.mul_le_mul_left d pos
      omega
    rw [prefixE8 A lt,lo,row,eq]
    omega
  have c := identifyR3 h pos lt (by omega) upper
  refine ⟨c,?_,?_⟩
  · rw [paramS,c,lo,Nat.add_sub_cancel_left]
  rw [paramV,c,dite_eq_left lt]
  exact row

open Audit.A9077 Finset
open scoped Classical

-- Fill one vacant off-diagonal cell of minimum index sum. Its entire
-- northwest rectangle, apart from the diagonal, is then occupied.
theorem fillStepR3 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ} (h : inSStar B)
    (k : Fin n) (p : ℕ) (hp : p ≤ k.val) (hp2 : p + 2 ≤ n) (lt : rowSum B k < p) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧
      (∀ i j, B i j ≤ D i j) ∧ (∀ i j : Fin n, p ≤ j.val → D i j = B i j) ∧
      prefixRowSum D (k.val + 1) = prefixRowSum B (k.val + 1) + 1 ∧ rowSum D k ≤ p := by
  have missing : ∃ j : Fin n, j.val < p ∧ B k j = 0 := by
    by_contra! all
    apply lt.not_ge
    calc
      p = ∑ j : Fin n, if j.val < p then 1 else 0 := by rw [←card_filter,cutCountE8 (by omega)]
      _ ≤ rowSum B k := by
        refine sum_le_sum fun j _ => ?_
        split
        · next l => have := all j l; omega
        omega
  let T := univ.filter fun x : Fin n × Fin n =>
    x.1.val ≤ k.val ∧ x.2.val < p ∧ x.1 ≠ x.2 ∧ B x.1 x.2 = 0
  obtain ⟨j,jl,jz⟩ := missing
  have seed : (k,j) ∈ T := mem_filter.mpr ⟨mem_univ _,le_rfl,jl,show k ≠ j by omega,jz⟩
  obtain ⟨⟨a,b⟩,x,mn⟩ := exists_min_image T (fun z => z.1.val + z.2.val) ⟨_,seed⟩
  obtain ⟨ak,bp,ne,z⟩ := (mem_filter.mp x).2
  change a.val ≤ k.val at ak
  change b.val < p at bp
  change a ≠ b at ne
  change B a b = 0 at z
  let D : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => B i j + if a = i ∧ b = j then 1 else 0
  have entry (i j : Fin n) : D i j = B i j + if a = i ∧ b = j then 1 else 0 := rfl
  have after (i j : Fin n) (l : p ≤ j.val) : D i j = B i j := by
    rw [entry,ite_eq_right (by omega),add_zero]
  have keep (i j : Fin n) (o : B i j = 1) : D i j = 1 := by
    rw [entry,o,ite_eq_right,add_zero]
    rintro ⟨rfl,rfl⟩
    omega
  have add : D a b = 1 := by simp [entry,z]
  have row (i : Fin n) : rowSum D i = rowSum B i + if a = i then 1 else 0 := by
    rw [rowSum,rowSum]
    simp only [entry,sum_add_distrib]
    by_cases u : a = i <;> simp [u]
  refine ⟨D,?_,fun i j => by rw [entry];omega,after,?_,by rw [row];split <;> omega⟩
  · refine ⟨h.1,?_,?_,?_,?_,?_⟩
    · intro i l
      by_cases eq : a = i ∧ b = l
      · exact Or.inr (by rw [←eq.1,←eq.2]; exact add)
      rw [entry,ite_eq_right eq,add_zero]
      exact h.2.1 i l
    · intro i
      rw [entry,h.2.2.1,ite_eq_right (by omega),add_zero]
    · intro i l hi hl
      have top := h.2.2.2.1 i l hi hl
      exact ⟨keep i l top.1,keep l i top.2⟩
    · intro i l hi hl
      rw [after i l (by omega),after l i (by omega)]
      exact h.2.2.2.2.1 i l hi hl
    intro i l u v one ui vl uv
    by_cases eq : a = i ∧ b = l
    · rw [←eq.1] at ui
      rw [←eq.2] at vl
      rcases h.2.1 u v with vu|vu
      · have mem : (u,v) ∈ T := mem_filter.mpr ⟨mem_univ _,ui.trans ak,vl.trans_lt bp,uv,vu⟩
        have m : a.val + b.val ≤ u.val + v.val := mn _ mem
        rw [show u = a by omega,show v = b by omega]
        exact add
      exact keep _ _ vu
    rw [entry,ite_eq_right eq,add_zero] at one
    exact keep u v (h.2.2.2.2.2 i l u v one ui vl uv)
  rw [prefixRowSum,prefixRowSum]
  have am : a ∈ univ.filter (fun i : Fin n => i.val < k.val+1) :=
    mem_filter.mpr ⟨mem_univ _,by omega⟩
  simp only [row,sum_add_distrib,sum_ite_eq,ite_eq_left am]

theorem fillManyR3 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ} (h : inSStar B)
    (k : Fin n) (p : ℕ) (hp : p ≤ k.val) (hp2 : p + 2 ≤ n) (lt : rowSum B k < p)
    (bound fuel : ℕ) (gap : prefixRowSum B (k.val+1) + fuel = bound) (pos : 0 < fuel) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧
      (∀ i j, B i j ≤ D i j) ∧ (∀ i j : Fin n, p ≤ j.val → D i j = B i j) ∧
      prefixRowSum B (k.val+1) < prefixRowSum D (k.val+1) ∧
      prefixRowSum D (k.val+1) ≤ bound ∧
      (prefixRowSum D (k.val+1) = bound ∨ rowSum D k = p) ∧ rowSum D k ≤ p := by
  induction fuel generalizing B with
  | zero => omega
  | succ r ih =>
    obtain ⟨C,c,up,right,inc,row⟩ := fillStepR3 h k p hp hp2 lt
    by_cases done : prefixRowSum C (k.val+1) = bound ∨ rowSum C k = p
    · exact ⟨C,c,up,right,by omega,by omega,done,row⟩
    obtain ⟨D,d,up',right',inc',le,stop,row'⟩ :=
      ih c (by omega) (by omega) (by omega)
    exact ⟨D,d,fun i j => (up i j).trans (up' i j),
      fun i j l => (right' i j l).trans (right i j l),by omega,le,stop,row'⟩

theorem fillR3 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ} (h : inSStar B)
    (p : ℕ) (hp : p ≤ paramC B) (hp2 : p + 2 ≤ n)
    (lt : paramV B < p) (cap : paramS B + paramV B < 2*paramC B) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧
      (∀ i j, B i j ≤ D i j) ∧ (∀ i j : Fin n, p ≤ j.val → D i j = B i j) ∧
      prefixRowSum B (paramC B + 1) < prefixRowSum D (paramC B + 1) ∧
      prefixRowSum D (paramC B + 1) ≤ (paramC B + 1)*paramC B ∧
      (prefixRowSum D (paramC B + 1) = (paramC B + 1)*paramC B ∨
        rowSum D ⟨paramC B, (paramE8 h).2.1⟩ = p) ∧
      rowSum D ⟨paramC B, (paramE8 h).2.1⟩ ≤ p := by
  obtain ⟨cp,cl,_,_,pre⟩ := paramE8 h
  have q : (paramC B + 1)*paramC B = paramC B*(paramC B - 1) + 2*paramC B := by
    rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
    have := Nat.mul_le_mul_left (paramC B) cp
    omega
  rw [paramV,dite_eq_left cl] at lt
  exact fillManyR3 h ⟨paramC B,cl⟩ p hp hp2 lt ((paramC B+1)*paramC B)
    (2*paramC B - (paramS B + paramV B)) (by dsimp; omega) (by omega)


open Audit.A9077 Finset
open scoped Classical

-- In the first c rows at least x + 1 off-diagonal cells are vacant.
-- The extra unit allows the required last-column zero to be kept.
theorem topCapacityR4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    (x : ℕ) (hx : x ≤ paramV A - (n - paramC (revComp A)))
    (gap : n - paramC (revComp A) < paramV A) :
    prefixRowSum A (paramC A) + x + 1 ≤ paramC A * (n-1) := by
  have hn := h.1
  have cl := (paramE8 h).2.1
  have v := (smallV11E h).1
  obtain ⟨bb,bl,sp,pre,_⟩ := paramE8 (bothE8 h)
  have lim := countRowsE8 h cl.le (show n ≤ paramC A + paramC (revComp A) by omega)
  rw [pre] at lim
  let c := paramC A
  let b := paramC (revComp A)
  have t : n-c+x ≤ b := by unfold c b;omega
  have two : 1 ≤ b-1 := by unfold b;omega
  have prod : (n-c)*(b-1) + x ≤ b*(b-1) := by
    have m := Nat.mul_le_mul_right (b-1) t
    rw [add_mul] at m
    have l := Nat.mul_le_mul_left x two
    omega
  have e : n*n = n + (n-c)*(n-b) + c*(n-1) + (n-c)*(b-1) := by
    have nc : (n-c)+c = n := by unfold c;omega
    have nb : (n-b)+(b-1) = n-1 := by unfold b;omega
    have id : (n-c)*(n-b) + (n-c)*(b-1) + c*(n-1) = n*(n-1) := by
      rw [←mul_add,nb,←add_mul,nc]
    have nn : n*(n-1)+n = n*n := by
      conv_lhs => rhs; rw [←mul_one n]
      rw [←mul_add, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    omega
  unfold c b at prod e
  omega

theorem missingTopR4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {c : ℕ} (cl : c < n) (lt : prefixRowSum A c + 1 < c*(n-1)) :
    ∃ i j : Fin n, i.val < c ∧ i ≠ j ∧ (i.val + 2 ≠ n ∨ j.val + 1 ≠ n) ∧ A i j = 0 := by
  by_contra! all
  have hn := h.1
  let z : Fin n := ⟨n-2,by omega⟩
  let w : Fin n := ⟨n-1,by omega⟩
  have zv : z.val + 2 = n := by dsimp [z];omega
  have wv : w.val + 1 = n := by dsimp [w];omega
  let S := univ.filter fun i : Fin n => i.val < c
  have row (i : Fin n) (hi : i ∈ S) : n-1 ≤ rowSum A i + if z = i then 1 else 0 := by
    have il := (mem_filter.mp hi).2
    have p : n ≤ rowSum A i + 1 + if z = i then 1 else 0 := by
      calc
        _ = ∑ _j : Fin n, 1 := by simp
        _ ≤ ∑ j : Fin n, (A i j + (if i = j then 1 else 0) + (if z = i ∧ w = j then 1 else 0)) := by
          refine sum_le_sum fun j _ => ?_
          by_cases ij : i = j
          · rw [ite_eq_left ij];omega
          by_cases bad : z = i ∧ w = j
          · rw [ite_eq_left bad];omega
          have nz := all i j il ij (by omega)
          omega
        _ = _ := by
          by_cases a : z = i <;> simp [sum_add_distrib,a,rowSum]
    omega
  have le := sum_le_sum row
  have sz : S.card = c := cutCountE8 cl.le
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz,sum_ite_eq] at le
  change c * (n - 1) ≤ prefixRowSum A c + if z ∈ S then 1 else 0 at le
  split at le <;> omega

theorem addTopR4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    {c : ℕ} (cl : c < n) (lt : prefixRowSum A c + 1 < c*(n-1)) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧ (∀ i j, A i j ≤ D i j) ∧
    (∀ i j : Fin n, c ≤ i.val → D i j = A i j) ∧ prefixRowSum D c = prefixRowSum A c + 1 := by
  let T := univ.filter fun p : Fin n × Fin n => p.1.val < c ∧ p.1 ≠ p.2 ∧
    (p.1.val + 2 ≠ n ∨ p.2.val + 1 ≠ n) ∧ A p.1 p.2 = 0
  obtain ⟨i,j,hij⟩ := missingTopR4 h cl lt
  have seed : (i,j) ∈ T := mem_filter.mpr ⟨mem_univ _,hij⟩
  obtain ⟨⟨a,b⟩,x,mn⟩ := exists_min_image T (fun z => z.1.val + z.2.val) ⟨_,seed⟩
  have info : a.val < c ∧ a ≠ b ∧ (a.val + 2 ≠ n ∨ b.val + 1 ≠ n) ∧ A a b = 0 :=
    (mem_filter.mp x).2
  obtain ⟨al,ne,avoid,z⟩ := info
  let D : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun u v => A u v + if a = u ∧ b = v then 1 else 0
  have entry (u v : Fin n) : D u v = A u v + if a = u ∧ b = v then 1 else 0 := rfl
  have after (u v : Fin n) (l : c ≤ u.val) : D u v = A u v := by
    rw [entry,ite_eq_right (by omega),add_zero]
  have keep (u v : Fin n) (o : A u v = 1) : D u v = 1 := by
    rw [entry,o,ite_eq_right,add_zero]
    rintro ⟨rfl,rfl⟩
    omega
  have add : D a b = 1 := by simp [entry,z]
  have row (u : Fin n) : rowSum D u = rowSum A u + if a = u then 1 else 0 := by
    rw [rowSum,rowSum]
    simp only [entry,sum_add_distrib]
    by_cases e : a = u <;> simp [e]
  refine ⟨D,?_,fun u v => by rw [entry];omega,after,?_⟩
  · refine ⟨h.1,?_,?_,?_,?_,?_⟩
    · intro u v
      by_cases eq : a = u ∧ b = v
      · exact Or.inr (by rw [←eq.1,←eq.2]; exact add)
      rw [entry,ite_eq_right eq,add_zero]
      exact h.2.1 u v
    · intro u
      rw [entry,h.2.2.1,ite_eq_right (by omega),add_zero]
    · intro u v hu hv
      have top := h.2.2.2.1 u v hu hv
      exact ⟨keep u v top.1,keep v u top.2⟩
    · intro u v hu hv
      rw [after v u (by omega),entry,ite_eq_right (by omega),add_zero]
      exact h.2.2.2.2.1 u v hu hv
    intro k l u v one uk vl uv
    by_cases eq : a = k ∧ b = l
    · rw [←eq.1] at uk
      rw [←eq.2] at vl
      rcases h.2.1 u v with vu|vu
      · have avoid' : u.val + 2 ≠ n ∨ v.val + 1 ≠ n := by omega
        have mem : (u,v) ∈ T := mem_filter.mpr ⟨mem_univ _,uk.trans_lt al,uv,avoid',vu⟩
        have m : a.val + b.val ≤ u.val + v.val := mn _ mem
        rw [show u = a by omega,show v = b by omega]
        exact add
      exact keep _ _ vu
    rw [entry,ite_eq_right eq,add_zero] at one
    exact keep u v (h.2.2.2.2.2 k l u v one uk vl uv)
  rw [prefixRowSum,prefixRowSum]
  have am : a ∈ univ.filter (fun u : Fin n => u.val < c) := mem_filter.mpr ⟨mem_univ _,al⟩
  simp only [row,sum_add_distrib,sum_ite_eq,ite_eq_left am]

theorem topR4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A)
    (x : ℕ) (hx : x ≤ paramV A - (n - paramC (revComp A)))
    (gap : n - paramC (revComp A) < paramV A) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧ (∀ i j, A i j ≤ D i j) ∧
    (∀ i j : Fin n, paramC A ≤ i.val → D i j = A i j) ∧
    prefixRowSum D (paramC A) = prefixRowSum A (paramC A) + x := by
  induction x with
  | zero => exact ⟨A,h,fun _ _ => le_rfl,fun _ _ _ => rfl,rfl⟩
  | succ x ih =>
    obtain ⟨B,hb,inc,stay,size⟩ := ih (by omega)
    have cap := topCapacityR4 h (x+1) hx gap
    obtain ⟨D,hd,inc',stay',size'⟩ := addTopR4 hb (paramE8 h).2.1 (by omega)
    exact ⟨D,hd,fun i j => (inc i j).trans (inc' i j),
      fun i j l => (stay' i j l).trans (stay i j l),by omega⟩

open Audit.A9077 Finset

-- Cut a single row at p. No entry below that row extends into the cut.
theorem cutM4 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ} (h : inSStar B)
    (u : Fin n) (p : ℕ) (hp : 1 ≤ p) (pu : p < u.val) (pv : p < rowSum B u)
    (tail : ∀ i j : Fin n, u.val < i.val → p ≤ j.val → B i j = 0) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧ rowSum D u = p ∧
      prefixRowSum D u.val = prefixRowSum B u.val ∧
      ∀ i j : Fin n, j.val < p → D i j = B i j := by
  let D : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j =>
    if i = u ∧ p ≤ j.val then 0 else B i j
  have keep (i j : Fin n) (e : ¬ (i = u ∧ p ≤ j.val)) : D i j = B i j := by
    simp [D,e]
  have below (i j : Fin n) : D i j ≤ B i j := by
    simp only [D,Matrix.of_apply]
    split <;> omega
  refine ⟨D,⟨h.1,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i j
    have := h.2.1 i j
    have := below i j
    omega
  · intro i
    exact Nat.eq_zero_of_le_zero ((below i i).trans_eq (h.2.2.1 i))
  · intro i j a b
    rw [keep i j (by omega),keep j i (by omega)]
    exact h.2.2.2.1 i j a b
  · intro i j a b
    obtain ⟨l,r⟩ := h.2.2.2.2.1 i j a b
    exact ⟨Nat.eq_zero_of_le_zero ((below i j).trans_eq l),
      Nat.eq_zero_of_le_zero ((below j i).trans_eq r)⟩
  · intro i j g k e a b ne
    have one : B i j = 1 := by
      have := h.2.1 i j
      have := below i j
      omega
    have protect : ¬ (g = u ∧ p ≤ k.val) := by
      rintro ⟨rfl,l⟩
      by_cases eq : i = g
      · rw [eq] at e
        simp [D,l.trans b] at e
      have := tail i j (by omega) (l.trans b)
      omega
    rw [keep _ _ protect]
    exact h.2.2.2.2.2 i j g k one a b ne
  · have left (j : Fin n) (hj : j.val < p) : B u j = 1 := by
      rcases h.2.1 u j with z|z
      · have bound : rowSum B u ≤ j.val := by
          calc
            _ ≤ ∑ k : Fin n, if k.val < j.val then 1 else 0 := by
              refine sum_le_sum fun k _ => ?_
              rcases h.2.1 u k with e|e
              · rw [e]; exact Nat.zero_le _
              have lt : k.val < j.val := by
                by_contra! w
                have := h.2.2.2.2.2 u k u j e le_rfl w (by omega)
                omega
              rw [ite_eq_left lt,e]
            _ = _ := by rw [←card_filter,cutCountE8 j.isLt.le]
        omega
      exact z
    calc
      _ = ∑ j : Fin n, if j.val < p then 1 else 0 := by
        refine sum_congr rfl fun j _ => ?_
        by_cases l : j.val < p
        · rw [ite_eq_left l,keep _ _ (by omega),left j l]
        simp [D,l,le_of_not_gt l]
      _ = _ := by rw [←card_filter,cutCountE8 (by omega)]
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    have := (mem_filter.mp hi).2
    exact keep _ _ (by omega)
  exact fun i j l => keep i j (by omega)

theorem persistM4 {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℕ}
    (h : inSStar A) (g : inSStar D) (b : Fin n) {k : ℕ} (hk : k ≤ n)
    (cover : n < k + b.val) (hv : rowSum (revComp A) b = n-k)
    (col : ∀ i, D i b.rev = A i b.rev) (pref : prefixRowSum D k = prefixRowSum A k) :
    rowSum (revComp D) b = rowSum (revComp A) b ∧
    prefixRowSum (revComp D) b.val = prefixRowSum (revComp A) b.val := by
  have e : rowSum (revComp D) b = rowSum (revComp A) b := by
    rw [colE8 g,colE8 h]
    simp only [col]
  refine ⟨e,?_⟩
  have same : (∑ i, ∑ j, cellE8 D k b.val i j) = ∑ i, ∑ j, cellE8 A k b.val i j := by
    simp only [cellEqE8 h b hk cover hv,cellEqE8 g b hk cover (e.trans hv)]
  rw [sumCellE8 D hk,sumCellE8 A hk,pref] at same
  omega

-- Add all v-p entries at once above c, then erase precisely v-p entries
-- in row c+1 (zero-based index c). Equality in the rectangle count preserves
-- the initial row sum of the reversed complement as well.
theorem moveR4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (h : inSStar A) (p : ℕ)
    (lo : n-paramC (revComp A) ≤ p) (lt : p < paramV A)
    (vb : paramV (revComp A) = n-paramC A-1) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧ paramC D = paramC A ∧
      paramV D = p ∧ paramS D + paramV D = paramS A + paramV A ∧
      paramC (revComp D) = paramC (revComp A) ∧
      paramV (revComp D) = paramV (revComp A) ∧
      paramS (revComp D) = paramS (revComp A) := by
  obtain ⟨cp,cl,sp,ce,cex⟩ := paramE8 h
  obtain ⟨dp,dl,tp,de,_⟩ := paramE8 (bothE8 h)
  obtain ⟨vc,cap,_⟩ := smallV11E h
  have capb := (smallV11E (bothE8 h)).2.1
  let u : Fin n := ⟨paramC A,cl⟩
  let b : Fin n := ⟨paramC (revComp A),dl⟩
  have uv : u.val = paramC A := rfl
  have bv : b.val = paramC (revComp A) := rfl
  have br : b.rev.val < p := by rw [Fin.val_rev];omega
  have val : rowSum (revComp A) b = paramV (revComp A) := by
    rw [paramV,dite_eq_left dl]
  have fill : rowSum (revComp A) b = n-(paramC A+1) := by omega
  have full := filledE8 h b cl (by omega) fill
  obtain ⟨B,hB,grow,same,more⟩ := topR4 h (paramV A-p) (by omega) (by omega)
  have eu : rowSum B u = paramV A := by
    have eq : rowSum B u = rowSum A u :=
      sum_congr rfl fun j _ => same u j le_rfl
    rw [eq,paramV,dite_eq_left cl]
  have tail (i j : Fin n) (hi : u.val < i.val) (hj : p ≤ j.val) : B i j = 0 := by
    rw [same _ _ (by omega)]
    rcases h.2.1 i j with z|o
    · exact z
    have x := (full i).2 (by omega)
    have y := h.2.2.2.2.2 i j i b.rev o le_rfl (by omega) (by omega)
    omega
  obtain ⟨D,hD,row,pref,keep⟩ := cutM4 hB u p (by omega) (by omega) (by omega) tail
  rw [uv,more] at pref
  have col (i : Fin n) : D i b.rev = A i b.rev := by
    rw [keep i _ br]
    by_cases r : paramC A ≤ i.val
    · exact same _ _ r
    by_cases diag : i = b.rev
    · subst i; rw [hB.2.2.1,h.2.2.1]
    have := (full i).1 (by omega) diag
    have := hB.2.1 i b.rev
    have := grow i b.rev
    omega
  have pref' : prefixRowSum D (paramC A+1) = prefixRowSum A (paramC A+1) := by
    rw [prefixE8 D cl,pref,cex,ce]
    change _ + rowSum D u = _
    omega
  obtain ⟨newRow,newPref⟩ := persistM4 h hD b cl (by omega) fill col pref'
  obtain ⟨dc,ds,dv⟩ := identifyValuesR3 hD cp cl
    (s:=paramS A+(paramV A-p)) (by omega) (by omega) (by omega) row
  rw [bv,de] at newPref
  obtain ⟨bc,bs,bw⟩ := identifyValuesR3 (bothE8 hD) dp dl tp capb newPref (newRow.trans val)
  exact ⟨D,hD,dc,dv,by omega,bc,bw,bs⟩

theorem comparePhiR3 {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : inSStar A) (b : inSStar B) (c : paramC B = paramC A) :
    0 < phi B + phi A + 1 - paramV B ∧
    (phi B-phi A)*(phi B+phi A+1-paramV B) =
       ((paramS B:ℝ)-paramS A)+((paramV B:ℝ)-paramV A)*(phi A-paramC A+1) := by
  obtain ⟨lo,aq,_⟩ := quadraticR h
  have bq := (quadraticR b).2.1
  have le : (paramV B:ℝ) ≤ paramC B := by exact_mod_cast (smallV11E b).1
  rw [c] at bq le
  constructor
  · linarith only [le,lo,phiPosR b]
  linarith only [aq,bq]

theorem increaseR3 {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : inSStar A) (b : inSStar B) (c : paramC B = paramC A)
    (s : paramS A ≤ paramS B) (v : paramV A ≤ paramV B)
    (strict : paramS A + paramV A < paramS B + paramV B) :
    phi A < phi B := by
  obtain ⟨pos,eq⟩ := comparePhiR3 h b c
  have p : 0 < phi A-paramC A+1 := by linarith only [(quadraticR h).1]
  have e : 0 < (phi B-phi A)*(phi B+phi A+1-paramV B) := by
    rw [eq]
    rcases lt_or_eq_of_le v with l|l
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast s))
        (mul_pos (sub_pos.mpr (by exact_mod_cast l)) p)
    rw [l,sub_self,zero_mul,add_zero]
    exact sub_pos.mpr (by exact_mod_cast (show paramS A < paramS B by omega))
  exact sub_pos.mp (pos_of_mul_pos_left e pos.le)

theorem slideR4 {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : inSStar A) (b : inSStar B) (c : paramC B = paramC A)
    (s : paramS B + paramV B = paramS A + paramV A)
    (v : paramV B < paramV A) :
    phi A ≤ phi B ∧ (phi A=phi B ↔ paramV A + paramS A = 2*paramC A) := by
  obtain ⟨pos,eq⟩ := comparePhiR3 h b c
  have t : (paramS B:ℝ)+paramV B = (paramS A:ℝ)+paramV A := by exact_mod_cast s
  have u : 0 < (paramV A:ℝ)-paramV B := sub_pos.mpr (by exact_mod_cast v)
  have e : (phi B-phi A)*(phi B+phi A+1-paramV B) =
      ((paramV A:ℝ)-paramV B)*(paramC A-phi A) := by linarith only [t,eq]
  have ce := (quadraticR h).2.2
  rw [add_comm (paramV A),←ce]
  rcases lt_or_eq_of_le (smallV11E h).2.2 with l|l
  · have a : phi A < phi B := by
      apply sub_pos.mp
      exact pos_of_mul_pos_left (e.symm ▸ mul_pos u (sub_pos.mpr l)) pos.le
    exact ⟨a.le,iff_of_false a.ne l.ne⟩
  rw [l,sub_self,mul_zero] at e
  rw [l] at pos
  have ab : (paramC A:ℝ) = phi B := (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right pos.ne')).symm
  rw [l]
  exact ⟨ab.le,iff_of_true ab rfl⟩

theorem restoreR3 {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℕ} (a : inSStar A) (d : inSStar D)
    (same : ∀ i j : Fin n, n-paramC A-1 ≤ j.val → D i j = revComp A i j) :
    paramC (revComp D) = paramC A ∧ paramS (revComp D) = paramS A ∧ paramV (revComp D) = paramV A := by
  obtain ⟨cp,cl,sp,ce,_⟩ := paramE8 a
  have rows (i : Fin n) (hi : i.val ≤ paramC A) :
      rowSum (revComp D) i = rowSum A i := by
    have rev : n-paramC A-1 ≤ i.rev.val := by rw [Fin.val_rev];omega
    apply sum_congr rfl
    intro j _
    calc
      _ = revComp (revComp A) i j := by
        simp only [revComp,Matrix.of_apply]
        rw [same j.rev i.rev rev]
        rfl
      _ = _ := by rw [revTwiceR6 a]
  apply identifyValuesR3 (bothE8 d) cp cl sp (smallV11E a).2.1
  · rw [←ce]
    exact sum_congr rfl (fun i hi => rows i (le_of_lt (mem_filter.mp hi).2))
  rw [paramV,dite_eq_left cl]
  exact rows _ le_rfl

theorem raiseR3 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
    (h : inSStar B) (p : ℕ) (hp : p ≤ paramC B) (hp2 : p+2 ≤ n)
    (lt : paramV B < p) (cap : paramS B + paramV B < 2*paramC B) :
    ∃ D : Matrix (Fin n) (Fin n) ℕ, inSStar D ∧
      (∀ i j : Fin n, p ≤ j.val → D i j = B i j) ∧
      paramC D = paramC B ∧ paramV D = min (2*paramC D - paramS D) p ∧
      paramS B ≤ paramS D ∧ phi B < phi D := by
  obtain ⟨D,d,mon,same,more,bound,endpt,le⟩ := fillR3 h p hp hp2 lt cap
  obtain ⟨cp,cl,sp,ce,pre⟩ := paramE8 h
  have monsum : prefixRowSum B (paramC B) ≤ prefixRowSum D (paramC B) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mon i j
  have dc := identifyR3 d cp cl (by omega) bound
  obtain ⟨_,_,_,e,f⟩ := paramE8 d
  rw [dc] at e f
  have sv : paramS D + paramV D ≤ 2*paramC D := (smallV11E d).2.1
  have ds : paramS B ≤ paramS D := by omega
  have dv : paramV D = rowSum D ⟨paramC B,cl⟩ := by rw [paramV,dc,dite_eq_left cl]
  have v : paramV B ≤ paramV D := by
    rw [dv,paramV,dite_eq_left cl]
    exact sum_le_sum fun j _ => mon _ j
  refine ⟨D,d,same,dc,?_,ds,increaseR3 h d dc ds v (by omega)⟩
  have q : (paramC B+1)*paramC B = paramC B*(paramC B-1)+2*paramC B := by
    rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
    have := Nat.mul_le_mul_left (paramC B) cp
    omega
  omega

-- [REPAIR] PROOF_COMPLETION L354-364: fill individual cells in the reflected
-- complement until the row limit or the sum limit is reached. Compare phi
-- directly by its quadratic, so no matrix radius comparison is needed.
theorem prove_claim_3 : Audit.A9077.claim_3 := by
  intro n A h big lt
  have a := h.1
  have cp := (paramE8 a).1
  obtain ⟨x,y⟩ := lt_min_iff.mp lt
  obtain ⟨D,d,same,dc,dv,ds,inc⟩ := raiseR3 (bothE8 a) (n-paramC A-1)
    (by omega) (by omega) y (by omega)
  obtain ⟨c,s,v⟩ := restoreR3 a d same
  refine ⟨revComp D,bothE8 d,c,v,s,?_⟩
  rw [revTwiceR6 d,c]
  refine ⟨dc,dv,ds,?_,inc⟩
  unfold phi
  rw [c,s,v]

-- [REPAIR] PROOF_COMPLETION L368-388: the parameter kept fixed at L378
-- is the barred excess as in L371. We make all v-p changes together and
-- use the off-diagonal cell count to verify the complementary parameters.
theorem prove_claim_4 : Audit.A9077.claim_4 := by
  intro n A p h lo lt vb
  obtain ⟨D,d,c,v,s,b,w,t⟩ := moveR4 h p lo lt vb
  obtain ⟨le,iff⟩ := slideR4 h d c s (v.trans_lt lt)
  refine ⟨D,d,c,v,s,b,w,t,le,?_,iff⟩
  unfold phi
  rw [b,w,t]

end Sub.S10919
