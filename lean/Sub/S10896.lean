import Mathlib
import Audit.A9077

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10896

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
theorem prove_claim_7 : Audit.A9077.claim_7 := by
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
theorem prove_claim_8 : Audit.A9077.claim_8 := by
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
theorem prove_claim_9 : Audit.A9077.claim_9 := by
  intro n A h lb
  have hn := h.1
  obtain ⟨_,eq,ine⟩ := prove_claim_7 n hn
  have low : 4*n ≤ 3*(paramC A + paramC (revComp A)) + 5 := by
    have r := ine.trans (eq.symm.le.trans lb)
    exact_mod_cast (show (4:ℝ)*n ≤ 3*((paramC A:ℝ) + paramC (revComp A)) + 5 by linarith only [r])
  have hn' : n ≤ paramC A + paramC (revComp A) := by omega
  obtain ⟨_,_,up⟩ := prove_claim_8 n A h hn'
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
theorem prove_claim_13 : Audit.A9077.claim_13 := by
  intro n A h large v w
  have a := (paramE8 h).2.1
  have b := (paramE8 (bothE8 h)).2.1
  obtain ⟨vc,wc⟩ := castsE13 h v w
  have se := (prove_claim_8 n A h (totalE13 h large)).2.1 w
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
theorem prove_claim_14 : Audit.A9077.claim_14 := by
  intro n A h large v w x hx y _ lt
  have le : (4*(n:ℝ)-5)/3 ≤ x := hx
  have hn : (3:ℝ) ≤ n := by exact_mod_cast h.1
  obtain ⟨vc,wc⟩ := castsE13 h v w
  have pos : 0 ≤ 2*x-(paramV A:ℝ)-paramV (revComp A)+2 := by
    rw [vc,wc]
    linarith
  have p := (prove_claim_13 n A h large v w).2 x le
  unfold polyG
  exact compareE14 pos (by linarith) p

end Sub.S10896
