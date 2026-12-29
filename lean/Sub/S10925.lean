import Mathlib
import Audit.A9077

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10925

open Audit.A9077 Finset
open scoped Classical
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

-- The target here is the maximum as written at L456 and reused at L646.
-- This does not refute the weaker disjunction suggested by the two stopping
-- cases at L460, nor the main spectral claim.
open Audit.A9077 Finset

-- The seven row cutoffs are 5,4,4,4,4,3,2. Indices start at zero.
def cutoffR5 (i : Fin 7) : ℕ := if i.val = 0 then 5 else min 4 (8 - i.val)

def exampleR5 : Matrix (Fin 7) (Fin 7) ℕ :=
  Matrix.of fun i j => if i ≠ j ∧ j.val < cutoffR5 i then 1 else 0

theorem memberR5 : inSStar exampleR5 := by
  have mono (a b : Fin 7) (le : a.val ≤ b.val) : cutoffR5 b ≤ cutoffR5 a := by
    unfold cutoffR5
    split_ifs <;> omega
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · intro i j; simp only [exampleR5,Matrix.of_apply]; split <;> simp
  · intro i; simp [exampleR5]
  · intro i j hi hj
    simp [exampleR5,cutoffR5,-Fin.val_eq_zero_iff,Fin.ext_iff,hi,hj]
  · intro i j hi hj
    have x : i.val = 5 := by omega
    have y : j.val = 6 := by omega
    simp [exampleR5,cutoffR5,-Fin.val_eq_zero_iff,x,y]
  intro i j a b e ai bj ne
  have edge : i ≠ j ∧ j.val < cutoffR5 i := by simpa [exampleR5] using e
  have le := mono a i ai
  exact ite_eq_left ⟨ne,by omega⟩

theorem valuesR5 :
    paramC exampleR5 = 4 ∧ paramS exampleR5 = 1 ∧ paramV exampleR5 = 4 := by
  refine identifyValuesR3 memberR5 (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · rw [prefixFormE8]
    simp only [Fin.sum_univ_succ]
    norm_num [exampleR5,cutoffR5,-Fin.val_eq_zero_iff,Fin.ext_iff]
  simp only [rowSum, Fin.sum_univ_succ]
  norm_num [exampleR5,cutoffR5,-Fin.val_eq_zero_iff,Fin.ext_iff]

theorem valuesBarR5 :
    paramC (revComp exampleR5) = 4 ∧ paramS (revComp exampleR5) = 7 ∧
    paramV (revComp exampleR5) = 1 := by
  refine identifyValuesR3 (bothE8 memberR5) (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · rw [prefixFormE8]
    norm_num [Fin.sum_univ_succ,revComp,exampleR5,cutoffR5,-Fin.val_eq_zero_iff,Fin.ext_iff,Fin.val_rev]
  norm_num [rowSum,Fin.sum_univ_succ,revComp,exampleR5,cutoffR5,-Fin.val_eq_zero_iff,Fin.ext_iff,Fin.val_rev]

-- The maximum in the printed Lemma 3.5 forces s₂+v₂ ≥ 8. The preserved
-- complement parameters and the counting bound of Lemma 5.1 force s₂+v₂ ≤ 5.
theorem refute_claim_5 : ¬Audit.A9077.claim_5 := by
  intro all
  obtain ⟨c,_,v⟩ := valuesR5
  obtain ⟨cb,sb,vb⟩ := valuesBarR5
  obtain ⟨D,h,cd,vd,_,cbd,_,sbd,_⟩ := all 7 exampleR5 memberR5 (by omega) (by omega)
  have low : 8 ≤ paramS D + paramV D := by omega
  have high := (resultR8 7 D h (by omega)).1
  rw [cd,c,cbd,cb,sbd,sb] at high
  have lo : (8:ℝ) ≤ (paramS D:ℝ) + paramV D := by exact_mod_cast low
  norm_num at high
  linarith

end Sub.S10925
