import Mathlib
import Audit.A7294

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8133

open Audit.A7294

open Finset Matrix Classical

private lemma trace_spectral {m : ℕ} {A Q : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsHermitian) (hq : A * Q = 1) : inverseSum m A = Q.trace := by
  let U : Matrix (Fin m) (Fin m) ℝ := h.eigenvectorUnitary.val
  have hh : A = U * diagonal h.eigenvalues * star U := h.spectral_theorem
  have hu : U * star U = 1 := h.eigenvectorUnitary.property.2
  have hv : star U * U = 1 := h.eigenvectorUnitary.property.1
  let B := star U * Q * U
  have he : diagonal h.eigenvalues * B = 1 := calc
    _ = star U * A * Q * U := by
      conv_rhs => rw [hh,← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, one_mul]
      simp only [B,Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_assoc (star U) A Q,hq,mul_one,hv]
  have hb (i : Fin m) : B i i = (h.eigenvalues i)⁻¹ := by
    have hp := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) he
    change (diagonal h.eigenvalues * B) i i = (1 : Matrix (Fin m) (Fin m) ℝ) i i at hp
    rw [diagonal_mul, one_apply_eq] at hp
    exact (inv_eq_of_mul_eq_one_right hp).symm
  have ht : B.trace = Q.trace := by
    rw [show B = _ from rfl,Matrix.trace_mul_comm,←Matrix.mul_assoc,hu,one_mul]
  rw [←ht,inverseSum,characteristicRoots,h.roots_charpoly_eq_eigenvalues,Multiset.map_map,
    Matrix.trace]
  simp only [Matrix.diag_apply,hb]
  rfl

private lemma remove_extra {m : ℕ} (A : Matrix (Fin (m+1)) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin (m+1)) ℝ) :
    inverseSumNonzero (m+1) (A * B) = inverseSum m (B * A) := by
  have he := Matrix.charpoly_mul_comm' A B
  rw [Fintype.card_fin,Fintype.card_fin,pow_succ, mul_assoc] at he
  have hh := mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) he
  have hr : (A*B).charpoly.roots = 0 ::ₘ (B*A).charpoly.roots := by
    rw [hh,Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (charpoly_monic _).ne_zero),
      Polynomial.roots_X, Multiset.singleton_add]
  simp [inverseSumNonzero,inverseSum,characteristicRoots,hr]

variable {m : ℕ}

private def edgeDiff (i : Fin (m+1)) (j : Fin m) : ℝ :=
  (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0)

private noncomputable def column (w : Fin (m+1) → ℝ) :
    Matrix (Fin (m+1)) (Fin m) ℝ :=
  Matrix.of fun i j => (Real.sqrt (w i))⁻¹ * edgeDiff i j

private noncomputable def mass (w : Fin (m+1) → ℝ) (k : ℕ) :=
  ∑ i, if i.val < k then w i else 0

private noncomputable def fieldVal (w : Fin (m+1) → ℝ) (k : ℕ) (i : Fin (m+1)) :=
  Real.sqrt (w i) * ((if i.val < k then (1:ℝ) else 0) - mass w k / ∑ j, w j)

private noncomputable def back (w : Fin (m+1) → ℝ) :
    Matrix (Fin m) (Fin (m+1)) ℝ := Matrix.of fun j => fieldVal w (j.val+1)

private lemma total_pos {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) :
    0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty

private lemma mass_step (w : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    mass w (i.val+1) - mass w i.val = w i := by
  rw [mass,mass,←sum_sub_distrib,sum_eq_single i]
  · simp
  · intro j _ h
    have hh : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
    split_ifs <;> first | simp; done | omega
  simp

private lemma back_left {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) :
    back w * column w = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have he (x : Fin (m+1)) :
      back w i x * column w x j =
      ((if x.val < i.val+1 then (1:ℝ) else 0) - mass w (i.val+1) / (∑ k, w k)) * edgeDiff x j := by
    have hn := (Real.sqrt_pos.mpr (hw x)).ne'
    rw [back, column,Matrix.of_apply,Matrix.of_apply,fieldVal]
    field_simp
  simp only [he,edgeDiff,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true,Fin.val_castSucc,Fin.val_succ, Matrix.one_apply]
  split_ifs <;> first | ring; done | omega

private lemma first_last {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) (i : Fin (m+1)) :
    fieldVal w 0 i = 0 ∧ fieldVal w (m+1) i = 0 := by
  have hmass : mass w (m+1) = ∑ j, w j := by
    unfold mass
    exact sum_congr rfl fun j _ => ite_eq_left j.isLt
  simp [fieldVal,hmass,i.isLt,(total_pos hw).ne',show mass w 0 = 0 by simp [mass]]

private lemma sum_shift (f : ℕ → ℝ) (h0 : f 0 = 0) (hn : f (m+1) = 0) (i : Fin (m+1)) :
    (∑ j : Fin m, edgeDiff i j * f (j.val+1)) = f (i.val+1) - f i.val := by
  have ha : (∑ j : Fin m, if i = j.castSucc then f (j.val+1) else 0) = f (i.val+1) := by
    have he := Fin.sum_univ_castSucc (fun j : Fin (m+1) => if i = j then f (j.val+1) else 0)
    simp only [sum_ite_eq,mem_univ,ite_true,Fin.val_castSucc,Fin.val_last,hn,ite_self,
      add_zero] at he
    exact he.symm
  have hb : (∑ j : Fin m, if i = j.succ then f (j.val+1) else 0) = f i.val := by
    have he := Fin.sum_univ_succ (fun j : Fin (m+1) => if i = j then f j.val else 0)
    simp only [sum_ite_eq,mem_univ,ite_true,Fin.val_succ,Fin.val_zero,h0,ite_self,zero_add] at he
    exact he.symm
  simp only [edgeDiff, sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,ha,hb]

private lemma projected {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) (i j : Fin (m+1)) :
    (column w * back w) i j =
      (if i=j then (1:ℝ) else 0) - Real.sqrt (w i) * Real.sqrt (w j) / (∑ k,w k) := by
  let f := fun a => fieldVal w a j
  obtain ⟨h0,hn⟩ := first_last hw j
  have he := sum_shift f h0 hn i
  rw [Matrix.mul_apply]
  simp only [column,back,Matrix.of_apply,mul_assoc,←Finset.mul_sum]
  rw [he]
  dsimp only [f,fieldVal]
  have hM : mass w (i.val+1) = mass w i.val + w i := by linarith [mass_step w i]
  have hI : (if j.val < i.val+1 then (1:ℝ) else 0) =
      (if j.val < i.val then 1 else 0) + (if i=j then 1 else 0) := by
    split_ifs <;> first | norm_num; done | omega
  rw [hM,hI]
  have hi := (Real.sqrt_pos.mpr (hw i)).ne'
  have htotal := (total_pos hw).ne'
  have hsq := Real.sq_sqrt (hw i).le
  rcases eq_or_ne i j with rfl|hne
  · rw [ite_eq_left rfl]
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt (w i)) hsq]
  rw [ite_eq_right hne]
  field_simp
  ring_nf
  rw [hsq]

private lemma back_right {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) :
    (((2:ℝ) • (column w).transpose) * column w) *
      ((1/2:ℝ) • (back w * (back w).transpose)) = 1 := by
  have he : (column w * back w).transpose = column w * back w := by
    ext i j
    rw [Matrix.transpose_apply,projected hw,projected hw]
    simp [mul_comm,eq_comm]
  have ht : (column w).transpose * (column w * back w) = (column w).transpose := by
    rw [←he,Matrix.transpose_mul,←Matrix.mul_assoc,← Matrix.transpose_mul,back_left hw,
      transpose_one,Matrix.one_mul]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul, smul_smul,
    show (2:ℝ)*(1/2) = 1 by norm_num, one_smul,←Matrix.mul_assoc,
    Matrix.mul_assoc (column w).transpose (column w) (back w),ht,← Matrix.transpose_mul,
    back_left hw,transpose_one]

private lemma diagonal_back {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) (i : Fin m) :
    (back w * (back w).transpose) i i =
      mass w (i.val+1) - (mass w (i.val+1)) ^ 2 / (∑ j,w j) := by
  let a := mass w (i.val+1)
  let T := ∑ j, w j
  have hT : T ≠ 0 := (total_pos hw).ne'
  have he (j : Fin (m+1)) : back w i j * back w i j =
      (if j.val < i.val+1 then w j else 0) * (1-2*a/T) + w j*(a/T)^2 := by
    change (Real.sqrt (w j) * ((if j.val < i.val+1 then (1:ℝ) else 0)-a/T)) *
      (Real.sqrt (w j) * ((if j.val < i.val+1 then 1 else 0)-a/T)) = _
    rw [←sq,mul_pow, Real.sq_sqrt (hw j).le]
    split <;> ring
  simp only [Matrix.mul_apply, Matrix.transpose_apply,he,sum_add_distrib,←Finset.sum_mul]
  change a * (1-2*a/T) + T * (a/T)^2 = a - a^2/T
  field_simp
  ring

private lemma path_trace {w : Fin (m+1) → ℝ} (hw : ∀ i, 0 < w i) :
    inverseSumNonzero (m+1) (column w * ((2:ℝ) • (column w).transpose)) =
      (∑ i : Fin m, mass w (i.val+1) * ((∑ j,w j) - mass w (i.val+1))) /
        (2 * ∑ j,w j) := by
  have hh : (((2:ℝ) • (column w).transpose) * column w).IsHermitian := by
    rw [Matrix.smul_mul, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [remove_extra,trace_spectral hh (back_right hw),Matrix.trace, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.smul_apply, diagonal_back hw, smul_eq_mul]
  have hne := (total_pos hw).ne'
  field_simp

private lemma pairColumns {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

private def degAt (n k : ℕ) :=
  (if k=0 then 0 else 2) + (if k=3*n then 0 else 2) + (if k%3=0 then 1 else 0)

private lemma degree_eval (n x : ℕ) (hx : x < 6*n+2) :
    octagonDegree n x = degAt n (x/2) := by
  let f (y : ℕ) := if octagonAdj x y then 1 else 0
  let a := x/2
  have he (i : ℕ) : f (2*i) + f (2*i+1) =
      (if a+1=i then 2 else 0) +
      (if a=0 then 0 else if a-1=i then 2 else 0) +
      (if a%3=0 then if a=i then 1 else 0 else 0) := by
    have h0 : x=2*a ∨ x=2*a+1 := by dsimp [a]; omega
    simp only [f,octagonAdj, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
      show 2*i/2=i by omega, show (2*i+1)/2=i by omega, or_assoc, and_assoc]
    change (if a+1=i ∨ i+1=a ∨ x ≠ 2*i ∧ a=i ∧ a%3=0 then 1 else 0) +
      (if a+1=i ∨ i+1=a ∨ x ≠ 2*i+1 ∧ a=i ∧ a%3=0 then 1 else 0) = _
    by_cases h : a=i
    · subst i
      have hlt : (if a=0 then 0 else if a-1=a then 2 else 0) = 0 := by split_ifs <;> omega
      rw [hlt]
      by_cases h3 : a%3=0
      · rcases h0 with h1|h1 <;> simp only [h1,h3] <;> simp
      simp [h3]
    by_cases ha : a=0
    · have hni : 0 ≠ i := by omega
      simp [ha,hni, Ne.symm hni]
      split <;> rfl
    have hh : i+1=a ↔ a-1=i := by omega
    simp [h,ha,hh]
    split_ifs <;> omega
  have ht : octagonDegree n x = ∑ i ∈ range (2*(3*n+1)), f i := by
    unfold octagonDegree octagonVertices
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
      List.toFinset_range, card_filter,show 6*n+2 = 2*(3*n+1) by omega]
  rw [ht, pairColumns]
  simp only [he,sum_add_distrib,sum_ite_irrel,sum_ite_eq,mem_range,sum_const_zero]
  dsimp [a,degAt]
  split_ifs <;> omega

private noncomputable def pathEntry (m i j : ℕ) : ℝ :=
  if i = j then (if i = 0 then 0 else 1) + (if i = m then 0 else 1)
    else if i+1=j ∨ j+1=i then -1 else 0

private lemma edge_gram (i j : Fin (m+1)) :
    (∑ k : Fin m, edgeDiff i k * edgeDiff j k) = pathEntry m i.val j.val := by
  have hx : (∑ k : Fin m, if i = k.castSucc then edgeDiff j k else 0) =
      if i.val=m then 0 else (if j=i then (1:ℝ) else 0) - (if i.val+1=j.val then 1 else 0) := by
    by_cases hi : i.val=m
    · rw [ite_eq_left hi]
      refine sum_eq_zero fun k _ => ite_eq_right ?_
      rw [Fin.ext_iff,Fin.val_castSucc]
      omega
    let a : Fin m := ⟨i.val, by omega⟩
    have ha : a.castSucc = i := Fin.ext rfl
    rw [ite_eq_right hi,sum_eq_single a]
    · rw [ha,ite_eq_left rfl,edgeDiff,ha]
      simp [Fin.ext_iff,a,eq_comm]
    · intro k _ hk
      exact ite_eq_right (fun h => hk (Fin.castSucc_injective _ (h.symm.trans ha.symm)))
    simp
  have hy : (∑ k : Fin m, if i = k.succ then edgeDiff j k else 0) =
      if i.val=0 then 0 else (if j.val+1=i.val then (1:ℝ) else 0) - (if j=i then 1 else 0) := by
    by_cases hi : i.val=0
    · rw [ite_eq_left hi]
      refine sum_eq_zero fun k _ => ite_eq_right ?_
      rw [Fin.ext_iff,Fin.val_succ]
      omega
    let a : Fin m := ⟨i.val-1,by omega⟩
    have ha : a.succ = i := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi))
    rw [ite_eq_right hi,sum_eq_single a]
    · rw [ha,ite_eq_left rfl,edgeDiff,ha]
      have hh : j = a.castSucc ↔ j.val+1=i.val := by
        rw [Fin.ext_iff,Fin.val_castSucc]; dsimp [a]; omega
      simp only [hh]
    · intro k _ hk
      exact ite_eq_right (fun h => hk (Fin.succ_injective _ (h.symm.trans ha.symm)))
    simp
  have hd (k : Fin m) : edgeDiff i k * edgeDiff j k =
      (if i=k.castSucc then edgeDiff j k else 0)-(if i=k.succ then edgeDiff j k else 0) := by
    unfold edgeDiff
    rw [sub_mul,ite_mul,ite_mul,one_mul,zero_mul]
  simp only [hd,sum_sub_distrib,hx,hy,pathEntry]
  rcases eq_or_ne i j with rfl|hne
  · simp
    split_ifs <;> norm_num
  have hij : i.val ≠ j.val := fun e => hne (Fin.ext e)
  simp only [ite_eq_right hne.symm,ite_eq_right hij]
  by_cases h1 : i.val+1=j.val
  · simp [h1,show i.val ≠ m by omega,show j.val+1 ≠ i.val by omega]
  by_cases h2 : j.val+1=i.val
  · simp [h2,h1,show i.val ≠ 0 by omega]
  simp [h1,h2]

private lemma as_gram (w : Fin (m+1) → ℝ) (i j : Fin (m+1)) :
    (column w * ((2:ℝ) • (column w).transpose)) i j =
      2 * pathEntry m i.val j.val /
        (Real.sqrt (w i) * Real.sqrt (w j)) := by
  rw [← edge_gram i j, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.transpose_apply, column, Matrix.of_apply, Matrix.of_apply,
    smul_eq_mul,div_eq_mul_inv,mul_inv]
  ring

private lemma lap_ordinary (n : ℕ) : laplacianBlockA n =
    column (m := 3*n) (fun _ => 1) * ((2:ℝ) • (column (m := 3*n) (fun _ => 1)).transpose) := by
  ext i j
  rw [as_gram]
  have hdiv : ∀ k, 2*k/2=k := by intro k; omega
  have hdiv' : ∀ k, (2*k+1)/2=k := by intro k; omega
  have hne : ∀ i j : Fin (3*n+1), octagonVertex n i ≠ octagonVertexOdd n j := by
    intro u v h
    have ha := congrArg Fin.val h
    dsimp [octagonVertex,octagonVertexOdd] at ha
    omega
  have he : octagonVertex n i = octagonVertex n j ↔ i.val=j.val := by
    unfold octagonVertex
    rw [Fin.ext_iff]
    dsimp
    omega
  simp only [laplacianBlockA, blockA, laplacianMatrix, hne, he, ite_false, Real.sqrt_one, one_mul,
    div_one, degree_eval n _ (octagonVertex n i).isLt]
  rcases eq_or_ne i j with rfl|hij
  · simp [octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv',pathEntry,degAt]
    split_ifs <;> norm_num
  have hij' : i.val ≠ j.val := fun he => hij (Fin.ext he)
  simp [hij',octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv',pathEntry]
  split <;> norm_num

private lemma arithmetic_cut (a b T : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (a*(i:ℝ)+b)*(T-(a*i+b))) =
      -a^2 * m * ((m:ℝ)-1) * (2*m-1) / 6 +
      (a*T-2*a*b) * m * ((m:ℝ)-1) / 2 + b*(T-b)*m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

private lemma mass_one (i : Fin m) :
    mass (m := m) (fun _ => 1) (i.val+1) = (i.val:ℝ)+1 := by
  have he : (univ.filter (fun j : Fin (m+1) => j.val < i.val+1)).card = i.val+1 := by
    calc
      _ = (range (i.val+1)).card := by
        refine card_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h) ?_
        intro k hk
        have hl := mem_range.mp hk
        exact ⟨⟨k, by omega⟩,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
      _ = _ := card_range _
  rw [mass,← sum_filter,sum_const,nsmul_eq_mul,he]
  simp

theorem prove_claim_7 : Audit.A7294.claim_7 := by
  intro n _
  rw [lap_ordinary, path_trace (fun _ => by norm_num)]
  simp only [mass_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have he := arithmetic_cut 1 1 (((3*n+1:ℕ):ℝ)) (3*n)
  rw [← Fin.sum_univ_eq_sum_range] at he
  simp only [one_mul] at he
  rw [he]
  push_cast
  field_simp
  ring

private noncomputable def weights (n : ℕ) (i : Fin (3*n+1)) : ℝ := degAt n i.val

private lemma weight_pos (n : ℕ) (i : Fin (3*n+1)) : 0 < weights n i := by
  have h : 0 < degAt n i.val := by
    unfold degAt
    split_ifs <;> omega
  unfold weights
  exact_mod_cast h

private lemma weight_even (n : ℕ) (i : Fin (3*n+1)) :
    (octagonDegree n (octagonVertex n i).val:ℝ) = weights n i := by
  rw [degree_eval _ _ (octagonVertex n i).isLt]
  simp [weights,octagonVertex]

private lemma weight_odd (n : ℕ) (i : Fin (3*n+1)) :
    (octagonDegree n (octagonVertexOdd n i).val:ℝ) = weights n i := by
  rw [degree_eval _ _ (octagonVertexOdd n i).isLt,
    show (octagonVertexOdd n i).val / 2 = i.val by dsimp [octagonVertexOdd]; omega]
  rfl

private lemma normalized_entry (n : ℕ) (i j : Fin (6*n+2)) :
    normalizedLaplacianMatrix n i j =
      laplacianMatrix n i j /
        (Real.sqrt (octagonDegree n i.val) * Real.sqrt (octagonDegree n j.val)) := by
  have hi : 0 < (octagonDegree n i.val : ℝ) := by
    let k : Fin (3*n+1) := ⟨i.val / 2,by omega⟩
    rw [degree_eval _ _ i.isLt]
    exact weight_pos n k
  rw [normalizedLaplacianMatrix,laplacianMatrix]
  rcases eq_or_ne i j with rfl|hne
  · rw [ite_eq_left rfl,ite_eq_left rfl,Real.mul_self_sqrt hi.le, div_self hi.ne']
  rw [ite_eq_right hne,ite_eq_right hne]
  split
  · rw [Real.sqrt_mul hi.le, neg_div]
  rw [zero_div]

private lemma lap_scaled (n : ℕ) : normalizedLaplacianBlockA n =
    column (weights n) * ((2:ℝ) • (column (weights n)).transpose) := by
  ext i j
  have h0 : laplacianBlockA n i j = 2 * pathEntry (3*n) i.val j.val := by
    rw [lap_ordinary,as_gram, Real.sqrt_one,one_mul,div_one]
  rw [as_gram,←h0, normalizedLaplacianBlockA,blockA,laplacianBlockA,blockA,
    normalized_entry,normalized_entry,weight_even,weight_even,weight_odd, add_div]

private lemma triple_sum {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ range (3*n), f i) = ∑ j ∈ range n, (f (3*j)+f (3*j+1)+f (3*j+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    simp [add_assoc]

private def prefixD (k : ℕ) := 13*(k/3)+3+4*(k%3)

private lemma prefix_mass (n k : ℕ) (hk : k < 3*n) :
    mass (weights n) (k+1) = (prefixD k:ℝ) := by
  induction k with
  | zero =>
    have hh := mass_step (weights n) ⟨0,by omega⟩
    have h0 : mass (weights n) 0 = 0 := by simp [mass]
    simpa [weights,degAt,prefixD,h0,show 0 ≠ 3*n by omega] using hh
  | succ k ih =>
    let j : Fin (3*n+1) := ⟨k+1,by omega⟩
    have hh : mass (weights n) (k+1+1) - mass (weights n) (k+1) = weights n j :=
      mass_step _ j
    have he : prefixD (k+1) = prefixD k + degAt n (k+1) := by
      have aux (q : ℕ) (r : ℕ) (hr : r < 3) :
          prefixD (3*q+r) = 13*q+3+4*r := by
        unfold prefixD
        rw [Nat.mul_add_div (by decide : 0 < 3),Nat.div_eq_of_lt hr,Nat.mul_add_mod,
          Nat.mod_eq_of_lt hr,add_zero]
      have he : 3*(k/3)+k%3=k := by omega
      rw [degAt,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (ne_of_lt hk)]
      rw [←he]
      generalize k/3 = q
      have hk' := Nat.mod_lt k (by decide : 0 < 3)
      interval_cases hr : k%3
      · rw [aux q 0 (by decide),show 3*q+0+1 = 3*q+1 by omega,aux q 1 (by decide)]
        rw [ite_eq_right (by omega)]
      · rw [aux q 1 (by decide),show 3*q+1+1 = 3*q+2 by omega,aux q 2 (by decide)]
        rw [ite_eq_right (by omega)]
      rw [aux q 2 (by decide),show 3*q+2+1 = 3*(q+1)+0 by omega,aux (q+1) 0 (by decide)]
      rw [ite_eq_left (by omega)]
      omega
    rw [he,Nat.cast_add,← ih (by omega)]
    change _ = _ + weights n j
    linarith

private lemma degree_mass (n : ℕ) (hn : 1 ≤ n) : ∑ i, weights n i = 13*(n:ℝ)+1 := by
  let i : Fin (3*n+1) := ⟨3*n,by omega⟩
  have h0 : mass (weights n) (3*n+1) = ∑ j, weights n j :=
    sum_congr rfl fun j _ => ite_eq_left j.isLt
  have ht := mass_step (weights n) i
  have h1 := prefix_mass n (3*n-1) (by omega)
  rw [show 3*n-1+1=3*n by omega] at h1
  have h2 : prefixD (3*n-1) + degAt n (3*n) = 13*n+1 := by
    unfold prefixD degAt
    split_ifs <;> omega
  rw [← h0]
  change mass (weights n) (3*n+1) - mass (weights n) (3*n) = (degAt n (3*n):ℝ) at ht
  rw [h1] at ht
  have h3 : (prefixD (3*n-1):ℝ) + degAt n (3*n) = 13*(n:ℝ)+1 := by exact_mod_cast h2
  linarith

private lemma prefix_triple (q r : ℕ) (hr : r < 3) :
    prefixD (3*q+r) = 13*q+3+4*r := by
  unfold prefixD
  rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hr, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, add_zero]

private lemma weighted_cuts (n : ℕ) (hn : 1 ≤ n) :
    (∑ i : Fin (3*n), mass (weights n) (i.val+1) *
      ((∑ j,weights n j) - mass (weights n) (i.val+1))) =
      (169*(n:ℝ)^3 + 39*(n:ℝ)^2 + 22*(n:ℝ))/2 := by
  let T := 13*(n:ℝ)+1
  let F (c : ℝ) (i : ℕ) := (13*(i:ℝ)+c)*(T-(13*i+c))
  let B (i : ℕ) := (prefixD i:ℝ)*(T - prefixD i)
  have he (i : ℕ) : B (3*i) + B (3*i+1) + B (3*i+2) =
      F 3 i + F 7 i + F 11 i := by
    have h0 := prefix_triple i 0 (by decide)
    rw [Nat.add_zero] at h0
    unfold B F
    rw [h0,prefix_triple i 1 (by decide),prefix_triple i 2 (by decide)]
    push_cast
    ring
  calc
    _ = ∑ i : Fin (3*n), B i.val := by
      refine sum_congr rfl fun i _ => ?_
      rw [degree_mass n hn, prefix_mass n _ i.isLt]
    _ = ∑ i ∈ range n, (F 3 i + F 7 i + F 11 i) := by
      rw [Fin.sum_univ_eq_sum_range B, triple_sum]
      exact sum_congr rfl fun i _ => he i
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib]
      unfold F
      rw [arithmetic_cut,arithmetic_cut,arithmetic_cut]
      unfold T
      ring

theorem prove_claim_9 : Audit.A7294.claim_9 := by
  intro n hn
  rw [lap_scaled,path_trace (weight_pos _),weighted_cuts n hn,degree_mass n hn]
  field_simp
  ring

variable {n : ℕ}

private abbrev Node (n : ℕ) := Fin (6*n+2)
private abbrev Cell (n : ℕ) := Fin (3*n+1)

private def level (i : Node n) : Cell n := ⟨i.val / 2,by omega⟩

private lemma level_left (c : Cell n) : level (octagonVertex n c) = c := by
  ext
  simp [level,octagonVertex]

private lemma level_right (c : Cell n) : level (octagonVertexOdd n c) = c := by
  ext
  dsimp [level,octagonVertexOdd]
  omega

private lemma split_levels {R : Type} [AddCommMonoid R] (f : Node n → R) :
    (∑ i, f i) = ∑ j : Cell n, (f (octagonVertex n j) + f (octagonVertexOdd n j)) := by
  let g (k : ℕ) : R := if hk : k < 6*n+2 then f ⟨k,hk⟩ else 0
  have he (i : Node n) : g i.val = f i := dite_eq_left i.isLt
  conv_lhs => simp only [← he]
  rw [Fin.sum_univ_eq_sum_range g,show 6*n+2 = 2*(3*n+1) by omega, pairColumns,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· + ·) (he (octagonVertex n j)) (he (octagonVertexOdd n j))

private def chord (k : ℕ) : ℝ := if k%3=0 then 1 else 0

private noncomputable def splitRate (n k : ℕ) : ℝ := (degAt n k:ℝ) + chord k

private lemma rate_positive (n : ℕ) (i : Cell n) : 0 < splitRate n i.val := by
  have h : 0 < (degAt n i.val:ℝ) := weight_pos n i
  have hc : 0 ≤ chord i.val := by unfold chord; split <;> norm_num
  exact add_pos_of_pos_of_nonneg h hc

private noncomputable def potentialAt (u : Node n) (k : ℕ) : ℝ :=
  (↑(min k (level u).val):ℝ) / 4

private noncomputable def kick (u x : Node n) : ℝ :=
  if level x = level u then
    (if x = u then (1:ℝ) else -1) / (2 * splitRate n (level x).val)
  else 0

private noncomputable def green (u x : Node n) : ℝ :=
  potentialAt u (level x).val + kick u x

private lemma possible_nodes (u : Node n) (c : Cell n) (h : level u = c) :
    u = octagonVertex n c ∨ u = octagonVertexOdd n c := by
  have hh : u.val/2 = c.val := congrArg Fin.val h
  rw [Fin.ext_iff,Fin.ext_iff]
  dsimp [octagonVertex,octagonVertexOdd]
  omega

private lemma distinct_nodes (c : Cell n) : octagonVertex n c ≠ octagonVertexOdd n c := by
  intro h
  have hh := congrArg Fin.val h
  dsimp [octagonVertex,octagonVertexOdd] at hh
  omega

private lemma opposite_kick (u : Node n) (c : Cell n) :
    kick u (octagonVertex n c) + kick u (octagonVertexOdd n c) = 0 := by
  rw [kick,kick,level_left,level_right]
  by_cases he : c = level u
  · rcases possible_nodes u c he.symm with hh|hh
    · simp only [ite_eq_left he]
      rw [ite_eq_left hh.symm,ite_eq_right (show octagonVertexOdd n c ≠ u by
        rw [hh]; exact (distinct_nodes c).symm)]
      ring
    simp only [ite_eq_left he]
    rw [ite_eq_left hh.symm, ite_eq_right (show octagonVertex n c ≠ u by
      rw [hh]; exact distinct_nodes c)]
    ring
  simp [he]

private lemma level_sum (u : Node n) (c : Cell n) :
    green u (octagonVertex n c) + green u (octagonVertexOdd n c) = 2 * potentialAt u c.val := by
  rw [green,green,level_left,level_right]
  linarith only [opposite_kick u c]

private lemma kick_identity (u x : Node n) :
    splitRate n (level x).val * kick u x =
      (if x=u then 1 else 0) - (if level x = level u then (1:ℝ)/2 else 0) := by
  have hp := rate_positive n (level x)
  unfold kick
  rcases eq_or_ne x u with rfl|hne
  · simp only [ite_true]; field_simp; ring
  rw [ite_eq_right hne]
  split
  · field_simp; ring
  ring

private lemma paired_neighbors (u x : Node n) (c : Cell n) :
    (if octagonAdj x.val (octagonVertex n c).val then green u (octagonVertex n c) else 0) +
    (if octagonAdj x.val (octagonVertexOdd n c).val then green u (octagonVertexOdd n c) else 0) =
      (if (level x).val+1 = c.val then 2 * potentialAt u c.val else 0) +
      (if c.val+1 = (level x).val then 2 * potentialAt u c.val else 0) +
      (if level x = c then chord c.val * (2 * potentialAt u c.val - green u x) else 0) := by
  have hl : (octagonVertex n c).val/2=c.val := congrArg Fin.val (level_left c)
  have hr : (octagonVertexOdd n c).val/2=c.val := congrArg Fin.val (level_right c)
  have he : x.val/2=(level x).val := rfl
  by_cases hc : level x = c
  · have hsep := distinct_nodes c
    have hc' : x.val/2 = c.val := congrArg Fin.val hc
    rw [ite_eq_left hc,hc]
    simp only [Nat.add_one_ne_self,ite_false,zero_add,chord]
    by_cases h3 : c.val%3=0
    · have hrel (y : Node n) (hy : y.val/2=c.val) :
          octagonAdj x.val y.val = true ↔ x ≠ y := by
        simp [octagonAdj,hc',hy,h3,Fin.ext_iff]
      simp only [hrel _ hl,hrel _ hr,ite_eq_left h3,one_mul]
      have hh := level_sum u c
      rcases possible_nodes x c hc with hx|hx <;> rw [hx] <;>
        simp [hsep,hsep.symm] <;> linarith
    simp [octagonAdj,hl,hr,hc',h3]
  have hn : (level x).val ≠ c.val := fun h => hc (Fin.ext h)
  simp only [octagonAdj, Bool.or_eq_true, Bool.and_eq_true,beq_iff_eq, hl, hr, he,
    hn, and_false, false_and, or_false, ite_eq_right hc, add_zero]
  by_cases h : (level x).val+1 = c.val
  · have hx : c.val+1 ≠ (level x).val := by omega
    simp [h,hx,level_sum]
  by_cases h' : c.val+1 = (level x).val
  · simp [h,h',level_sum]
  simp [h,h']

private lemma path_flow (u : Node n) (a : Cell n) :
    ((degAt n a.val:ℝ) - chord a.val) * potentialAt u a.val -
      (∑ c : Cell n, if a.val+1=c.val then 2 * potentialAt u c.val else 0) -
      (∑ c : Cell n, if c.val+1=a.val then 2 * potentialAt u c.val else 0) =
      (if a = level u then (1:ℝ)/2 else 0) - (if a.val = 0 then (1:ℝ)/2 else 0) := by
  have hr : (∑ c : Cell n, if a.val+1=c.val then 2 * potentialAt u c.val else 0) =
      (if a.val = 3*n then 0 else 2 * potentialAt u (a.val+1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if a.val+1=j then 2*potentialAt u j else 0), sum_ite_eq]
    simp only [mem_range]
    split_ifs <;> first | rfl | omega
  have hl : (∑ c : Cell n, if c.val+1=a.val then 2 * potentialAt u c.val else 0) =
      (if a.val = 0 then 0 else 2 * potentialAt u (a.val-1)) := by
    by_cases ha : a.val=0
    · simp [ha]
    have hh (c : Cell n) : c.val+1=a.val ↔ c.val=a.val-1 := by omega
    simp only [hh,ite_eq_right ha]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j=a.val-1 then 2*potentialAt u j else 0), sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
  rw [hr,hl]
  have hc : (degAt n a.val:ℝ) - chord a.val =
      (if a.val=0 then (0:ℝ) else 2) + (if a.val=3*n then 0 else 2) := by
    unfold degAt chord
    split_ifs <;> norm_num
  rw [hc]
  have left :
      (if a.val=0 then (0:ℝ) else 2) * potentialAt u a.val -
        (if a.val=0 then 0 else 2*potentialAt u (a.val-1)) =
      if 0 < a.val ∧ a.val ≤ (level u).val then (1:ℝ)/2 else 0 := by
    by_cases h0 : a.val = 0
    · simp [h0]
    simp only [ite_eq_right h0,potentialAt]
    rcases le_or_gt a.val (level u).val with h|h
    · rw [ite_eq_left (And.intro (by omega : 0 < a.val) h),min_eq_left h,
        min_eq_left (by omega : a.val-1 ≤ (level u).val),Nat.cast_sub (by omega : 1 ≤ a.val)]
      push_cast
      ring
    rw [ite_eq_right (by omega : ¬(0 < a.val ∧ a.val ≤ (level u).val)),
      min_eq_right h.le,min_eq_right (by omega : (level u).val ≤ a.val-1)]
    ring
  have right :
      (if a.val=3*n then (0:ℝ) else 2) * potentialAt u a.val -
        (if a.val=3*n then 0 else 2*potentialAt u (a.val+1)) =
      if a.val < (level u).val then -(1:ℝ)/2 else 0 := by
    by_cases h0 : a.val = 3*n
    · simp [h0,show ¬3*n < (level u).val by omega]
    simp only [ite_eq_right h0,potentialAt]
    rcases lt_or_ge a.val (level u).val with h|h
    · rw [ite_eq_left h,min_eq_left h.le,min_eq_left (by omega : a.val+1 ≤ (level u).val)]
      push_cast
      ring
    rw [ite_eq_right (not_lt.mpr h),min_eq_right h,min_eq_right (by omega : (level u).val ≤ a.val+1)]
    ring
  have comb :
      (if 0 < a.val ∧ a.val ≤ (level u).val then (1:ℝ)/2 else 0) +
        (if a.val < (level u).val then -(1:ℝ)/2 else 0) =
      (if a = level u then (1:ℝ)/2 else 0) - (if a.val = 0 then (1:ℝ)/2 else 0) := by
    simp only [Fin.ext_iff]
    split_ifs <;> first | ring; done | omega
  rw [←comb,←left,←right]
  ring

private lemma green_lap (u x : Node n) :
    (laplacianMatrix n *ᵥ green u) x =
      (if x = u then 1 else 0) - (if (level x).val = 0 then 1/2 else 0) := by
  have had (y : Node n) : laplacianMatrix n x y * green u y =
      (if x=y then (degAt n (level x).val:ℝ) * green u x else 0) -
      (if octagonAdj x.val y.val then green u y else 0) := by
    rcases eq_or_ne x y with rfl|hne
    · simp [laplacianMatrix,degree_eval _ _ x.isLt,level,octagonAdj]
    rw [laplacianMatrix,ite_eq_right hne,ite_eq_right hne]
    split <;> simp
  change (∑ y, laplacianMatrix n x y * green u y) = _
  simp only [had,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [split_levels (fun y => if octagonAdj x.val y.val then green u y else 0)]
  simp only [paired_neighbors,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  have hh := path_flow u (level x)
  have hk := kick_identity u x
  unfold splitRate at hk
  unfold green
  linarith only [hh,hk]

private lemma kill_constant (x : Node n) (a : ℝ) :
    (laplacianMatrix n *ᵥ (fun _ => a)) x = 0 := by
  have he : (∑ y : Node n, if octagonAdj x.val y.val then (1:ℝ) else 0) =
      (octagonDegree n x.val:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if octagonAdj x.val j then (1:ℝ) else 0)]
    unfold octagonDegree octagonVertices
    rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.toFinset_filter,List.toFinset_range,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have had (y : Node n) : laplacianMatrix n x y =
      (if x=y then (octagonDegree n x.val:ℝ) else 0) -
      (if octagonAdj x.val y.val then 1 else 0) := by
    rcases eq_or_ne x y with rfl|hne
    · simp [laplacianMatrix,octagonAdj]
    simp [laplacianMatrix,hne]
    split <;> simp
  change (∑ y, laplacianMatrix n x y * a) = 0
  rw [←Finset.sum_mul]
  simp only [had,sum_sub_distrib,he,sum_ite_eq,mem_univ,ite_true,sub_self,zero_mul]

private abbrev Ground (n : ℕ) := {i : Fin (6*n+2) // i ≠ 0}

private noncomputable def volts (u v : Node n) (x : Node n) :=
  green u x - green v x - (green u 0 - green v 0)

private lemma reduced_action (u v : Node n) :
    reducedLaplacian n *ᵥ (fun x : Ground n => volts u v x.val) = voltageDiff n u v := by
  have hfull : volts u v = green u - green v - (fun _ => green u 0 - green v 0) := rfl
  have h0 : volts u v 0 = 0 := sub_self _
  funext x
  have ht : (laplacianMatrix n *ᵥ volts u v) x.val = voltageDiff n u v x := by
    rw [hfull, Matrix.mulVec_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply,
      kill_constant,green_lap,green_lap,sub_zero,sub_sub_sub_cancel_right]
    rfl
  rw [←ht]
  symm
  change (∑ y : Node n, laplacianMatrix n x.val y * volts u v y) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun y : Node n => y ≠ 0)]
  have hz : (∑ y : {y : Node n // ¬y ≠ 0}, laplacianMatrix n x.val y.val * volts u v y.val) = 0 := by
    exact sum_eq_zero fun y _ => by rw [not_not.mp y.property,h0,mul_zero]
  rw [hz, add_zero]
  rfl

private lemma reduced_unit (n : ℕ) : IsUnit (reducedLaplacian n).det := by
  let B : Matrix (Ground n) (Ground n) ℝ := Matrix.of fun x y => volts y.val 0 x.val
  have h : reducedLaplacian n * B = 1 := by
    ext x y
    change (reducedLaplacian n *ᵥ (fun a : Ground n => volts y.val 0 a.val)) x = _
    rw [reduced_action,voltageDiff, Matrix.one_apply]
    simp [x.property,Subtype.val_inj]
  exact IsUnit.of_mul_eq_one B.det (by rw [←Matrix.det_mul,h,Matrix.det_one])

private lemma evaluate_at (u : Node n) (f : Node n → ℝ) (h0 : f 0 = 0) :
    (∑ x : Ground n, (if x.val = u then (1:ℝ) else 0) * f x.val) = f u := by
  by_cases hu : u = 0
  · subst u
    rw [h0]
    refine sum_eq_zero fun x _ => ?_
    simp [x.property]
  let y : Ground n := ⟨u,hu⟩
  rw [sum_eq_single y]
  · simp [y]
  · intro x _ h
    rw [ite_eq_right (show ¬ x.val = u from fun h' => h (Subtype.ext h')),zero_mul]
  simp

private lemma resistance_formula (u v : Node n) :
    resistanceDistance n u v = green u u - green u v + (green v v - green v u) := by
  have hinv : (reducedLaplacian n)⁻¹ *ᵥ voltageDiff n u v =
      (fun x : Ground n => volts u v x.val) := by
    rw [←reduced_action,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (reduced_unit n),
      Matrix.one_mulVec]
  have hz : volts u v 0 = 0 := sub_self _
  rw [resistanceDistance,hinv,dotProduct]
  simp only [voltageDiff,sub_mul,sum_sub_distrib]
  rw [evaluate_at u _ hz,evaluate_at v _ hz]
  unfold volts
  ring

private lemma pair_exchange (F : Node n → Node n → ℝ) (h : ∀ i, F i i = 0) :
    pairSum n (fun i j => F i j + F j i) = ∑ i, ∑ j, F i j := by
  have he (i j : Node n) : (if i < j then F i j else 0) + (if j < i then F i j else 0) = F i j := by
    rcases lt_trichotomy i j with h1|rfl|h1
    · simp [h1,not_lt.mpr h1.le]
    · simp [h]
    simp [h1,not_lt.mpr h1.le]
  unfold pairSum
  simp only [sum_add_distrib,sum_filter]
  rw [sum_comm (f := fun i j => if i < j then F j i else 0), ←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => he i j

private noncomputable def along (w : Cell n → ℝ) (u v : Node n) :=
  w (level u) * w (level v) * (green u u - green u v)

private noncomputable def charge (w : Cell n → ℝ) :=
  pairSum n (fun u v => w (level u) * w (level v) * resistanceDistance n u v)

private lemma cell_charge (w : Cell n → ℝ) :
    charge w = ∑ i, ∑ j, w i * w j *
      (((i.val:ℝ) - (↑(min i.val j.val):ℝ)) + 2 / splitRate n i.val) := by
  have he (u v : Node n) : w (level u) * w (level v) * resistanceDistance n u v =
      along w u v + along w v u := by
    rw [resistance_formula,along,along]
    ring
  have hd (u : Node n) : green u u =
      ((level u).val:ℝ)/4 + 1 / (2 * splitRate n (level u).val) := by
    simp [green,kick,potentialAt]
  have hf (u : Node n) (j : Cell n) :
      along w u (octagonVertex n j) + along w u (octagonVertexOdd n j) =
      w (level u) * w j *
        (2 * green u u - 2 * potentialAt u j.val) := by
    rw [along,along,level_left,level_right]
    linear_combination - w (level u) * w j * level_sum u j
  unfold charge
  simp_rw [he]
  rw [pair_exchange _ (fun i => by simp [along]),split_levels]
  refine sum_congr rfl fun i _ => ?_
  rw [split_levels, split_levels, ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hf,hf,hd,hd, potentialAt,potentialAt,level_left,level_right,min_comm j.val]
  ring

private noncomputable def orderedCuts (w : Fin (m+1) → ℝ) :=
  ∑ e : Fin m, mass w (e.val+1) * ((∑ j,w j) - mass w (e.val+1))

private noncomputable def pay (i j : Fin (m+1)) (e : Fin m) :=
  if j.val ≤ e.val ∧ e.val < i.val then (1:ℝ) else 0

private lemma count_pay (i j : Fin (m+1)) :
    (i.val:ℝ) - (↑(min i.val j.val):ℝ) = ∑ e : Fin m, pay i j e := by
  have hc : (univ.filter (fun e : Fin m => j.val ≤ e.val ∧ e.val < i.val)).card =
      i.val - j.val := by
    calc
      _ = (Ico j.val i.val).card := by
        refine card_bij (fun e _ => e.val)
          (fun _ he => mem_Ico.mpr (mem_filter.mp he).2)
          (fun _ _ _ _ h => Fin.ext h) ?_
        intro a ha
        have ht := mem_Ico.mp ha
        exact ⟨⟨a,by omega⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
      _ = _ := Nat.card_Ico _ _
  unfold pay
  rw [←sum_filter,sum_const,nsmul_eq_mul,hc,mul_one]
  rcases le_total i.val j.val with h|h
  · rw [min_eq_left h,sub_self,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  rw [min_eq_right h,Nat.cast_sub h]

private lemma total_cut (w : Fin (m+1) → ℝ) :
    (∑ i, ∑ j, w i * w j * ((i.val:ℝ) - (↑(min i.val j.val):ℝ))) = orderedCuts w := by
  simp only [count_pay, Finset.mul_sum]
  have he (i : Fin (m+1)) :
      (∑ j, ∑ e, w i * w j * pay i j e) = ∑ e, ∑ j, w i * w j * pay i j e := sum_comm
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hcut : (∑ i, w i) - mass w (e.val+1) =
      ∑ i, if e.val < i.val then w i else 0 := by
    rw [mass, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | ring; done | omega
  rw [hcut,mul_comm,mass,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold pay
  split_ifs <;> first | ring; done | omega

private lemma total_charge (w : Cell n → ℝ) :
    charge w = orderedCuts w +
      2 * (∑ i, w i) * ∑ i, w i / splitRate n i.val := by
  rw [cell_charge]
  simp only [mul_add, sum_add_distrib]
  rw [total_cut]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun j _ => by ring

private lemma flat_cuts (n : ℕ) :
    orderedCuts (m := 3*n) (fun _ => 1) = (n:ℝ)*(3*n+1)*(3*n+2)/2 := by
  unfold orderedCuts
  simp only [mass_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have he := arithmetic_cut 1 1 (((3*n+1:ℕ):ℝ)) (3*n)
  rw [← Fin.sum_univ_eq_sum_range] at he
  simp only [one_mul] at he
  rw [he]
  push_cast
  ring

private lemma diagonal_reciprocal (k : ℕ) (d : Fin k → ℝ) :
    inverseSum k (diagonal d) = ∑ i, (d i)⁻¹ := by
  have hh : (diagonal d).charpoly.roots = univ.val.map d := by
    rw [Matrix.charpoly_diagonal]
    have hp := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map d)
    rw [Multiset.map_map] at hp
    exact hp
  rw [inverseSum,characteristicRoots,hh,Multiset.map_map]
  rfl

private lemma anti_lap (n : ℕ) :
    laplacianBlockS n = diagonal (fun i : Cell n => splitRate n i.val) := by
  ext i j
  have hdiv : ∀ k, 2*k/2=k := by intro k; omega
  have hdiv' : ∀ k, (2*k+1)/2=k := by intro k; omega
  have he : octagonVertex n i = octagonVertex n j ↔ i.val = j.val := by
    unfold octagonVertex
    rw [Fin.ext_iff]
    dsimp
    omega
  have hne : octagonVertex n i ≠ octagonVertexOdd n j := by
    intro h
    have ha := congrArg Fin.val h
    dsimp [octagonVertex,octagonVertexOdd] at ha
    omega
  rw [laplacianBlockS,blockS,laplacianMatrix,laplacianMatrix,
    Matrix.diagonal_apply,ite_eq_right hne,degree_eval _ _ (octagonVertex n i).isLt]
  rcases eq_or_ne i j with rfl|hij
  · simp [splitRate,chord,octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv']
    split <;> ring
  have hne' := mt he.mp (show i.val ≠ j.val from fun h => hij (Fin.ext h))
  simp only [ite_eq_right hij,ite_eq_right hne']
  have h0 : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp [octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv',h0]

private lemma anti_weighted (n : ℕ) : normalizedLaplacianBlockS n =
    diagonal (fun i : Cell n => splitRate n i.val / weights n i) := by
  ext i j
  have hs : laplacianBlockS n i j = (diagonal (fun i : Cell n => splitRate n i.val)) i j :=
    congrArg (fun A => A i j) (anti_lap n)
  rw [normalizedLaplacianBlockS,blockS,normalized_entry,normalized_entry,weight_even,
    weight_even,weight_odd,←sub_div]
  rw [laplacianBlockS, blockS] at hs
  rw [hs,diagonal_apply,diagonal_apply]
  rcases eq_or_ne i j with rfl|h
  · rw [Real.mul_self_sqrt (weight_pos n i).le,ite_eq_left rfl,ite_eq_left rfl]
  simp [h]

private lemma sum_by_kind (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ i : Cell n, f (degAt n i.val)) =
      2*f 3 + 2*(n:ℝ)*f 4 + ((n:ℝ)-1)*f 5 := by
  have hend : degAt n (3*n) = 3 := by
    simp [degAt,show n ≠ 0 by omega]
  have hstep (j : ℕ) (hj : j < n) :
      f (degAt n (3*j)) + f (degAt n (3*j+1)) + f (degAt n (3*j+2)) =
        ((f 5 + f 4 + f 4) + (if j = 0 then f 3 - f 5 else 0)) := by
    have h1 : degAt n (3*j+1) = 4 := by
      rw [degAt,ite_eq_right (by omega : ¬ 3*j+1=0),ite_eq_right (by omega : ¬ 3*j+1=3*n),Nat.mul_add_mod]
      rfl
    have h2 : degAt n (3*j+2) = 4 := by
      rw [degAt,ite_eq_right (by omega : ¬ 3*j+2=0),ite_eq_right (by omega : ¬ 3*j+2=3*n),Nat.mul_add_mod]
      rfl
    rw [h1,h2]
    by_cases h : j=0
    · rw [ite_eq_left h,show degAt n (3*j)=3 by unfold degAt; split_ifs <;> omega]
      ring
    rw [ite_eq_right h,show degAt n (3*j)=5 by unfold degAt; split_ifs <;> omega]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun j => f (degAt n j)),sum_range_succ,hend,triple_sum]
  rw [sum_congr rfl (fun j hj => hstep j (mem_range.mp hj)),sum_add_distrib,sum_ite_eq',
    ite_eq_left (mem_range.mpr hn),sum_const,card_range,nsmul_eq_mul]
  ring

private lemma degree_kind (n : ℕ) (hn : 1 ≤ n) (i : Cell n) :
    splitRate n i.val = if degAt n i.val = 5 then 6 else 4 := by
  unfold splitRate chord degAt
  split_ifs <;> first | norm_num; done | omega

private lemma flat_rates (n : ℕ) (hn : 1 ≤ n) :
    (∑ i : Cell n, 1 / splitRate n i.val) = (2*(n:ℝ)+1)/3 := by
  have hh := sum_by_kind n hn (fun k => if k = 5 then 1/6 else 1/4)
  simp only [degree_kind n hn,div_ite]
  norm_num at hh
  linarith

private lemma weighted_rates (n : ℕ) (hn : 1 ≤ n) :
    (∑ i : Cell n, weights n i / splitRate n i.val) = (17*(n:ℝ)+4)/6 := by
  have hh := sum_by_kind n hn (fun k => (k:ℝ) / if k = 5 then 6 else 4)
  simp only [degree_kind n hn, weights]
  norm_num at hh
  linarith

private lemma Kf_charge (n : ℕ) : kirchhoffIndex n = charge (n := n) (fun _ => 1) := by
  simp [charge,kirchhoffIndex]

private lemma weighted_charge (n : ℕ) :
    multiplicativeDegreeKirchhoffIndex n = charge (weights n) := by
  have he (i : Node n) : (octagonDegree n i.val : ℝ) = weights n (level i) := by
    rw [degree_eval n _ i.isLt]
    rfl
  simp only [multiplicativeDegreeKirchhoffIndex,charge,he]

theorem prove_claim_1 : Audit.A7294.claim_1 := by
  intro n hn
  rw [Kf_charge,total_charge,flat_cuts,flat_rates n hn]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast
  ring

theorem prove_claim_3 : Audit.A7294.claim_3 := by
  intro n hn
  rw [weighted_charge,total_charge,weighted_rates n hn,degree_mass n hn,
    orderedCuts,weighted_cuts n hn]
  ring

theorem prove_claim_6 : Audit.A7294.claim_6 := by
  intro n hn
  rw [prove_claim_1 n hn,prove_claim_7 n hn,anti_lap,diagonal_reciprocal]
  have ht := flat_rates n hn
  simp only [one_div] at ht
  rw [ht]
  ring

theorem prove_claim_8 : Audit.A7294.claim_8 := by
  intro n hn
  rw [prove_claim_3 n hn,prove_claim_9 n hn,anti_weighted,diagonal_reciprocal]
  simp only [inv_div]
  rw [weighted_rates n hn]
  field_simp
  ring

private def spacing (x y : ℕ) := x/2 - y/2 + (y/2 - x/2)

private lemma dist_bounds (hn : 1 ≤ n) (u v : Node n) :
    spacing u.val v.val ≤ octagonDistance n u.val v.val ∧
      octagonDistance n u.val v.val ≤ spacing u.val v.val + 2 := by
  have low (k x : ℕ) (he : reachOctagon n x v.val k = true) : spacing x v.val ≤ k := by
    induction k generalizing x with
    | zero => simp [reachOctagon] at he; simp [he,spacing]
    | succ k ih =>
      simp only [reachOctagon,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at he
      rcases he with rfl|⟨y,_,ha,h⟩
      · simp [spacing]
      have := ih y h
      simp [octagonAdj] at ha
      unfold spacing at *
      omega
  have jump (x y : ℕ) (ha : x/2+1=y/2 ∨ y/2+1=x/2) : octagonAdj x y = true := by
    simp [octagonAdj]; tauto
  have high (k x : ℕ) (hx : x < 6*n+2) (h : spacing x v.val = k) :
      reachOctagon n x v.val (k+2) = true := by
    induction k generalizing x with
    | zero =>
      unfold spacing at h
      let y := if x/2=0 then 2 else 2*(x/2-1)
      have h1 : y < 6*n+2 := by unfold y; split <;> omega
      have h2 : octagonAdj x y = true := jump _ _ (by unfold y; split <;> omega)
      have h3 : octagonAdj y v.val = true := jump _ _ (by unfold y; split <;> omega)
      simp only [reachOctagon,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,
        octagonVertices,List.mem_range]
      exact .inr ⟨y,h1,h2,.inr ⟨v.val,v.isLt,h3,rfl⟩⟩
    | succ k ih =>
      let y := if x/2 < v.val/2 then 2*(x/2+1) else 2*(x/2-1)
      unfold spacing at h
      have h1 : y < 6*n+2 := by unfold y; split <;> omega
      have h2 : octagonAdj x y = true := jump _ _ (by unfold y; split <;> omega)
      have h3 : spacing y v.val = k := by unfold spacing y; split <;> omega
      rw [reachOctagon,Bool.or_eq_true,List.any_eq_true]
      exact .inr ⟨y,List.mem_range.mpr h1,by rw [h2,ih y h1 h3]; rfl⟩
  have ht := high _ u.val u.isLt rfl
  have hl : spacing u.val v.val + 2 < 6*n+2 := by unfold spacing; omega
  unfold octagonDistance
  cases he : (List.range (6*n+2)).find? (reachOctagon n u.val v.val) with
  | none => have := List.find?_range_eq_none.mp he _ hl; simp [ht] at this
  | some k =>
    obtain ⟨hk,_,hmin⟩ := List.find?_range_eq_some.mp he
    refine ⟨low k _ hk,le_of_not_gt fun h => ?_⟩
    have := hmin _ h
    simp [ht] at this

private lemma sum_list (l : List ℕ) (f : ℕ → ℕ) (hl : l.Nodup) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp hl
    simp [ha,ih h]

private noncomputable def metricCount (w : Cell n → ℝ) := pairSum n
  (fun u v => w (level u) * w (level v) * (octagonDistance n u.val v.val:ℝ))

private lemma list_metric (b : Bool) (w : Cell n → ℝ)
    (hw : ∀ u : Node n, w (level u) = if b then (octagonDegree n u.val:ℝ) else 1) :
    (totalDistance n b:ℝ) = metricCount w := by
  unfold totalDistance metricCount pairSum octagonVertices
  rw [sum_list _ _ List.nodup_range,List.toFinset_range,←Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_list _ _ (List.nodup_range.filter _), List.toFinset_filter,List.toFinset_range,
    sum_filter,← Fin.sum_univ_eq_sum_range,Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [hw,hw]
  by_cases h : i.val < j.val <;> cases b <;> simp [h,Fin.lt_def]
  ring

private lemma metric_limits (hn : 1 ≤ n) (w : Cell n → ℝ) (hw : ∀ i, 0 < w i) :
    4 * orderedCuts w ≤ metricCount w ∧
      metricCount w ≤ 4 * orderedCuts w + 8 * (∑ i, w i)^2 := by
  let F (i j : Cell n) := w i * w j * ((i.val:ℝ) - (↑(min i.val j.val):ℝ))
  let P (u v : Node n) := w (level u) * w (level v)
  have hh :
      pairSum n (fun u v => P u v * (spacing u.val v.val:ℝ)) = 4 * orderedCuts w := by
    have he (u v : Node n) :
        P u v * (spacing u.val v.val:ℝ) = F (level u) (level v) + F (level v) (level u) := by
      unfold P F spacing level
      dsimp
      rcases le_total (u.val/2) (v.val/2) with h|h
      · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,min_eq_left h,min_eq_right h]
        ring
      simp only [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,min_eq_right h,min_eq_left h]
      ring
    have hz (u : Node n) : F (level u) (level u) = 0 := by simp [F]
    simp_rw [he]
    rw [pair_exchange (fun u v => F (level u) (level v)) hz, ←total_cut]
    have hg (u : Node n) : (∑ v : Node n, F (level u) (level v)) =
        2 * ∑ j, F (level u) j := by
      rw [split_levels,Finset.mul_sum]
      simp [level_left,level_right,two_mul]
    simp_rw [hg]
    rw [split_levels,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [level_left,level_right]
    unfold F
    ring
  have hp (u v : Node n) : 0 ≤ P u v := (mul_pos (hw _) (hw _)).le
  rw [←hh]
  change _ ≤ pairSum n (fun u v => P u v * (octagonDistance n u.val v.val:ℝ)) ∧ _
  constructor
  · exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (dist_bounds hn u v).1) (hp u v)
  have hb : pairSum n (fun u v => P u v * 2) ≤ 8 * (∑ i, w i)^2 := by
    have ht : ∑ u : Node n, w (level u) = 2 * ∑ i, w i := by
      rw [split_levels,Finset.mul_sum]
      simp [level_left, level_right,two_mul]
    calc
      _ ≤ ∑ u, ∑ v, P u v * 2 := sum_le_sum fun u _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
          exact mul_nonneg (hp _ _) (by norm_num)
      _ = _ := by
        simp only [P,← Finset.sum_mul,← Finset.mul_sum,ht]
        ring
  refine le_trans ?_ (add_le_add_right hb _)
  unfold metricCount pairSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  change P u v * _ ≤ P u v * _ + P u v * 2
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (dist_bounds hn u v).2) (hp u v)

private lemma ratio_control (hn : 1 ≤ n) (w : Cell n → ℝ) (hw : ∀ i, 0 < w i)
    (hs : (∑ i, w i) ≤ 14*n) (hc : (n:ℝ)^3 ≤ orderedCuts w) :
    dist (charge w / metricCount w) (1/4) ≤ 98 / (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := total_pos hw
  obtain ⟨hl,hu⟩ := metric_limits hn w hw
  have hd : 0 < metricCount w := by linarith [pow_pos hp 3]
  have h1 : 0 ≤ ∑ i, w i / splitRate n i.val :=
    sum_nonneg fun i _ => (div_pos (hw _) (rate_positive n i)).le
  have h2 : (∑ i, w i / splitRate n i.val) ≤ ∑ i, w i := by
    refine sum_le_sum fun i _ => div_le_self (hw i).le ?_
    rw [degree_kind n hn]
    split <;> norm_num
  have hcost : |charge w - metricCount w * (1/4)| ≤ 392 * (n:ℝ)^2 := by
    rw [total_charge,abs_le]
    have hb := pow_le_pow_left₀ ht.le hs 2
    have h3 := mul_nonneg ht.le h1
    have h4 := mul_le_mul_of_nonneg_left h2 ht.le
    constructor <;> linarith only [hl,hu,hb,h3,h4]
  rw [Real.dist_eq,div_sub' hd.ne', abs_div,abs_of_pos hd,
    div_le_div_iff₀ hd hp]
  calc
    _ ≤ 392 * (n:ℝ)^2 * n := mul_le_mul_of_nonneg_right hcost hp.le
    _ ≤ _ := by linarith only [hl,hc]

open Filter Topology

private lemma quarter_limit (f : ℕ → ℝ)
    (h : ∀ n, 1 ≤ n → dist (f n) (1/4) ≤ 98 / (n:ℝ)) :
    Tendsto f atTop (𝓝 (1/4)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_atTop.2 ⟨1,h⟩) (tendsto_const_div_atTop_nhds_zero_nat _)

theorem prove_claim_2 : Audit.A7294.claim_2 := by
  apply quarter_limit
  intro n hn
  rw [Kf_charge,wienerIndex,list_metric false (n := n) (fun _ => 1) (by simp)]
  apply ratio_control hn _ (fun _ => by norm_num)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    push_cast
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [flat_cuts]
  linarith [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,Nat.cast_nonneg (α := ℝ) n]

theorem prove_claim_5 : Audit.A7294.claim_5 := by
  apply quarter_limit
  intro n hn
  have hw (u : Node n) : weights n (level u) =
      if true then (octagonDegree n u.val:ℝ) else 1 := by
    rw [degree_eval n _ u.isLt]
    rfl
  rw [weighted_charge,gutmanIndex,list_metric true _ hw]
  apply ratio_control hn _ (weight_pos n)
  · rw [degree_mass n hn]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [orderedCuts,weighted_cuts n hn]
  linarith [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,Nat.cast_nonneg (α := ℝ) n]

end Sub.S8133
