import Mathlib
import Audit.A7118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8425

open Audit.A7118

open Finset SimpleGraph
open scoped Classical

variable {V : Type}

private noncomputable def nz (S : Finset V) (v : V → ℝ) := S.filter fun i => v i ≠ 0

private lemma nz_erase (S : Finset V) (v : V → ℝ) (x : V) :
    (nz S v).card ≤ (nz (S.erase x) v).card + 1 := by
  apply le_trans _ (card_insert_le x (nz (S.erase x) v))
  apply card_le_card
  intro i hi
  by_cases h : i = x
  · exact mem_insert.mpr (.inl h)
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨h,hi⟩,hn⟩))

-- The error in the supporting inequality is strictly positive on
-- any nonzero entry other than the one chosen as the maximum.
private lemma tail_cubes (S : Finset V) (v : V → ℝ) {A : ℝ}
    (ha : 0 ≤ A) (hu : ∀ i ∈ S, v i ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ A ∧
      2*(∑ i ∈ S, v i^3) ≤ 3*B*(∑ i ∈ S, v i^2) - B^3 ∧
      (2*(∑ i ∈ S, v i^3) = 3*B*(∑ i ∈ S, v i^2) - B^3 → (nz S v).card ≤ 1) := by
  by_cases h : ∃ j ∈ S, 0 < v j
  · obtain ⟨j,hj,hp⟩ := h
    obtain ⟨k,hk,hmax⟩ := S.exists_max_image v ⟨j,hj⟩
    have hkp := hp.trans_le (hmax j hj)
    have term (i : V) (hi : i ∈ S.erase k) : 2*v i^3 ≤ 3*v k*v i^2 := by
      have he := hmax i (mem_erase.mp hi).2
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (v i)),mul_pos hkp (by norm_num : (0:ℝ)<1),
        mul_nonneg hkp.le (sq_nonneg (v i))]
    have hsum := sum_le_sum term
    rw [← mul_sum,← mul_sum] at hsum
    refine ⟨v k,hkp.le,hu _ hk,?_,?_⟩
    · rw [← add_sum_erase S (fun i => v i ^ 3) hk,← add_sum_erase S (fun i => v i ^ 2) hk]
      linarith
    intro he
    rw [← add_sum_erase S (fun i => v i ^ 3) hk,← add_sum_erase S (fun i => v i ^ 2) hk] at he
    have eq : (∑ i ∈ S.erase k, 2*v i^3) = ∑ i ∈ S.erase k, 3*v k*v i^2 := by
      rw [← mul_sum,← mul_sum]
      linarith
    have hs : nz S v ⊆ {k} := by
      intro i hi
      obtain ⟨hi,h0⟩ := mem_filter.mp hi
      apply mem_singleton.mpr
      by_contra hn
      have h1 := (sum_eq_sum_iff_of_le term).mp eq i (mem_erase.mpr ⟨hn,hi⟩)
      linarith [mul_le_mul_of_nonneg_right (hmax i hi) (sq_nonneg (v i)),
        mul_pos hkp (sq_pos_of_ne_zero h0)]
    exact (card_le_card hs).trans (by simp)
  push Not at h
  have hh (i : V) (hi : i ∈ S) : v i^3 ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (h i hi) (sq_nonneg (v i))]
  refine ⟨0,le_rfl,ha,by linarith [sum_nonpos hh],?_⟩
  intro he
  have hnil : nz S v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    have hlt : v i^3 < 0 := by
      linarith [mul_neg_of_neg_of_pos ((h i hi).lt_of_ne hn) (sq_pos_of_ne_zero hn)]
    have hl := sum_lt_sum hh ⟨i,hi,hlt⟩
    rw [sum_const_zero] at hl
    linarith
  simp [hnil]

private lemma no_loss {a b A B S Q : ℝ} (ha : 0 < b) (hab : b ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hle : B ≤ A) (hua : A ≤ a)
    (hc : 2*Q ≤ 3*B*S-B^3)
    (ht : A^3+Q = a^3+b^3) (hs : A^2+S ≤ a^2+b^2) :
    A^2+S = a^2+b^2 ∧ 2*Q = 3*B*S-B^3 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hle)
    (sub_nonneg.mpr (pow_le_pow_left₀ hA hua 2))
  have h2 := mul_nonneg (sq_nonneg (a-A)) (by linarith : 0 ≤ 2*a+A)
  have h3 := mul_nonneg (sq_nonneg (b-B)) (by linarith : 0 ≤ 2*b+B)
  have h4 := mul_nonneg hB (sub_nonneg.mpr hs)
  have hp : 0 < B := by
    by_contra! h
    have he := le_antisymm h hB
    subst B
    linarith only [hc,ht,h1,h2,show 0 < b^3 by positivity]
  refine ⟨le_antisymm hs (le_of_mul_le_mul_left ?_ hp),?_⟩ <;>
    linarith only [hc,ht,h1,h2,h3,h4]

private lemma two_leaders (S : Finset V) (v : V → ℝ) {a b : ℝ}
    (hp : 0 < b) (hab : b ≤ a) (hu : ∀ i ∈ S, v i ≤ a)
    (h3 : ∑ i ∈ S, v i^3 = a^3+b^3) (h2 : ∑ i ∈ S, v i^2 ≤ a^2+b^2) :
    (∑ i ∈ S, v i^2) = a^2+b^2 ∧ (nz S v).card ≤ 2 := by
  have ha := hp.trans_le hab
  have hex : ∃ i ∈ S, 0 < v i := by
    by_contra! h
    have h0 : ∑ i ∈ S, v i^3 ≤ 0 := sum_nonpos fun i hi => by
      linarith [mul_nonpos_of_nonpos_of_nonneg (h i hi) (sq_nonneg (v i))]
    linarith [show 0 < a^3+b^3 by positivity]
  obtain ⟨i,hi,hp'⟩ := hex
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image v ⟨i,hi⟩
  have hj' := hp'.trans_le (hmax i hi)
  obtain ⟨B,hB,hBj,hc,he⟩ := tail_cubes (S.erase j) v hj'.le
    (fun x hx => hmax x (mem_erase.mp hx).2)
  rw [← add_sum_erase S (fun i => v i ^ 3) hj] at h3
  rw [← add_sum_erase S (fun i => v i ^ 2) hj] at h2 ⊢
  obtain ⟨hs,ht⟩ := no_loss hp hab hj'.le hB hBj (hu j hj) hc h3 h2
  exact ⟨hs,(nz_erase S v j).trans (Nat.add_le_add_right (he ht) _)⟩

private lemma two_tail_identity (S : Finset V) (v : V → ℝ) {a b : ℝ}
    (hp : 0 < b) (hab : b ≤ a) (hs : (nz S v).card ≤ 2)
    (h1 : ∑ i ∈ S, v i = a+b) (h3 : ∑ i ∈ S, v i^3 = a^3+b^3) :
    (∑ i ∈ S, v i^2) = a^2+b^2 := by
  let D := nz S v
  have he (k : ℕ) (hk : k ≠ 0) : (∑ i ∈ S, v i^k) = ∑ i ∈ D, v i^k := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have h0 : v i = 0 := by by_contra hn; exact h (mem_filter.mpr ⟨hi,hn⟩)
    rw [h0,zero_pow hk]
  have he' : (∑ i ∈ S, v i) = ∑ i ∈ D, v i := by simpa using he 1 one_ne_zero
  rw [he'] at h1
  rw [he 3 (by decide)] at h3
  rw [he 2 (by decide)]
  have ht : 0 < a+b := by linarith
  have id2 : 2*(∑ i ∈ D, v i^3) + (∑ i ∈ D, v i)^3 =
      3*(∑ i ∈ D, v i)*(∑ i ∈ D, v i^2) := by
    change D.card ≤ 2 at hs
    interval_cases h : D.card
    · rw [card_eq_zero.mp h]; simp
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      rw [hi]; simp; ring
    · obtain ⟨i,j,hn,he⟩ := card_eq_two.mp h
      rw [he]
      simp only [sum_pair hn]
      ring
  rw [h1,h3] at id2
  apply mul_left_cancel₀ ht.ne'
  linarith

private lemma one_leader (S : Finset V) (u : V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hcard : 2 ≤ S.card) (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ a)
    (h1 : ∑ i ∈ S, u i = a) (h3 : ∑ i ∈ S, u i^3 = a^3) :
    (∑ i ∈ S, u i^2) = a^2 ∧ (nz S u).card ≤ 1 ∧ ∃ i ∈ S, u i = 0 := by
  have term (i : V) (hi : i ∈ S) : u i^3 ≤ a^2*u i := by
    obtain ⟨hl,hb⟩ := hu i hi
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hb _) hl
  have he : (∑ i ∈ S, u i^3) = ∑ i ∈ S, a^2*u i := by rw [← mul_sum,h1,h3]; ring
  have hx (i : V) (hi : i ∈ S) (hn : u i ≠ 0) : u i = a := by
    have h := (sum_eq_sum_iff_of_le term).mp he i hi
    rw [pow_succ] at h
    have hs := mul_right_cancel₀ hn h
    nlinarith [(hu i hi).1]
  have hc : (nz S u).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hh := sum_le_sum_of_subset_of_nonneg (f := u)
      (insert_subset hi (singleton_subset_iff.mpr hj)) (fun k hk _ => (hu k hk).1)
    rw [sum_pair hn,h1,hx i hi hi',hx j hj hj'] at hh
    exact hi' ((hx i hi hi').trans (by linarith))
  refine ⟨?_,hc,?_⟩
  · calc
      _ = ∑ i ∈ S, a*u i := by
        apply sum_congr rfl
        intro i hi
        by_cases h : u i = 0
        · simp [h]
        rw [hx i hi h,sq]
      _ = _ := by rw [← mul_sum,h1,sq]
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (by omega : (nz S u).card < S.card)
  exact ⟨i,hi,by by_contra h; exact hn (mem_filter.mpr ⟨hi,h⟩)⟩

private lemma nz_drop (S : Finset V) (v : V → ℝ) {i : V} (hi : i ∈ S) (hv : 0 < v i) :
    (nz S v).card = (nz (S.erase i) v).card+1 := by
  have h : nz (S.erase i) v = (nz S v).erase i := by ext; simp [nz,and_assoc]
  rw [h,card_erase_add_one (show i ∈ nz S v from mem_filter.mpr ⟨hi,hv.ne'⟩)]

variable [Fintype V]

-- Only the first three moments and the Perron bound are needed.
private lemma spectral_moments (n3 : 3 ≤ Fintype.card V)
    (v : V → ℝ) (m : ℝ) (s t : V) (hst : s ≠ t)
    (hh : v t ≤ v s) (h2nd : ∀ i, i ≠ s → v i ≤ v t) (hu : ∀ i, -v i ≤ v s)
    (h1 : ∑ i, v i = 0) (h2 : ∑ i, v i^2 = 2*m) (h3 : ∑ i, v i^3 = 0) :
    v s^2+v t^2 ≤ m ∧ (v s^2+v t^2 = m ↔ (nz univ v).card ≤ 4) := by
  let S := univ.erase s
  let u := fun i => -v i
  have ht : t ∈ S := mem_erase.mpr ⟨hst.symm,mem_univ _⟩
  have hcard : 2 ≤ S.card := by
    unfold S
    rw [card_erase_of_mem (mem_univ s),card_univ]
    omega
  have hsum : (∑ i ∈ S, u i) = v s := by
    rw [← add_sum_erase _ _ (mem_univ s)] at h1
    unfold S u
    rw [sum_neg_distrib]
    linarith
  have hsq : (∑ i ∈ S, u i^2) = 2*m-v s^2 := by
    rw [← add_sum_erase _ _ (mem_univ s)] at h2
    simp only [S,u,neg_sq]
    linarith
  have hcube : (∑ i ∈ S, u i^3) = v s^3 := by
    rw [← add_sum_erase _ _ (mem_univ s)] at h3
    simp only [S,u,show ∀ a : ℝ, (-a)^3 = -(a^3) by intro a; ring,sum_neg_distrib]
    linarith
  have he (D : Finset V) : nz D u = nz D v := by ext; simp [nz,u]
  by_cases hp : 0 < v t
  · let T := S.erase t
    have h1' : (∑ i ∈ T, u i) = v s + v t := by
      rw [← add_sum_erase S _ ht] at hsum
      change -v t + ∑ i ∈ T, u i = v s at hsum
      linarith
    have h2' : (∑ i ∈ T, u i^2) = 2*m-v s^2-v t^2 := by
      rw [← add_sum_erase S _ ht] at hsq
      change (-v t)^2 + ∑ i ∈ T, u i^2 = _ at hsq
      linarith
    have h3' : (∑ i ∈ T, u i^3) = v s^3+v t^3 := by
      rw [← add_sum_erase S _ ht] at hcube
      change (-v t)^3 + ∑ i ∈ T, u i^3 = _ at hcube
      linarith
    have hct : (nz univ v).card = (nz T u).card+2 := by
      rw [he,nz_drop _ _ (mem_univ s) (hp.trans_le hh),nz_drop _ _ ht hp]
    have hmain (hle : m ≤ v s^2+v t^2) :
        v s^2+v t^2 = m ∧ (nz univ v).card ≤ 4 := by
      obtain ⟨heq,hsize⟩ := two_leaders T u hp hh (fun i _ => hu i) h3' (by linarith)
      exact ⟨by linarith,by omega⟩
    refine ⟨le_of_not_gt fun h => h.ne (hmain h.le).1.symm,fun h => (hmain h.ge).2,?_⟩
    intro hc
    have hsmall : (nz T u).card ≤ 2 := by omega
    linarith [two_tail_identity T u hp hh hsmall h1' h3']
  have hn (i : V) (hi : i ∈ S) : 0 ≤ u i ∧ u i ≤ v s :=
    ⟨neg_nonneg.mpr ((h2nd i (mem_erase.mp hi).1).trans (le_of_not_gt hp)),hu i⟩
  obtain ⟨hss,hc,i,hi,hi'⟩ := one_leader S u (by linarith [hu s] : 0 ≤ v s)
    hcard hn hsum hcube
  have ht0 : v t = 0 := by
    change -v i = 0 at hi'
    linarith [h2nd i (mem_erase.mp hi).1]
  rw [he] at hc
  have hr := nz_erase univ v s
  change (nz S v).card ≤ 1 at hc
  unfold S at hc
  have hh' : v s^2+v t^2 = m := by rw [ht0]; linarith
  exact ⟨hh'.le,fun _ => by omega,fun _ => hh'⟩

variable {G : SimpleGraph V}

private lemma first_value {k : ℕ} (f : Fin k → ℝ) (h : 0 < k) :
    (List.ofFn f).headI = f ⟨0,h⟩ := by
  cases k with
  | zero => omega
  | succ k => rw [List.ofFn_succ]; rfl

private noncomputable def row (G : SimpleGraph V) (x : V → ℝ) (i : V) :=
  ∑ j, if G.Adj i j then x j else 0

private noncomputable def energy (G : SimpleGraph V) (x : V → ℝ) := ∑ i, x i * row G x i

private lemma row_eq (G : SimpleGraph V) (x : V → ℝ) :
    (G.adjMatrix ℝ).mulVec x = row G x := by
  ext i
  rw [G.adjMatrix_mulVec_apply,G.neighborFinset_eq_filter,row,sum_filter]

private lemma energy_eq (G : SimpleGraph V) (x : V → ℝ) :
    energy G x = x ⬝ᵥ (G.adjMatrix ℝ).mulVec x := by rw [row_eq]; rfl

private lemma top_psd (G : SimpleGraph V) {L : ℝ} (hL : lam1 G ≤ L) :
    (L • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef := by
  let h := G.isHermitian_adjMatrix (R := ℝ)
  let U := h.eigenvectorUnitary
  have hd (v : V) : h.eigenvalues v ≤ L := by
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    apply le_trans _ hL
    rw [lam1,eigList,first_value _ hn]
    exact h.eigenvalues₀_antitone (show (⟨0,hn⟩ : Fin (Fintype.card V)) ≤ _ from Nat.zero_le _)
  have hb : (Matrix.diagonal (fun v => L - h.eigenvalues v)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hd i))
  have hq := hb.mul_mul_conjTranspose_same (U : Matrix V V ℝ)
  have hdiag : Matrix.diagonal (fun _ : V => L) = L • (1 : Matrix V V ℝ) := by
    ext i j
    simp [Matrix.diagonal_apply,Matrix.one_apply]
  have hspec : (U : Matrix V V ℝ) * Matrix.diagonal h.eigenvalues * star (U : Matrix V V ℝ) =
      G.adjMatrix ℝ := by
    have hh := h.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply,U] using hh.symm
  have heq : Matrix.diagonal (fun v => L-h.eigenvalues v) =
      Matrix.diagonal (fun _ : V => L) - Matrix.diagonal h.eigenvalues :=
    (Matrix.diagonal_sub _ _).symm
  rw [heq,hdiag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,← Matrix.star_eq_conjTranspose,hspec,
    ← Unitary.coe_star,Unitary.coe_mul_star_self] at hq
  exact hq

private lemma rayleigh (G : SimpleGraph V) (x : V → ℝ) :
    energy G x ≤ lam1 G * (x ⬝ᵥ x) ∧
    (lam1 G * (x ⬝ᵥ x) ≤ energy G x → ∀ i, row G x i = lam1 G * x i) := by
  have h := top_psd G le_rfl
  have h1 := h.dotProduct_mulVec_nonneg x
  have h2 := h.dotProduct_mulVec_zero_iff (x := x)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,← energy_eq,sub_nonneg,sub_eq_zero] at h1 h2
  refine ⟨h1,?_⟩
  intro he i
  rw [← row_eq]
  exact (congrFun (h2.mp (le_antisymm he h1)) i).symm

private noncomputable def rootsG (G : SimpleGraph V) := (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues

private lemma trace_power_g (G : SimpleGraph V) (k : ℕ) :
    ((G.adjMatrix ℝ)^k).trace = ∑ i, (rootsG G i)^k := by
  let h := G.isHermitian_adjMatrix (R := ℝ)
  rw [h.spectral_theorem,← map_pow,Matrix.diagonal_pow,Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,
    Matrix.trace_diagonal]
  simp [rootsG]

private lemma degree_trace (G : SimpleGraph V) :
    ((G.adjMatrix ℝ)^2).trace = 2*(edgeCount G:ℝ) := by
  have he (i : V) : ((G.adjMatrix ℝ)^2) i i = G.degree i := by
    rw [sq,Matrix.mul_apply,← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter,← sum_boole]
    apply sum_congr rfl
    intro j _
    rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
    simp only [G.adj_comm j i]
    split <;> simp
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,he]
  unfold edgeCount
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma cubic_trace (hf : G.CliqueFree 3) : ((G.adjMatrix ℝ)^3).trace = 0 := by
  apply sum_eq_zero
  intro i _
  rw [Matrix.diag_apply,pow_succ,Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  by_cases h : G.Adj j i
  · apply mul_eq_zero_of_left
    rw [sq,Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
    by_cases hk : G.Adj i k
    · have hn : ¬G.Adj k j := fun hkj => hf _
        (is3Clique_iff.mpr ⟨i,k,j,hk,h.symm,hkj,rfl⟩)
      simp [hn]
    simp [hk]
  simp [SimpleGraph.adjMatrix_apply,h]

private lemma perron_le (G : SimpleGraph V) (i : V) : -rootsG G i ≤ lam1 G := by
  let h := G.isHermitian_adjMatrix (R := ℝ)
  let w : V → ℝ := (h.eigenvectorBasis i).ofLp
  have he : energy G w = rootsG G i * (w ⬝ᵥ w) := by
    rw [energy_eq,show (G.adjMatrix ℝ).mulVec w = rootsG G i • w from h.mulVec_eigenvectorBasis i,
      dotProduct_smul,smul_eq_mul]
  have h0 : ∃ j, w j ≠ 0 := by
    by_contra! hall
    apply h.eigenvectorBasis.orthonormal.ne_zero i
    ext x
    exact hall x
  obtain ⟨j,hj⟩ := h0
  have hnorm : 0 < w ⬝ᵥ w := sum_pos' (fun k _ => mul_self_nonneg _)
    ⟨j,mem_univ _,mul_self_pos.mpr hj⟩
  let x := fun v => |w v|
  have hn : x ⬝ᵥ x = w ⬝ᵥ w :=
    sum_congr rfl fun v _ => by simp [x,← sq]
  have hh : -energy G w ≤ energy G x := by
    unfold energy
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro v _
    unfold row
    rw [mul_sum,mul_sum,← sum_neg_distrib]
    apply sum_le_sum
    intro y _
    split
    · simpa [x,abs_mul] using neg_le_abs (w v*w y)
    simp
  have ht := hh.trans (rayleigh G x).1
  rw [he,hn,← neg_mul] at ht
  exact le_of_mul_le_mul_right ht hnorm

private lemma rank_criterion (hf : G.CliqueFree 3) (h3 : 3 ≤ Fintype.card V) :
    lam1 G ^ 2 + lam2 G ^ 2 ≤ (edgeCount G:ℝ) ∧
    (lam1 G ^ 2 + lam2 G ^ 2 = (edgeCount G:ℝ) ↔ (G.adjMatrix ℝ).rank ≤ 4) := by
  let i : Fin (Fintype.card V) := ⟨0,by omega⟩
  let j : Fin (Fintype.card V) := ⟨1,by omega⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hr (x : V) : rootsG G x = eigVal G (e.symm x) := rfl
  have hfirst : rootsG G (e i) = lam1 G := by
    rw [hr,e.symm_apply_apply,lam1,eigList,first_value _ (by omega)]
  have hsecond : rootsG G (e j) = lam2 G := by
    rw [hr,e.symm_apply_apply,lam2,eigList,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dite_eq_left (by omega)]
    rfl
  have hmon : Antitone (eigVal G) := (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀_antitone
  have h2nd (x : V) (hx : x ≠ e i) : rootsG G x ≤ rootsG G (e j) := by
    rw [hr,hr,e.symm_apply_apply]
    apply hmon
    have hn : e.symm x ≠ i := fun h => hx (e.symm_apply_eq.mp h)
    change 1 ≤ (e.symm x).val
    exact Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
  have hh : ∑ x, rootsG G x = 0 := by
    have h := trace_power_g G 1
    simpa [Matrix.trace,SimpleGraph.adjMatrix_apply] using h.symm
  have hrank : (G.adjMatrix ℝ).rank = (nz univ (rootsG G)).card := by
    rw [(G.isHermitian_adjMatrix (R := ℝ)).rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    rfl
  rw [← hfirst,← hsecond,hrank]
  have hij : e i ≠ e j := e.injective.ne fun h => by
    have : (0:ℕ) = 1 := congrArg Fin.val h
    omega
  apply spectral_moments h3 (rootsG G) (edgeCount G) (e i) (e j) hij
    (by rw [hr,hr,e.symm_apply_apply,e.symm_apply_apply]; exact hmon (by change 0 ≤ 1; decide)) h2nd
    (fun x => (perron_le G x).trans hfirst.ge) hh
  · exact (trace_power_g G 2).symm.trans (degree_trace G)
  exact (trace_power_g G 3).symm.trans (cubic_trace hf)

private def anchor (G : SimpleGraph V) (c : Fin 4 → V) (b : Bool) : Prop :=
  G.Adj (c 0) (c 1) ∧ G.Adj (c 2) (c 3) ∧ (G.Adj (c 1) (c 2) ↔ b = true) ∧
  ¬G.Adj (c 0) (c 2) ∧ ¬G.Adj (c 0) (c 3) ∧ ¬G.Adj (c 1) (c 3)

private abbrev Bits := Fin 4 → Bool

private def digit (b : Bool) : ℤ := if b then 1 else 0

private noncomputable def signature (G : SimpleGraph V) (c : Fin 4 → V) (x : V) : Bits :=
  fun i => decide (G.Adj x (c i))

private def pairing (b : Bool) (x y : Bits) : ℤ :=
  digit (x 0)*digit (y 1)+digit (x 1)*digit (y 0)+
  digit (x 2)*digit (y 3)+digit (x 3)*digit (y 2)-
  digit b*(digit (x 0)*digit (y 3)+digit (x 3)*digit (y 0))

-- The four central rows and columns form an invertible minor, either
-- an induced path of length three or a pair of independent edges.
private noncomputable def bordered (b d : ℝ) (x y : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![d, x 0, x 1, x 2, x 3;
     y 0, 0, 1, 0, 0;
     y 1, 1, 0, b, 0;
     y 2, 0, b, 0, 1;
     y 3, 0, 0, 1, 0]

private lemma bordered_det (b d : ℝ) (x y : Fin 4 → ℝ) :
    (bordered b d x y).det =
      d - (x 0*y 1+x 1*y 0+x 2*y 3+x 3*y 2-b*(x 0*y 3+x 3*y 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_succ_row_zero (n := 3),Matrix.det_fin_three,
    Matrix.submatrix_apply,Fin.sum_univ_zero]
  norm_num [bordered,Fin.succAbove]
  ring

private lemma rank_four_rule (h : (G.adjMatrix ℝ).rank ≤ 4) {c : Fin 4 → V} {b : Bool}
    (hc : anchor G c b) (u v : V) :
    (if G.Adj u v then (1:ℤ) else 0) = pairing b (signature G c u) (signature G c v) := by
  let p : Fin 5 → V := ![u,c 0,c 1,c 2,c 3]
  let q : Fin 5 → V := ![v,c 0,c 1,c 2,c 3]
  let B := (G.adjMatrix ℝ).submatrix p q
  have hz : B.det = 0 := by
    by_contra hn
    have hr := B.rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
    have hl : B.rank ≤ 4 := (Matrix.rank_submatrix_le _ p q).trans h
    rw [hr,Fintype.card_fin] at hl
    omega
  let x := fun i => (digit (signature G c u i):ℝ)
  let y := fun i => (digit (signature G c v i):ℝ)
  let d : ℝ := if G.Adj u v then 1 else 0
  have hb : B = bordered (digit b) d x y := by
    obtain ⟨h01,h23,h12,h02,h03,h13⟩ := hc
    have h21 : G.Adj (c 2) (c 1) ↔ b = true := (G.adj_comm _ _).trans h12
    have hleft (i) : G.Adj (c i) v ↔ G.Adj v (c i) := G.adj_comm _ _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,p,q,bordered,SimpleGraph.adjMatrix_apply,d,x,y,digit,signature,h01,h01.symm,
        h23,h23.symm,h12,h21,h02,h03,h13,mt Adj.symm h02,mt Adj.symm h03,mt Adj.symm h13,hleft] <;> split_ifs with ht <;> simp [ht]
  rw [hb,bordered_det,sub_eq_zero] at hz
  unfold pairing
  apply Int.cast_injective (α := ℝ)
  push_cast
  simpa only [x,y,d,Int.cast_ite,Int.cast_one,Int.cast_zero] using hz

private def pathCode (s : Bool) (x : Bits) : Fin 6 :=
  if x 1 then if x 3 then (if s then 3 else 2) else (if s then 1 else 0)
  else if x 2 then if x 0 then (if s then 2 else 1) else (if s then 4 else 3)
  else if x 0 then 0 else if x 3 then 4 else 5

private def doubleCode (x : Bits) : Fin 5 :=
  if x 0 then 1 else if x 1 then 0 else if x 2 then 3 else if x 3 then 2 else 4

private def pathBits (s : Bool) (x : Bits) :=
  ¬(x 0 ∧ x 1) ∧ ¬(x 1 ∧ x 2) ∧ ¬(x 2 ∧ x 3) ∧ pairing true x x = 0 ∧
    (x 0 → ¬x 2 → s = true) ∧ (x 3 → ¬x 1 → s = false)

private def doubleBits (x : Bits) :=
  ¬(x 0 ∧ x 1) ∧ ¬(x 2 ∧ x 3) ∧ ¬(x 0 ∧ x 2) ∧ ¬(x 0 ∧ x 3) ∧
    ¬(x 1 ∧ x 2) ∧ ¬(x 1 ∧ x 3)

-- Each four-bit signature records adjacency to the chosen anchor.
-- The small truth tables concern only these signatures, never the graph order.
set_option synthInstance.maxSize 4096 in
private lemma path_table : ∀ (s : Bool) (x y : Bits), pathBits s x → pathBits s y →
    (pairing true x y = 1 ↔ baseP5K1.Adj (pathCode s x) (pathCode s y)) := by
  unfold pathBits baseP5K1
  simp only [SimpleGraph.fromRel_adj]
  intro s
  cases s <;> decide +kernel

private lemma double_table : ∀ x y : Bits, doubleBits x → doubleBits y →
    (pairing false x y = 1 ↔ base2P2K1.Adj (doubleCode x) (doubleCode y)) := by
  unfold doubleBits base2P2K1
  simp only [SimpleGraph.fromRel_adj]
  decide +kernel

private lemma no_both : ∀ x y : Bits, ¬(x 0 ∧ x 1) → ¬(y 2 ∧ y 3) →
    x 0 → ¬ x 2 → y 3 → ¬ y 1 → pairing true x y < 0 := by decide +kernel

omit [Fintype V] in
private lemma marked {c : Fin 4 → V} {u : V} {i} :
    signature G c u i = true ↔ G.Adj u (c i) := by simp [signature]

omit [Fintype V] in
private lemma compatible_bits (hf : G.CliqueFree 3) {c : Fin 4 → V}
    (u : V) {i j} (hij : G.Adj (c i) (c j)) :
    ¬ (signature G c u i ∧ signature G c u j) :=
  fun h => hf _ (is3Clique_iff.mpr ⟨u,c i,c j,marked.mp h.1,marked.mp h.2,hij,rfl⟩)

private lemma bit_edge (h : (G.adjMatrix ℝ).rank ≤ 4) {c : Fin 4 → V} {b : Bool}
    (hc : anchor G c b) (u v : V) :
    G.Adj u v ↔ pairing b (signature G c u) (signature G c v) = 1 := by
  rw [← rank_four_rule h hc u v]
  by_cases hu : G.Adj u v <;> simp [hu]

private lemma path_blowup (hf : G.CliqueFree 3) (h : (G.adjMatrix ℝ).rank ≤ 4)
    {c : Fin 4 → V} (hc : anchor G c true) : IsBlowup G baseP5K1 := by
  let X := signature G c
  let s := decide (∃ u, X u 0 ∧ ¬ X u 2)
  have hbits (u : V) : pathBits s (X u) := by
    have h1 : ¬(X u 0 ∧ X u 1) := compatible_bits hf u hc.1
    have h2 : ¬(X u 1 ∧ X u 2) := compatible_bits hf u (hc.2.2.1.mpr rfl)
    have h3 : ¬(X u 2 ∧ X u 3) := compatible_bits hf u hc.2.1
    refine ⟨h1,h2,h3,?_,?_,?_⟩
    · have hh := rank_four_rule h hc u u
      simpa [X] using hh.symm
    · exact fun ha hb => decide_eq_true ⟨u,ha,hb⟩
    intro h3' h1'
    apply decide_eq_false
    rintro ⟨v,hv,hv'⟩
    have h0 := no_both (X v) (X u) (compatible_bits hf v hc.1) h3 hv hv' h3' h1'
    have hh := rank_four_rule h hc v u
    change _ = pairing true (X v) (X u) at hh
    split at hh <;> linarith
  exact ⟨fun u => pathCode s (X u),fun u v =>
    (bit_edge h hc u v).trans (path_table s _ _ (hbits u) (hbits v))⟩

private def rectangular (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj a d

omit [Fintype V] in
private lemma rectangle_of_no_path (hf : G.CliqueFree 3)
    (hn : ¬∃ c, anchor G c true) : rectangular G := by
  intro a b c d hab hbc hcd
  by_contra h
  have hac : ¬G.Adj a c := fun h => hf _ (is3Clique_iff.mpr ⟨a,b,c,hab,h,hbc,rfl⟩)
  have hbd : ¬G.Adj b d := fun h => hf _ (is3Clique_iff.mpr ⟨b,c,d,hbc,h,hcd,rfl⟩)
  exact hn ⟨![a,b,c,d],hab,hcd,iff_of_true hbc rfl,hac,h,hbd⟩

private lemma two_edge_blowup (hf : G.CliqueFree 3) (hr : rectangular G)
    (h : (G.adjMatrix ℝ).rank ≤ 4) {c : Fin 4 → V} (hc : anchor G c false) :
    IsBlowup G base2P2K1 := by
  let X := signature G c
  have hb (u : V) : doubleBits (X u) := by
    obtain ⟨h01,h23,h12,h02,h03,h13⟩ := hc
    refine ⟨compatible_bits hf u h01,compatible_bits hf u h23,?_,?_,?_,?_⟩
    · rintro ⟨hu,hv⟩
      exact Bool.false_ne_true (h12.mp (hr _ _ _ _ h01.symm (marked.mp hu).symm (marked.mp hv)))
    · rintro ⟨hu,hv⟩
      exact h13 (hr _ _ _ _ h01.symm (marked.mp hu).symm (marked.mp hv))
    · rintro ⟨hu,hv⟩
      exact h02 (hr _ _ _ _ h01 (marked.mp hu).symm (marked.mp hv))
    · rintro ⟨hu,hv⟩
      exact h03 (hr _ _ _ _ h01 (marked.mp hu).symm (marked.mp hv))
  exact ⟨fun u => doubleCode (X u),fun u v =>
    (bit_edge h hc u v).trans (double_table _ _ (hb u) (hb v))⟩

omit [Fintype V] in
private lemma single_blowup (hf : G.CliqueFree 3) (hr : rectangular G)
    {x y : V} (he : G.Adj x y) (hall : ∀ u v, G.Adj u v → G.Adj x u ∨ G.Adj y u) :
    IsBlowup G baseP2K1 := by
  let f := fun u => if G.Adj x u then (1:Fin 3) else if G.Adj y u then 0 else 2
  have h0 (u : V) : (f u).val = 0 ↔ G.Adj y u := by
    by_cases hx : G.Adj x u
    · have hy : ¬G.Adj y u := fun h => hf _ (is3Clique_iff.mpr ⟨x,y,u,he,hx,h,rfl⟩)
      simp [f,hx,hy]
    by_cases hy : G.Adj y u <;> simp [f,hx,hy]
  have h1 (u : V) : (f u).val = 1 ↔ G.Adj x u := by
    by_cases hx : G.Adj x u <;> by_cases hy : G.Adj y u <;> simp [f,hx,hy]
  have hbase (a b : Fin 3) : baseP2K1.Adj a b ↔
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by
    unfold baseP2K1
    rw [SimpleGraph.fromRel_adj]
    constructor
    · intro h
      exact h.2.imp_right And.symm
    intro h
    exact ⟨fun he => by subst b; omega,h.imp_right And.symm⟩
  refine ⟨f,?_⟩
  intro u v
  rw [hbase,h0,h1,h1,h0]
  constructor
  · intro h
    rcases hall u v h with hxu|hyu
    · exact .inr ⟨hxu,hr y x u v he.symm hxu h⟩
    exact .inl ⟨hyu,hr x y u v he hyu h⟩
  rintro (⟨hu,hv⟩|⟨hu,hv⟩)
  · exact hr u y x v hu.symm he.symm hv
  exact hr u x y v hu.symm he hv

private lemma rank_to_shape (hf : G.CliqueFree 3) (h : (G.adjMatrix ℝ).rank ≤ 4) :
    IsBNExtremal G := by
  by_cases hpath : ∃ c, anchor G c true
  · obtain ⟨c,hc⟩ := hpath
    exact .inr (.inr (.inr (path_blowup hf h hc)))
  have hr := rectangle_of_no_path hf hpath
  by_cases hE : ∃ x y, G.Adj x y
  · obtain ⟨x,y,hxy⟩ := hE
    by_cases hall : ∀ u v, G.Adj u v → G.Adj x u ∨ G.Adj y u
    · exact .inl (single_blowup hf hr hxy hall)
    push Not at hall
    obtain ⟨u,v,huv,hxu,hyu⟩ := hall
    have hxv : ¬ G.Adj x v := fun h => hyu (hr y x v u hxy.symm h huv.symm)
    have hyv : ¬ G.Adj y v := fun h => hxu (hr x y v u hxy h huv.symm)
    have hc : anchor G ![x,y,u,v] false :=
      ⟨hxy,huv,iff_of_false hyu Bool.false_ne_true,hxu,hxv,hyv⟩
    exact .inr (.inl (two_edge_blowup hf hr h hc))
  left
  exact ⟨fun _ => 2,fun u v => iff_of_false (fun h => hE ⟨u,v,h⟩) (baseP2K1.loopless.irrefl _)⟩

private lemma model_rank {W : Type} [Fintype W] {H : SimpleGraph W} (h : IsBlowup G H) :
    (G.adjMatrix ℝ).rank ≤ (H.adjMatrix ℝ).rank := by
  obtain ⟨f,hf⟩ := h
  have he : G.adjMatrix ℝ = (H.adjMatrix ℝ).submatrix f f := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply,Matrix.submatrix_apply,hf i j]
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

private lemma rank_five : (baseP5K1.adjMatrix ℝ).rank ≤ 4 := by
  let L : Matrix (Fin 6) (Fin 4) ℝ :=
    !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1;-1,0,1,0;0,0,0,0]
  let R : Matrix (Fin 4) (Fin 6) ℝ :=
    !![0,1,0,0,0,0;1,0,1,0,0,0;0,1,0,1,0,0;0,0,1,0,1,0]
  have h : baseP5K1.adjMatrix ℝ = L*R := by
    ext i j
    rw [SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [baseP5K1,SimpleGraph.fromRel_adj,Matrix.mul_apply,
        L,R,Fin.sum_univ_succ]
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans (Fintype.card_fin _).le)

private lemma shape_to_rank (h : IsBNExtremal G) : (G.adjMatrix ℝ).rank ≤ 4 := by
  rcases h with h|h|h|h
  · have h0 : IsBlowup baseP2K1 baseP5K1 := by
      refine ⟨![0,1,5],?_⟩
      unfold baseP2K1 baseP5K1
      simp only [SimpleGraph.fromRel_adj]
      decide
    exact (model_rank h).trans ((model_rank h0).trans rank_five)
  · have h0 : IsBlowup base2P2K1 baseP5K1 := by
      refine ⟨![0,1,3,4,5],?_⟩
      unfold base2P2K1 baseP5K1
      simp only [SimpleGraph.fromRel_adj]
      decide
    exact (model_rank h).trans ((model_rank h0).trans rank_five)
  · have h0 : IsBlowup baseP4K1 baseP5K1 := by
      refine ⟨![0,1,2,3,5],?_⟩
      unfold baseP4K1 baseP5K1
      simp only [SimpleGraph.fromRel_adj]
      decide
    exact (model_rank h).trans ((model_rank h0).trans rank_five)
  exact (model_rank h).trans rank_five

theorem prove_claim_1 : Audit.A7118.claim_1 := by
  intro V _ G hf hn
  obtain ⟨bound,criterion⟩ := rank_criterion hf hn
  exact ⟨bound,criterion.trans ⟨rank_to_shape hf,shape_to_rank⟩⟩

end Sub.S8425
