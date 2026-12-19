import Mathlib
import Audit.A3515

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8460

open Audit.A3515

open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ}

private lemma ranges (hA : A.IsHermitian) {b : ι → ℝ}
    (hb : ∀ x, A *ᵥ x = 0 → x ⬝ᵥ b = 0) : ∃ z, A *ᵥ z = b := by
  have h : WithLp.toLp 2 b ∈ LinearMap.range A.toEuclideanLin := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range A.toEuclideanLin),LinearMap.orthogonal_range,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hA.eq,Submodule.mem_orthogonal']
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa using hb x.ofLp (congrArg WithLp.ofLp hx)
  obtain ⟨z,hz⟩ := h
  exact ⟨z.ofLp,congrArg WithLp.ofLp hz⟩

private lemma pair_symm (hA : A.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [quad_eq hA,quad_eq hA y]
  exact sum_congr rfl fun i _ => by ring

private lemma dirichlet (hA : A.IsHermitian) (x : ι → ℝ) :
    (∑ i, ∑ j, A i j * (x i - x j)^2) =
      2 * (x ⬝ᵥ (diagonal (A *ᵥ 1)) *ᵥ x - x ⬝ᵥ A *ᵥ x) := by
  have hd : x ⬝ᵥ (diagonal (A *ᵥ 1)) *ᵥ x = ∑ i, ∑ j, A i j * x i ^ 2 := by
    simp only [dotProduct,mulVec_diagonal]
    simp only [dotProduct,mulVec,Pi.one_apply,mul_one]
    apply sum_congr rfl
    intro i _
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have he : (∑ i, ∑ j, A i j * x j ^ 2) = ∑ i, ∑ j, A i j * x i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show A j i = A i j by simpa using hA.apply i j]
  have hf : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * x i * x j := by
    simp only [dotProduct,mulVec,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hd,hf]
  simp_rw [show ∀ i j, A i j * (x i - x j)^2 =
    A i j * x i^2 + A i j * x j^2 - 2*(A i j * x i * x j) from
      fun i j => by ring]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,he]
  ring

private lemma lap_positive (hA : A.IsHermitian) (h0 : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ (diagonal (A *ᵥ 1)) *ᵥ x := by
  have h : 0 ≤ ∑ i, ∑ j, A i j * (x i - x j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)
  rw [dirichlet hA] at h
  linarith

private lemma active_kernel (hA : A.IsHermitian) (h0 : ∀ i j, 0 ≤ A i j)
    (he : ∃ i j, 0 < A i j)
    (hc : ∀ i j k, 0 < A i j → (A *ᵥ 1) k ≠ 0 → 0 < A i k ∨ 0 < A k j)
    {x : ι → ℝ} (hx : x ⬝ᵥ A *ᵥ 1 = 0) :
    ∃ z, A *ᵥ z = (diagonal (A *ᵥ 1)) *ᵥ (z-x) := by
  let D := diagonal (A *ᵥ 1)
  have hd : D.IsHermitian := by simp [D,IsHermitian]
  suffices ∃ z, (D-A) *ᵥ z = D *ᵥ x by
    obtain ⟨z,hz⟩ := this
    rw [sub_mulVec] at hz
    exact ⟨z,by rw [mulVec_sub,← hz,sub_sub_cancel]⟩
  apply ranges (hd.sub hA)
  intro v hv
  rw [sub_mulVec,sub_eq_zero] at hv
  have hu : ∑ i, ∑ j, A i j * (v i - v j)^2 = 0 := by
    rw [dirichlet hA,← hv,sub_self,mul_zero]
  have hs (i j : ι) (h : 0 < A i j) : v i = v j := by
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun a _ => sum_nonneg fun b _ => mul_nonneg (h0 a b) (sq_nonneg (v a-v b)))).mp hu i
      (mem_univ _)
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (h0 i b) (sq_nonneg (v i-v b)))).mp hh j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left h.ne'))
  obtain ⟨i,j,hij⟩ := he
  have hf : v ⬝ᵥ D *ᵥ x = v i * (x ⬝ᵥ A *ᵥ 1) := by
    simp only [D,dotProduct,mulVec_diagonal]
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : (A *ᵥ 1) k = 0
    · simp [hk]
    have heq : v i = v k := by
      rcases hc i j k hij hk with h|h
      · exact hs _ _ h
      · exact (hs i j hij).trans (hs _ _ h).symm
    rw [heq]
    ring
  exact hf.trans (by rw [hx,mul_zero])

private lemma local_to_global (hA : A.IsHermitian) (h0 : ∀ i j, 0 ≤ A i j)
    (he : ∃ i j, 0 < A i j)
    (hc : ∀ i j k, 0 < A i j → (A *ᵥ 1) k ≠ 0 → 0 < A i k ∨ 0 < A k j)
    (hp : ∀ z : ι → ℝ, z ⬝ᵥ A *ᵥ z ≤ ∑ i, ((A *ᵥ z) i)^2 / (A *ᵥ 1) i)
    (x : ι → ℝ) (hx : x ⬝ᵥ A *ᵥ 1 = 0) : x ⬝ᵥ A *ᵥ x ≤ 0 := by
  obtain ⟨z,hz⟩ := active_kernel hA h0 he hc hx
  have h1 : z ⬝ᵥ A *ᵥ z ≤ (z-x) ⬝ᵥ A *ᵥ z := by
    apply (hp z).trans
    simp only [hz,dotProduct,mulVec_diagonal]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : (A *ᵥ 1) i = 0
    · simp [hi]
    exact le_of_eq (by field_simp)
  have h2 := lap_positive hA h0 (z-x)
  rw [← hz] at h2
  rw [mulVec_sub,dotProduct_sub,sub_dotProduct,sub_dotProduct,pair_symm hA z x] at h2
  rw [sub_dotProduct] at h1
  linarith

private lemma one_eigen (hA : A.IsHermitian) (hpos : 0 < (1:ι → ℝ) ⬝ᵥ A *ᵥ 1)
    (b : ι → ℝ) (hn : ∀ x : ι → ℝ, x ⬝ᵥ b = 0 → x ⬝ᵥ A *ᵥ x ≤ 0) :
    ExactlyOnePosEig A := by
  let U := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hu : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  let c := b ᵥ* U
  have hn' (u : ι → ℝ) (hz : c ⬝ᵥ u = 0) (hs : ∀ i, u i ≠ 0 → 0 < hA.eigenvalues i) :
      u = 0 := by
    have h := hn (U *ᵥ u) (by rw [dotProduct_comm,Matrix.dotProduct_mulVec]; exact hz)
    rw [quad_eq hA] at h
    change (∑ i, hA.eigenvalues i * (Uᵀ *ᵥ U *ᵥ u) i * (Uᵀ *ᵥ U *ᵥ u) i) ≤ 0 at h
    rw [mulVec_mulVec,hu,one_mulVec] at h
    have hf (i : ι) : 0 ≤ hA.eigenvalues i*u i*u i := by
      by_cases hi : u i = 0
      · simp [hi]
      rw [mul_assoc]
      exact mul_nonneg (hs i hi).le (mul_self_nonneg _)
    funext i
    by_contra hne
    exact (not_lt_of_ge h) (sum_pos' (fun i _ => hf i)
      ⟨i,mem_univ _,by rw [mul_assoc]; exact mul_pos (hs i hne) (mul_self_pos.mpr hne)⟩)
  have hne (i : ι) (hi : 0 < hA.eigenvalues i) : c i ≠ 0 := by
    intro hz
    have h := hn' (Pi.single i 1) (by simp [hz]) (by
      intro j hj
      by_cases hj' : j = i
      · exact hj' ▸ hi
      · simp [hj'] at hj)
    simpa using congrFun h i
  obtain ⟨i,hi⟩ : ∃ i, 0 < hA.eigenvalues i := by
    by_contra! hh
    rw [quad_eq hA] at hpos
    apply hpos.not_ge
    exact sum_nonpos fun i _ => by
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (hh i) (mul_self_nonneg _)
  refine ⟨hA,card_eq_one.mpr ⟨i,?_⟩⟩
  ext j
  rw [mem_filter,mem_singleton,and_iff_right (mem_univ _)]
  refine ⟨?_,fun h => h ▸ hi⟩
  intro hj
  by_contra hji
  have h := hn' (Pi.single i (c j) - Pi.single j (c i))
    (by rw [dotProduct_sub]; simp [mul_comm]) (by
      intro k hk
      by_cases hki : k = i
      · exact hki ▸ hi
      by_cases hkj : k = j
      · exact hkj ▸ hj
      simp [hki,hkj] at hk)
  apply hne i hi
  simpa [hji] using congrFun h j

private def family (F : Finset (Finset ι)) (d : ℕ) : Prop :=
  (∀ B ∈ F, B.card = d) ∧
  ∀ B ∈ F, ∀ C ∈ F, ∀ S ⊆ C, ∃ D ∈ F, S ⊆ D ∧ D ⊆ B ∪ S

private def link (F : Finset (Finset ι)) (i : ι) : Finset (Finset ι) :=
  (F.filter fun B => i ∈ B).image fun B => B.erase i

omit [Fintype ι] in
private lemma mem_link {F : Finset (Finset ι)} {i : ι} {D : Finset ι} :
    D ∈ link F i ↔ i ∉ D ∧ insert i D ∈ F := by
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hi⟩ := mem_filter.mp hB
    exact ⟨notMem_erase _ _,by rwa [insert_erase hi]⟩
  · rintro ⟨hi,hD⟩
    exact mem_image.mpr ⟨insert i D,mem_filter.mpr ⟨hD,mem_insert_self _ _⟩,erase_insert hi⟩

variable {F : Finset (Finset ι)} {d : ℕ}

omit [Fintype ι] in
private lemma family_link (hF : family F (d+1)) (i : ι) : family (link F i) d := by
  constructor
  · intro D hD
    obtain ⟨hi,hB⟩ := mem_link.mp hD
    have h := hF.1 _ hB
    rw [card_insert_of_notMem hi] at h
    exact Nat.succ.inj h
  intro B hB C hC S hS
  obtain ⟨hi,hB'⟩ := mem_link.mp hB
  obtain ⟨hj,hC'⟩ := mem_link.mp hC
  obtain ⟨D,hD,hSD,hDB⟩ := hF.2 _ hB' _ hC' _ (insert_subset_insert i hS)
  have hDi : i ∈ D := hSD (mem_insert_self _ _)
  refine ⟨D.erase i,mem_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase hDi]⟩,?_,?_⟩
  · intro x hx
    exact mem_erase.mpr ⟨fun he => hj (he ▸ hS hx),hSD (mem_insert_of_mem hx)⟩
  intro x hx
  obtain ⟨hne,hx'⟩ := mem_erase.mp hx
  rcases mem_union.mp (hDB hx') with h|h
  · exact mem_union_left _ ((mem_insert.mp h).resolve_left hne)
  · exact mem_union_right _ ((mem_insert.mp h).resolve_left hne)

omit [Fintype ι] in
private lemma link_sum (F : Finset (Finset ι)) (i : ι) (g : Finset ι → ℝ) :
    ∑ B ∈ link F i, g B = ∑ B ∈ F, if i ∈ B then g (B.erase i) else 0 := by
  rw [← sum_filter]
  unfold link
  refine sum_image ?_
  intro B hB C hC h
  have h' := congrArg (insert i) h
  rwa [insert_erase (mem_filter.mp hB).2,insert_erase (mem_filter.mp hC).2] at h'

private noncomputable def supportMass (F : Finset (Finset ι)) (i : ι) : ℝ :=
  ∑ B ∈ F, if i ∈ B then 1 else 0

private noncomputable def pairMatrix (F : Finset (Finset ι)) : Matrix ι ι ℝ :=
  fun i j => ∑ B ∈ F, if i ≠ j ∧ i ∈ B ∧ j ∈ B then 1 else 0

omit [Fintype ι] in
private lemma pair_herm (F : Finset (Finset ι)) : (pairMatrix F).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  refine sum_congr rfl fun B _ => ?_
  simp only [ne_comm (a := j) (b := i),and_comm (a := j ∈ B) (b := i ∈ B)]

omit [Fintype ι] in
private lemma pair_nonneg (F : Finset (Finset ι)) (i j : ι) : 0 ≤ pairMatrix F i j :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype ι] in
private lemma pair_pos (F : Finset (Finset ι)) (i j : ι) :
    0 < pairMatrix F i j ↔ i ≠ j ∧ ∃ B ∈ F, i ∈ B ∧ j ∈ B := by
  unfold pairMatrix
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_pos,card_pos]
  simp [Finset.Nonempty,and_assoc,and_comm]

omit [Fintype ι] in
private lemma triple (F : Finset (Finset ι)) (i j k : ι) :
    pairMatrix (link F i) j k = pairMatrix (link F j) k i := by
  unfold pairMatrix
  rw [link_sum,link_sum]
  refine sum_congr rfl fun B _ => ?_
  simp only [mem_erase]
  split_ifs <;> first | rfl | exfalso; grind

omit [Fintype ι] in
private lemma link_mass (F : Finset (Finset ι)) (i j : ι) :
    supportMass (link F i) j = pairMatrix F i j := by
  unfold supportMass pairMatrix
  rw [link_sum]
  refine sum_congr rfl fun B _ => ?_
  simp only [mem_erase]
  split_ifs <;> first | rfl | exfalso; grind

private lemma row_mass (hF : family F (d+1)) (i : ι) :
    (pairMatrix F *ᵥ 1) i = (d:ℝ) * supportMass F i := by
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one,pairMatrix,supportMass]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  by_cases hi : i ∈ B
  · have he : (univ.filter fun j => i ≠ j ∧ i ∈ B ∧ j ∈ B) = B.erase i := by
      ext j
      simp [hi,ne_comm (a := i) (b := j)]
    rw [sum_boole,he,card_erase_of_mem hi,hF.1 B hB,ite_eq_left hi]
    simp
  simp [hi]

private lemma sum_links (hF : family F (d+2)) (j k : ι) :
    ∑ i, pairMatrix (link F i) j k = (d:ℝ) * pairMatrix F j k := by
  simp_rw [fun i => triple F i j k]
  rw [← link_mass,← row_mass (family_link hF j)]
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one]

private lemma sum_quadratic (hF : family F (d+2)) (x : ι → ℝ) :
    ∑ i, x ⬝ᵥ pairMatrix (link F i) *ᵥ x =
      (d:ℝ) * (x ⬝ᵥ pairMatrix F *ᵥ x) := by
  simp only [dotProduct,mulVec,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,← sum_mul,sum_links hF]
  ring

private lemma link_vec (hF : family F (d+2)) (x : ι → ℝ) (i : ι) :
    x ⬝ᵥ pairMatrix (link F i) *ᵥ 1 = (d:ℝ) * (pairMatrix F *ᵥ x) i := by
  rw [dotProduct,mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [row_mass (family_link hF i),link_mass]
  ring

private lemma total_pos (hF : family F (d+2)) (hne : F.Nonempty) :
    0 < (1:ι → ℝ) ⬝ᵥ pairMatrix F *ᵥ 1 := by
  obtain ⟨B,hB⟩ := hne
  obtain ⟨i,hi⟩ := (card_pos.mp (show 0 < B.card by rw [hF.1 _ hB]; omega))
  have hm (j : ι) : 0 ≤ supportMass F j := sum_nonneg fun _ _ => by split <;> norm_num
  have hp : 0 < supportMass F i :=
    sum_pos' (fun C _ => by split <;> norm_num)
      ⟨B,hB,by rw [ite_eq_left hi]; norm_num⟩
  unfold dotProduct
  simp only [Pi.one_apply,one_mul,row_mass hF]
  exact sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hm j))
    ⟨i,mem_univ _,by positivity⟩

private noncomputable def active (F : Finset (Finset ι)) : Finset ι :=
  univ.filter (fun i => ∃ B ∈ F, i ∈ B)

private lemma active_iff (F : Finset (Finset ι)) (i : ι) :
    i ∈ active F ↔ ∃ B ∈ F, i ∈ B := by simp [active]

private lemma active_link (F : Finset (Finset ι)) (i : ι) :
    i ∈ active F ↔ (link F i).Nonempty := by
  rw [active_iff]
  constructor
  · rintro ⟨B,hB,hi⟩
    exact ⟨B.erase i,mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,hi⟩,rfl⟩⟩
  rintro ⟨D,hD⟩
  exact ⟨insert i D,(mem_link.mp hD).2,mem_insert_self _ _⟩

private lemma active_row (hF : family F (d+2)) (i : ι) :
    (pairMatrix F *ᵥ 1) i ≠ 0 → i ∈ active F := by
  rw [row_mass hF,active_iff]
  intro h
  by_contra! hn
  apply h
  rw [supportMass,sum_eq_zero (fun B hB => ite_eq_right (hn B hB)),mul_zero]

omit [Fintype ι] in
private lemma pair_exists (hF : family F (d+2)) (hne : F.Nonempty) :
    ∃ i j, 0 < pairMatrix F i j := by
  obtain ⟨B,hB⟩ := hne
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < B.card by rw [hF.1 _ hB]; omega)
  exact ⟨i,j,(pair_pos _ _ _).mpr ⟨hij,B,hB,hi,hj⟩⟩

private lemma pair_connect (hF : family F (d+2)) (i j k : ι)
    (he : 0 < pairMatrix F i j) (hk : k ∈ active F) :
    0 < pairMatrix F i k ∨ 0 < pairMatrix F k j := by
  by_cases hki : k = i
  · exact Or.inr (by rwa [hki])
  by_cases hkj : k = j
  · exact Or.inl (by rwa [hkj])
  obtain ⟨hij,B,hB,hi,hj⟩ := (pair_pos _ _ _).mp he
  obtain ⟨C,hC,hkC⟩ := (active_iff _ _).mp hk
  obtain ⟨D,hD,hkD,hDB⟩ := hF.2 B hB C hC {k} (singleton_subset_iff.mpr hkC)
  have hkd := singleton_subset_iff.mp hkD
  by_cases hiD : i ∈ D
  · exact Or.inl ((pair_pos _ _ _).mpr ⟨Ne.symm hki,D,hD,hiD,hkd⟩)
  by_cases hjD : j ∈ D
  · exact Or.inr ((pair_pos _ _ _).mpr ⟨hkj,D,hD,hkd,hjD⟩)
  have hsub : D.erase k ⊆ (B.erase i).erase j := by
    intro x hx
    obtain ⟨hne,hxD⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun h => hjD (h ▸ hxD),mem_erase.mpr
      ⟨fun h => hiD (h ▸ hxD),(mem_union.mp (hDB hxD)).resolve_right (fun h =>
        hne (mem_singleton.mp h))⟩⟩
  have hd := card_le_card hsub
  rw [card_erase_of_mem hkd,card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),
    card_erase_of_mem hi,hF.1 D hD,hF.1 B hB] at hd
  omega

omit [Fintype ι] in
private lemma pair_flip (F : Finset (Finset ι)) (i j : ι) :
    pairMatrix F j i = pairMatrix F i j := by simpa using (pair_herm F).apply i j

private noncomputable def part (F : Finset (Finset ι)) (i : ι) : Finset ι :=
  (active F).filter fun j => pairMatrix F i j = 0

private lemma part_eq (hF : family F (d+2)) {i j : ι}
    (hi : i ∈ active F) (hj : j ∈ active F) :
    part F i = part F j ↔ pairMatrix F i j = 0 := by
  constructor
  · intro h
    have hj' : j ∈ part F j := mem_filter.mpr ⟨hj,by simp [pairMatrix]⟩
    rw [← h] at hj'
    exact (mem_filter.mp hj').2
  intro h
  ext k
  simp only [part,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro hik
    apply le_antisymm _ (pair_nonneg _ _ _)
    by_contra! h'
    rcases pair_connect hF j k i h' hi with he|he
    · rw [pair_flip F i j,h] at he
      exact lt_irrefl _ he
    · exact he.ne' hik
  intro hjk
  apply le_antisymm _ (pair_nonneg _ _ _)
  by_contra! h'
  rcases pair_connect hF i k j h' hj with he|he
  · exact he.ne' h
  · exact he.ne' hjk

omit [Fintype ι] in
private lemma entry_two (hF : family F 2) (i j : ι) (h : 0 < pairMatrix F i j) :
    pairMatrix F i j = 1 := by
  obtain ⟨hij,B,hB,hi,hj⟩ := (pair_pos _ _ _).mp h
  have hsingle : (F.filter fun D => i ≠ j ∧ i ∈ D ∧ j ∈ D) = {B} := by
    have hb (C : Finset ι) (hC : C ∈ F) (hic : i ∈ C) (hjc : j ∈ C) : {i,j} = C :=
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hic,singleton_subset_iff.mpr hjc⟩) (by rw [hF.1 _ hC,card_pair hij])
    ext C
    rw [mem_filter,mem_singleton]
    exact ⟨fun hh => (hb C hh.1 hh.2.2.1 hh.2.2.2).symm.trans (hb B hB hi hj),
      fun hh => hh ▸ ⟨hB,hij,hi,hj⟩⟩
  unfold pairMatrix
  rw [sum_boole,hsingle]
  simp

private lemma base_row (hF : family F 2) {x : ι → ℝ}
    (hx : ∑ j ∈ active F, x j = 0) (i : ι) :
    (pairMatrix F *ᵥ x) i = if i ∈ active F then -(∑ j ∈ part F i, x j) else 0 := by
  by_cases hi : i ∈ active F
  · rw [ite_eq_left hi,← zero_sub,← hx]
    change (∑ j, pairMatrix F i j * x j) = _
    have he : ∑ j ∈ active F, x j = ∑ j, if j ∈ active F then x j else 0 := by
      rw [← sum_filter]
      simp
    rw [he,show (∑ j ∈ part F i, x j) =
        ∑ j, if j ∈ part F i then x j else 0 by rw [← sum_filter]; simp,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hij : pairMatrix F i j = 0
    · simp [part,hij]
    have h := lt_of_le_of_ne (pair_nonneg F i j) (Ne.symm hij)
    obtain ⟨_,B,hB,_,hj⟩ := (pair_pos _ _ _).mp h
    have hj' := (active_iff F j).mpr ⟨B,hB,hj⟩
    simp [part,entry_two hF i j h,hj']
  rw [ite_eq_right hi]
  change (∑ j, pairMatrix F i j * x j) = 0
  apply sum_eq_zero
  intro j _
  rw [show pairMatrix F i j = 0 by
    apply le_antisymm _ (pair_nonneg _ _ _)
    by_contra! h
    obtain ⟨_,B,hB,h',_⟩ := (pair_pos _ _ _).mp h
    exact hi ((active_iff F i).mpr ⟨B,hB,h'⟩),zero_mul]

private lemma base_signature (hF : family F 2) (hne : F.Nonempty) :
    ExactlyOnePosEig (pairMatrix F) := by
  apply one_eigen (pair_herm F) (total_pos (d := 0) hF hne)
    (fun i => if i ∈ active F then 1 else 0)
  intro x hx
  have hs : ∑ i ∈ active F, x i = 0 := by
    simpa only [dotProduct,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
      univ_inter] using hx
  unfold dotProduct
  simp only [base_row hF hs,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← sum_fiberwise_of_maps_to
    (show ∀ i ∈ active F, part F i ∈ (active F).image (part F) from
      fun i hi => mem_image_of_mem _ hi)]
  apply sum_nonpos
  intro C hC
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
  have hset : ((active F).filter fun j => part F j = part F i) = part F i := by
    ext j
    rw [mem_filter,show (j ∈ part F i) = (j ∈ active F ∧ pairMatrix F i j = 0)
      from propext mem_filter]
    exact and_congr_right fun hj => by rw [eq_comm,part_eq (d := 0) hF hi hj]
  have hmul : (∑ j ∈ (active F).filter (fun k => part F k = part F i),
      x j * -(∑ k ∈ part F j, x k)) =
      (∑ j ∈ part F i, x j)* -(∑ j ∈ part F i, x j) := by
    rw [sum_mul]
    apply sum_congr hset
    intro j hj
    rw [← (part_eq (d := 0) hF hi (mem_filter.mp hj).1).mpr (mem_filter.mp hj).2]
  rw [hmul,mul_neg]
  exact neg_nonpos.mpr (mul_self_nonneg _)

private lemma local_bound (hF : family F (d+3)) (i : ι) (x : ι → ℝ)
    (ih : (link F i).Nonempty → ExactlyOnePosEig (pairMatrix (link F i))) :
    x ⬝ᵥ pairMatrix (link F i) *ᵥ x ≤
      (↑(d+1:ℕ):ℝ)*(((pairMatrix F *ᵥ x) i)^2 / (pairMatrix F *ᵥ 1) i) := by
  have hd : (0:ℝ) < (↑(d+1:ℕ):ℝ) := by positivity
  by_cases h : (link F i).Nonempty
  · have hpos := total_pos (family_link hF i) h
    have hp := hpos
    rw [link_vec hF] at hp
    have hw := pos_of_mul_pos_right hp hd.le
    by_cases hx : 0 ≤ x ⬝ᵥ pairMatrix (link F i) *ᵥ x
    · obtain ⟨hA,hq⟩ := ih h
      have h' := signature_det hA hq x 1 hx hpos.le
      rw [link_vec hF,link_vec hF] at h'
      rw [← mul_div_assoc,le_div_iff₀ hw]
      apply le_of_mul_le_mul_left _ hd
      linarith
    exact (le_of_not_ge hx).trans (by positivity)
  have he : link F i = ∅ := not_nonempty_iff_eq_empty.mp h
  have hh : pairMatrix (link F i) = 0 := by ext j k; simp [he,pairMatrix]
  have hz := link_vec hF 1 i
  rw [hh,zero_mulVec,dotProduct_zero] at hz
  rw [hh,zero_mulVec,dotProduct_zero,(mul_eq_zero.mp hz.symm).resolve_left hd.ne']
  simp

private lemma pack_signature (d : ℕ) (hF : family F (d+2)) (hne : F.Nonempty) :
    ExactlyOnePosEig (pairMatrix F) := by
  induction d generalizing F with
  | zero => exact base_signature hF hne
  | succ d ih =>
    apply one_eigen (pair_herm F) (total_pos hF hne) (pairMatrix F *ᵥ 1)
    apply local_to_global (pair_herm F) (pair_nonneg F) (pair_exists hF hne)
      (fun i j k hij hk => pair_connect hF i j k hij (active_row hF k hk))
    intro x
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (↑(d+1:ℕ):ℝ) by positivity)
    rw [← sum_quadratic hF,mul_sum]
    exact sum_le_sum fun i _ => local_bound hF i x (ih (family_link hF i))

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [DecidableEq V]
variable {M : Finset V}

private def forget (S : Finset M) : Finset V :=
  S.map (Function.Embedding.subtype fun i => i ∈ M)

omit [AddCommGroup V] [DecidableEq V] in
private lemma forget_mem (S : Finset M) (i : M) : i.val ∈ forget S ↔ i ∈ S :=
  mem_map' (Function.Embedding.subtype fun i => i ∈ M)

omit [AddCommGroup V] [DecidableEq V] in
private lemma forget_sub (B D : Finset M) : forget B ⊆ forget D ↔ B ⊆ D := by
  constructor
  · intro h i hi
    exact (forget_mem D i).mp (h ((forget_mem B i).mpr hi))
  · exact fun h => map_subset_map.mpr h

omit [AddCommGroup V] in
private lemma forget_subtype {B : Finset V} (h : B ⊆ M) :
    forget (B.subtype fun x => x ∈ M) = B := subtype_map_of_mem (fun _ hx => h hx)

private noncomputable def bases (k : Type) [Field k] [Module k V] (M : Finset V) :=
  (univ : Finset (Finset M)).filter fun B => configBasis k V M (forget B)

omit [DecidableEq V] in
private lemma mem_bases (B : Finset M) :
    B ∈ bases k M ↔ configBasis k V M (forget B) := by simp [bases]

private lemma extend_config (P T : Finset V) (ht : T ⊆ M) (hs : P ⊆ T)
    (hi : LinearIndepOn k id (P:Set V)) (hp : Submodule.span k (T:Set V) = ⊤) :
    ∃ D ∈ bases k M, P ⊆ forget D ∧ forget D ⊆ T := by
  obtain ⟨b,hb,hpb,htb,hbi⟩ := exists_linearIndepOn_id_extension hi
    (show (P:Set V) ⊆ (T:Set V) from hs)
  let D := (T.finite_toSet.subset hb).toFinset
  have he : (D:Set V) = b := Set.Finite.coe_toFinset _
  have hdt : D ⊆ T := show (D:Set V) ⊆ (T:Set V) from he ▸ hb
  refine ⟨D.subtype (fun x => x ∈ M),?_⟩
  rw [mem_bases,forget_subtype (hdt.trans ht)]
  refine ⟨⟨hdt.trans ht,?_,?_⟩,?_,hdt⟩
  · change LinearIndepOn k id (D:Set V)
    rwa [he]
  · rw [he,eq_top_iff,← hp]
    exact Submodule.span_le.mpr htb
  · exact show (P:Set V) ⊆ (D:Set V) from he ▸ hpb

private lemma config_family (k : Type) [Field k] [Module k V] (M : Finset V) :
    family (bases k M) (Module.finrank k V) := by
  constructor
  · intro B hB
    obtain ⟨_,hi,hg⟩ := (mem_bases _).mp hB
    let b := Module.Basis.mk hi (by simpa using hg.ge)
    rw [Module.finrank_eq_card_basis b,Fintype.card_coe,forget,card_map]
  intro B hB C hC S hS
  obtain ⟨hb,_,hp⟩ := (mem_bases _).mp hB
  obtain ⟨hc,hi,_⟩ := (mem_bases _).mp hC
  have hs := (forget_sub _ _).mpr hS
  have ht : forget B ∪ forget S ⊆ M := union_subset hb (hs.trans hc)
  have he : Submodule.span k ((↑(forget B ∪ forget S)):Set V) = ⊤ := by
    rw [eq_top_iff,← hp]
    exact Submodule.span_mono (show (forget B : Set V) ⊆ _ from subset_union_left)
  have hInd : LinearIndepOn k id (forget C:Set V) := hi
  obtain ⟨D,hD,hsd,hdb⟩ := extend_config (forget S) _ ht subset_union_right
    (hInd.mono hs) he
  refine ⟨D,hD,(forget_sub _ _).mp hsd,(forget_sub _ _).mp ?_⟩
  simpa only [forget,map_union] using hdb

private lemma config_nonempty (h : Submodule.span k (M:Set V) = ⊤) :
    (bases k M).Nonempty := by
  obtain ⟨D,hD,_⟩ := extend_config ∅ M (Subset.rfl) (empty_subset _)
    (by rw [coe_empty]; exact linearIndependent_empty k V) h
  exact ⟨D,hD⟩

private lemma pair_hr (k : Type) [Field k] [Module k V] (M : Finset V) :
    pairMatrix (bases k M) = hrMat k V M := by
  ext i j
  by_cases hij : i = j
  · simp [hij,hrMat,pairMatrix]
  let U := (bases k M).filter (fun B => i ≠ j ∧ i ∈ B ∧ j ∈ B)
  let Y := {B : Finset V // configBasis k V M B ∧ {i.val,j.val} ⊆ B}
  let g : U → Y := fun B => ⟨forget B.val,by
    obtain ⟨hB,_,hi,hj⟩ := mem_filter.mp B.property
    exact ⟨(mem_bases _).mp hB,insert_subset_iff.mpr ⟨(forget_mem _ _).mpr hi,
      singleton_subset_iff.mpr ((forget_mem _ _).mpr hj)⟩⟩⟩
  have hi : Function.Injective g := by
    intro B C h
    exact Subtype.ext (map_injective _ (congrArg Subtype.val h : forget B.val = forget C.val))
  have hs : Function.Surjective g := by
    intro C
    obtain ⟨hC,hijC⟩ := C.property
    let B := C.val.subtype (fun x => x ∈ M)
    have he : forget B = C.val := forget_subtype hC.1
    have hB : B ∈ U := by
      unfold U
      rw [mem_filter,mem_bases,← forget_mem,← forget_mem B j,he]
      exact ⟨hC,hij,(insert_subset_iff.mp hijC).1,
        singleton_subset_iff.mp (insert_subset_iff.mp hijC).2⟩
    exact ⟨⟨B,hB⟩,Subtype.ext he⟩
  have hc := Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hc
  unfold pairMatrix hrMat basisCountWithin
  rw [sum_boole,ite_eq_right hij]
  exact congrArg Nat.cast hc

theorem prove_claim_3 : Audit.A3515.claim_3 := by
  intro k V _ _ _ _ M hM hd
  rw [← pair_hr]
  apply pack_signature (Module.finrank k V - 2) _ (config_nonempty hM)
  rw [Nat.sub_add_cancel hd]
  exact config_family k M

end Sub.S8460
