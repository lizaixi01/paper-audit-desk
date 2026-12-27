import Mathlib
import Audit.A3529

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10195

open Audit.A3529

open Finset
open Matrix hiding IsTotallyUnimodular
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

private noncomputable def realMatrix (A : Matrix I J ℤ) : Matrix I J ℝ :=
  A.map (Int.cast : ℤ → ℝ)

omit [Fintype I] [DecidableEq J] in
private lemma cast_action (A : Matrix I J ℤ) (z : J → ℤ) (i : I) :
    (realMatrix A *ᵥ (fun j => (z j:ℝ))) i = ((A *ᵥ z) i:ℝ) := by
  simp [realMatrix,mulVec,dotProduct]

-- Select a square set of independent tight rows. Since their joint
-- kernel is zero, these rows determine all the variables.
omit [DecidableEq J] in
private lemma square_rows (A : Matrix I J ℝ) (T : Set I)
    (hk : ∀ d, (∀ i ∈ T, (A *ᵥ d) i = 0) → d = 0) :
    ∃ f : J → I, (∀ j, f j ∈ T) ∧
      ∀ d, (∀ j, (A *ᵥ d) (f j) = 0) → d = 0 := by
  obtain ⟨S,hs,hspan,hli⟩ := exists_linearIndependent ℝ (A.row '' T)
  let _ : Fintype S := (((Set.toFinite T).image A.row).subset hs).fintype
  have he (u : S) : ∃ i ∈ T, A.row i = u.val := hs u.property
  choose g hg he' using he
  let B := A.submatrix g id
  have hB (d : J → ℝ) (hd : ∀ u : S, (A *ᵥ d) (g u) = 0) : d = 0 := by
    apply hk
    intro i hi
    have hrow : A.row i ∈ Submodule.span ℝ S := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hi)
    rw [mulVec_apply]
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ d = 0) ?_ ?_ ?_ ?_ hrow
    · intro x hx
      have h := hd ⟨x,hx⟩
      rwa [mulVec_apply,he'] at h
    · exact zero_dotProduct _
    · intro x y _ _ hx hy
      rw [add_dotProduct,hx,hy,add_zero]
    · intro a x _ hx
      rw [smul_dotProduct,hx,smul_zero]
  have hi : Function.Injective B.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    exact hB d (fun u => congrFun hd u)
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  have h2 := hli.fintype_card_le_finrank
  simp only [Module.finrank_pi] at h1 h2
  let e : J ≃ S := Fintype.equivOfCardEq (le_antisymm h1 h2)
  refine ⟨g ∘ e,fun j => hg (e j),?_⟩
  intro d hd
  apply hB
  intro u
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hd (e.symm u)

private lemma tight_integer (A : Matrix I J ℤ) (hu : A.IsTotallyUnimodular)
    (T : Set I) (x : J → ℝ) (ht : ∀ i ∈ T, ∃ c : ℤ, (realMatrix A *ᵥ x) i = c)
    (hk : ∀ d, (∀ i ∈ T, (realMatrix A *ᵥ d) i = 0) → d = 0) :
    ∃ z : J → ℤ, ∀ j, x j = z j := by
  obtain ⟨f,hf,hf'⟩ := square_rows (realMatrix A) T hk
  let B := A.submatrix f id
  have hd : B.det ≠ 0 := by
    intro he
    obtain ⟨z,hz,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have hz' : (fun j => (z j:ℝ)) = 0 := by
      apply hf'
      intro j
      change (realMatrix B *ᵥ (fun j => (z j:ℝ))) j = 0
      rw [cast_action,heq]
      simp
    apply hz
    ext j
    exact_mod_cast (show (z j:ℝ) = 0 from congrFun hz' j)
  have hd' : IsUnit B.det := by
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype A).mp hu J f id
    change s.cast = B.det at hs
    rw [← hs] at hd ⊢
    cases s <;> first | exact isUnit_one | exact isUnit_one.neg | exact (hd rfl).elim
  choose c hc using fun j => ht (f j) (hf j)
  let z := B⁻¹ *ᵥ c
  have hB : B *ᵥ z = c := by
    unfold z
    rw [mulVec_mulVec,mul_nonsing_inv B hd',one_mulVec]
  have hx : x - (fun j => (z j:ℝ)) = 0 := by
    apply hf'
    intro j
    rw [mulVec_sub,Pi.sub_apply,hc]
    change (c j:ℝ) - (realMatrix B *ᵥ (fun j => (z j:ℝ))) j = 0
    rw [cast_action,hB,sub_self]
  exact ⟨z,fun j => congrFun (sub_eq_zero.mp hx) j⟩

private def inBox {K : Type} (l u : K → ℤ) (y : K → ℝ) : Prop :=
  ∀ i, (l i:ℝ) ≤ y i ∧ y i ≤ u i

private def atWall {K : Type} (l u : K → ℤ) (y : K → ℝ) (i : K) : Prop :=
  y i = l i ∨ y i = u i

-- Follow a nonzero direction, parallel to every tight constraint, to a new wall.
private lemma next_wall {l u : I → ℤ} {y d : I → ℝ}
    (hy : inBox l u y) (hd : d ≠ 0) (hp : ∀ i, atWall l u y i → d i = 0) :
    ∃ t : ℝ, 0 < t ∧ inBox l u (y + t • d) ∧
      ∃ i, d i ≠ 0 ∧ atWall l u (y + t • d) i := by
  let S := univ.filter fun i => d i ≠ 0
  let step := fun i => if 0 < d i then ((u i:ℝ)-y i)/d i else (y i-l i)/(-d i)
  have hS : S.Nonempty := by
    by_contra h
    exact hd (funext fun i => by
      exact not_not.mp fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image step hS
  have hj' : d j ≠ 0 := (mem_filter.mp hj).2
  have ht : 0 < step j := by
    unfold step
    split
    · exact div_pos (sub_pos.mpr ((hy j).2.lt_of_ne (fun he => hj' (hp j (.inr he))))) ‹_›
    · have hd' : d j < 0 := (le_of_not_gt ‹¬0 < d j›).lt_of_ne hj'
      exact div_pos (sub_pos.mpr ((hy j).1.lt_of_ne (fun he => hj' (hp j (.inl he.symm)))))
        (neg_pos.mpr hd')
  refine ⟨step j,ht,?_,j,hj',?_⟩
  · intro i
    obtain ⟨hlo,hhi⟩ := hy i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases h : d i = 0
    · simpa [h] using hy i
    have hi := hmin i (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_cases hp : 0 < d i
    · rw [show step i = ((u i:ℝ)-y i)/d i from ite_eq_left hp] at hi
      constructor <;> linarith [(le_div_iff₀ hp).mp hi,mul_pos ht hp]
    have hn : 0 < -d i := neg_pos.mpr ((le_of_not_gt hp).lt_of_ne h)
    rw [show step i = (y i-l i)/(-d i) from ite_eq_right hp] at hi
    constructor <;> linarith [(le_div_iff₀ hn).mp hi,mul_pos ht hn]
  · simp only [atWall,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold step
    split
    · right
      rw [div_mul_cancel₀ _ hj']
      ring
    · left
      have h1 := div_mul_cancel₀ (y j-(l j:ℝ)) (neg_ne_zero.mpr hj')
      linarith

omit [DecidableEq J] in
private lemma tight_optimum (A : Matrix I J ℝ) (hA : ∀ x, A *ᵥ x = 0 → x = 0)
    {l u : I → ℤ} (c x : J → ℝ) (hx : inBox l u (A *ᵥ x)) :
    ∃ y, inBox l u (A *ᵥ y) ∧ c ⬝ᵥ x ≤ c ⬝ᵥ y ∧
      ∀ d, (∀ i, atWall l u (A *ᵥ y) i → (A *ᵥ d) i = 0) → d = 0 := by
  let active := fun y => univ.filter (atWall l u (A *ᵥ y))
  let F := univ.filter fun S : Finset I => ∃ y, inBox l u (A *ᵥ y) ∧
    c ⬝ᵥ x ≤ c ⬝ᵥ y ∧ active y = S
  have hf : active x ∈ F := mem_filter.mpr ⟨mem_univ _,x,hx,le_rfl,rfl⟩
  obtain ⟨S,hS,hbest⟩ := F.exists_max_image card ⟨_,hf⟩
  obtain ⟨y,hy,hc,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨y,hy,hc,?_⟩
  intro v hv
  by_contra hne
  have hd : ∃ d : J → ℝ, d ≠ 0 ∧ 0 ≤ c ⬝ᵥ d ∧
      ∀ i, atWall l u (A *ᵥ y) i → (A *ᵥ d) i = 0 := by
    rcases le_total 0 (c ⬝ᵥ v) with h|h
    · exact ⟨v,hne,h,hv⟩
    exact ⟨-v,neg_ne_zero.mpr hne,by rw [dotProduct_neg]; exact neg_nonneg.mpr h,
      fun i h => by rw [mulVec_neg,Pi.neg_apply,hv i h,neg_zero]⟩
  obtain ⟨d,hd,hcd,hvd⟩ := hd
  obtain ⟨t,ht,hstep,i,hdi,hnew⟩ := next_wall hy (fun h => hd (hA d h)) hvd
  let z := y + t • d
  have he : A *ᵥ z = A *ᵥ y + t • (A *ᵥ d) := by rw [show z = _ from rfl,mulVec_add,mulVec_smul]
  have hz : active z ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,z,by rwa [he],hc.trans ?_,rfl⟩
    unfold z
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le hcd)
  have hsub : active y ⊆ active z := by
    intro j hj
    obtain ⟨hju,hj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hju,?_⟩
    rw [he]
    simpa only [atWall,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hvd j hj,mul_zero,add_zero] using hj
  have hsame := eq_of_subset_of_card_le hsub (hbest _ hz)
  have hi : i ∈ active z := mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩
  rw [← hsame] at hi
  exact hdi (hvd i (mem_filter.mp hi).2)

omit [Fintype I] [Fintype J] [DecidableEq J] in
private lemma tu_of_minors {A : Matrix I J ℤ} (h : IsTotallyUnimodular A) :
    A.IsTotallyUnimodular := by
  intro k r c _ _
  cases k with
  | zero => exact ⟨1,by simp⟩
  | succ k =>
    rcases h _ (Nat.succ_pos _) r c with hz|ho|hm
    · exact ⟨0,by rw [hz]; rfl⟩
    · exact ⟨1,by rw [ho]; rfl⟩
    · exact ⟨-1,by rw [hm]; rfl⟩

private lemma box_round {A : Matrix I J ℤ} (hu : A.IsTotallyUnimodular)
    (l u : I → ℕ) (b : J → ℕ) (c x : J → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ b j)
    (hb : ∀ i, (l i:ℝ) ≤ (realMatrix A *ᵥ x) i ∧ (realMatrix A *ᵥ x) i ≤ u i) :
    ∃ z : J → ℕ, (∀ j, z j ≤ b j) ∧
      (∀ i, (l i:ℝ) ≤ (realMatrix A *ᵥ (fun j => (z j:ℝ))) i ∧
        (realMatrix A *ᵥ (fun j => (z j:ℝ))) i ≤ u i) ∧
      c ⬝ᵥ x ≤ c ⬝ᵥ (fun j => (z j:ℝ)) := by
  let B := fromRows A (1 : Matrix J J ℤ)
  let L : I ⊕ J → ℤ := Sum.elim (fun i => (l i:ℤ)) (fun _ => 0)
  let U : I ⊕ J → ℤ := Sum.elim (fun i => (u i:ℤ)) (fun j => (b j:ℤ))
  have top (v : J → ℝ) (i : I) : (realMatrix B *ᵥ v) (.inl i) = (realMatrix A *ᵥ v) i := rfl
  have bot (v : J → ℝ) (j : J) : (realMatrix B *ᵥ v) (.inr j) = v j := by
    change (∑ k, ((B (.inr j) k : ℤ):ℝ) * v k) = v j
    simp [B,Matrix.one_apply]
  have hB (v : J → ℝ) (hv : realMatrix B *ᵥ v = 0) : v = 0 := by
    ext j
    rw [← bot v j,hv]
    rfl
  have hfeas : inBox L U (realMatrix B *ᵥ x) := by
    rintro (i|j)
    · simpa only [L,U,Sum.elim_inl,Int.cast_natCast,top] using hb i
    · simpa only [L,U,Sum.elim_inr,Int.cast_natCast,Int.cast_zero,bot] using hx j
  obtain ⟨y,hy,hcost,hk⟩ := tight_optimum (realMatrix B) hB c x hfeas
  let T := {i | atWall L U (realMatrix B *ᵥ y) i}
  have hT : ∀ i ∈ T, ∃ v : ℤ, (realMatrix B *ᵥ y) i = v := by
    intro i hi
    exact Or.elim hi (fun h => ⟨L i,h⟩) (fun h => ⟨U i,h⟩)
  obtain ⟨w,hw⟩ := tight_integer B hu.fromRows_one T y hT hk
  have hyj (j : J) : 0 ≤ (w j:ℝ) ∧ (w j:ℝ) ≤ b j := by
    simpa only [L,U,Sum.elim_inr,bot,hw,Int.cast_zero,Int.cast_natCast] using hy (.inr j)
  have hw' (j : J) : (0:ℤ) ≤ w j ∧ w j ≤ b j := by exact_mod_cast hyj j
  let z := fun j => (w j).toNat
  have he : (fun j => (z j:ℝ)) = y := by
    ext j
    rw [hw]
    exact_mod_cast Int.toNat_of_nonneg (hw' j).1
  refine ⟨z,fun j => Int.toNat_le.mpr (hw' j).2,?_,?_⟩
  · intro i
    rw [he]
    simpa only [L,U,Sum.elim_inl,top,Int.cast_natCast] using hy (.inl i)
  rwa [he]

private def cube {K : Type} (B : ℝ) : Set (K → ℝ) := Set.Icc 0 (fun _ => B)

private lemma cube_zero {K : Type} {B : ℝ} (h : 0 ≤ B) : (0 : K → ℝ) ∈ cube B :=
  ⟨le_rfl,fun _ => h⟩

private lemma coordinate_min {K : Type} [Fintype K] {z c : K → ℝ} {B : ℝ}
    (hz : z ∈ cube B) (h : ∀ v ∈ cube B, z ⬝ᵥ c ≤ v ⬝ᵥ c)
    (i : K) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ B) : z i * c i ≤ t * c i := by
  let v := Function.update z i t
  have hv : v ∈ cube B := by
    constructor
    · intro j
      by_cases he : j = i
      · subst j; simpa [v] using ht
      · rw [show v j = z j from Function.update_of_ne he _ _]
        exact hz.1 j
    · intro j
      by_cases he : j = i
      · subst j; simpa [v] using hu
      · rw [show v j = z j from Function.update_of_ne he _ _]
        exact hz.2 j
  have hmin := h v hv
  have hs : (∑ j ∈ univ.erase i, z j*c j) = ∑ j ∈ univ.erase i, v j*c j :=
    sum_congr rfl fun j hj => by rw [show v j = z j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  unfold dotProduct at hmin
  rw [← add_sum_erase _ (fun j => z j*c j) (mem_univ i),
    ← add_sum_erase _ (fun j => v j*c j) (mem_univ i),hs,
    show v i = t from Function.update_self _ _ _] at hmin
  exact le_of_add_le_add_right hmin

private noncomputable def payout {K L : Type} [Fintype K] [Fintype L] (A : Matrix K L ℝ)
    (a x : K → ℝ) (y : L → ℝ) : ℝ :=
  x ⬝ᵥ (a - A *ᵥ y) + (1 : L → ℝ) ⬝ᵥ y

private lemma payout_right {K L : Type} [Fintype K] [Fintype L] (A : Matrix K L ℝ)
    (a x : K → ℝ) (y : L → ℝ) :
    payout A a x y = x ⬝ᵥ a - y ⬝ᵥ (Aᵀ *ᵥ x - 1) := by
  unfold payout
  rw [dotProduct_sub,dotProduct_mulVec,mulVec_transpose,dotProduct_sub,
    dotProduct_comm y (x ᵥ* A),dotProduct_comm y 1]
  ring

-- A compact saddle-point problem suffices. The caps are strictly
-- larger than the right hand sides of the two incidence systems.
private lemma box_saddle {K L : Type} [Fintype K] [Fintype L] (A : Matrix K L ℝ)
    (a : K → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ x ∈ cube 2, ∃ y ∈ cube B, IsSaddlePointOn (cube 2) (cube B) (payout A a) x y := by
  refine Sion.exists_isSaddlePointOn ⟨0,cube_zero (by norm_num)⟩ (convex_Icc _ _)
    isCompact_Icc ?_ ?_ (convex_Icc _ _) ⟨0,cube_zero hB⟩ isCompact_Icc ?_ ?_
  · intro y _
    apply ContinuousOn.lowerSemicontinuousOn
    unfold payout dotProduct
    fun_prop
  · intro y _
    apply ConvexOn.quasiconvexOn
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ z _ s t _ _ h
    simp only [payout,add_dotProduct,smul_dotProduct,smul_eq_mul]
    apply le_of_eq
    linear_combination -((1 : L → ℝ) ⬝ᵥ y) * h
  · intro x _
    apply ContinuousOn.upperSemicontinuousOn
    simp only [payout_right,dotProduct]
    fun_prop
  · intro x _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨convex_Icc _ _,?_⟩
    intro y _ z _ s t _ _ h
    simp only [payout_right,add_dotProduct,smul_dotProduct,smul_eq_mul]
    apply le_of_eq
    linear_combination (x ⬝ᵥ a) * h

private lemma incidence_duality {K L : Type} [Fintype K] [Fintype L] (A : Matrix K L ℝ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hc : ∀ j, ∃ i, A i j = 1)
    {a : K → ℝ} (ha0 : 0 ≤ a) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, a i < B) :
    ∃ x ∈ cube 2, ∃ y ∈ cube B, 1 ≤ Aᵀ *ᵥ x ∧ A *ᵥ y ≤ a ∧
      x ⬝ᵥ a ≤ (1 : L → ℝ) ⬝ᵥ y := by
  obtain ⟨x,hx,y,hy,hs⟩ := box_saddle A a hB
  have hl (v : K → ℝ) (hv : v ∈ cube 2) :
      x ⬝ᵥ (a - A *ᵥ y) ≤ v ⬝ᵥ (a - A *ᵥ y) := by
    exact le_of_add_le_add_right (hs v hv y hy)
  have hr (v : L → ℝ) (hv : v ∈ cube B) :
      y ⬝ᵥ (Aᵀ *ᵥ x - 1) ≤ v ⬝ᵥ (Aᵀ *ᵥ x - 1) := by
    have h := hs x hx v hv
    rw [payout_right,payout_right] at h
    linarith
  have hA (i : K) (j : L) : 0 ≤ A i j := (ha i j).elim (fun h => h.ge) (fun h => h ▸ zero_le_one)
  have hcol (i : K) (j : L) (hij : A i j = 1) : x i ≤ (Aᵀ *ᵥ x) j := by
    have ht := single_le_sum (f := fun k => A k j * x k)
      (fun k _ => mul_nonneg (hA k j) (hx.1 k)) (mem_univ i)
    rw [hij,one_mul] at ht
    exact ht
  have hrow (i : K) (j : L) (hij : A i j = 1) : y j ≤ (A *ᵥ y) i := by
    have ht := single_le_sum (f := fun k => A i k * y k)
      (fun k _ => mul_nonneg (hA i k) (hy.1 k)) (mem_univ j)
    rw [hij,one_mul] at ht
    exact ht
  have hload : A *ᵥ y ≤ a := by
    intro i
    by_contra! hi
    have hh := coordinate_min hx hl i 2 (by norm_num) le_rfl
    rw [Pi.sub_apply] at hh
    have hxi : 2 ≤ x i := by
      by_contra! h
      linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hi)]
    have hzero : (A *ᵥ y) i = 0 := by
      apply sum_eq_zero
      intro j _
      rcases ha i j with hj|hj
      · exact mul_eq_zero_of_left hj _
      apply mul_eq_zero_of_right
      have hp : 1 < (Aᵀ *ᵥ x) j := by linarith [hcol i j hj]
      have hq := coordinate_min hy hr j 0 le_rfl hB
      rw [Pi.sub_apply,Pi.one_apply,zero_mul] at hq
      exact le_antisymm (nonpos_of_mul_nonpos_left hq (sub_pos.mpr hp)) (hy.1 j)
    exact (not_lt.mpr (hzero.le.trans (ha0 i))) hi
  refine ⟨x,hx,y,hy,?_,hload,?_⟩
  · intro j
    obtain ⟨i,hij⟩ := hc j
    have hyb : y j < B := (hrow i j hij).trans_lt ((hload i).trans_lt (hb i))
    have hq := coordinate_min hy hr j B hB le_rfl
    rw [Pi.sub_apply,Pi.one_apply] at hq
    change 1 ≤ _
    by_contra! h
    linarith [mul_pos (sub_pos.mpr hyb) (sub_pos.mpr h)]
  · have h := hs 0 (cube_zero (by norm_num)) 0 (cube_zero hB)
    simpa [payout] using h

variable [DecidableEq I]

-- Round the two optimizers independently, towards better objectives.
-- Weak duality then forces equality of the two integral values.
private lemma integral_duality (A : Matrix I J ℤ) (hu : A.IsTotallyUnimodular)
    (ha : ∀ i j, realMatrix A i j = 0 ∨ realMatrix A i j = 1)
    (hc : ∀ j, ∃ i, realMatrix A i j = 1) (α : I → ℕ) :
    ∃ (x : I → ℕ) (y : J → ℕ),
      1 ≤ (realMatrix A)ᵀ *ᵥ (fun i => (x i:ℝ)) ∧
      realMatrix A *ᵥ (fun j => (y j:ℝ)) ≤ (fun i => (α i:ℝ)) ∧
      (∑ i, α i*x i) = ∑ j, y j := by
  let B := (∑ i, α i)+1
  let a : I → ℝ := fun i => α i
  let R := realMatrix A
  have ha0 : 0 ≤ a := fun i => Nat.cast_nonneg _
  have hb (i : I) : a i < B := by
    have h := single_le_sum (f := α) (fun j _ => Nat.zero_le _) (mem_univ i)
    change (α i:ℝ) < (B:ℝ)
    exact_mod_cast (Nat.lt_succ_of_le h : α i < B)
  obtain ⟨x,hx,y,hy,hcov,hload,hpay⟩ :=
    incidence_duality R ha hc ha0 (Nat.cast_nonneg B) hb
  have hxu (j : J) : (Rᵀ *ᵥ x) j ≤ ((2 * Fintype.card I:ℕ):ℝ) := by
    have hle : (∑ i, R i j * x i) ≤ ∑ _i : I, (2:ℝ) := by
      apply sum_le_sum
      intro i _
      change R i j*x i ≤ 2
      rcases (show R i j = 0 ∨ R i j = 1 from ha i j) with h|h
      · rw [h,zero_mul]; norm_num
      rw [h,one_mul]
      exact hx.2 i
    change (∑ i, R i j*x i) ≤ _
    simpa [mul_comm] using hle
  have hy0 (i : I) : 0 ≤ (R *ᵥ y) i := by
    change 0 ≤ ∑ j, R i j*y j
    apply sum_nonneg
    intro j _
    have h : 0 ≤ realMatrix A i j := (ha i j).elim (fun h => h.ge) (fun h => h ▸ zero_le_one)
    exact mul_nonneg h (hy.1 j)
  have htx : realMatrix Aᵀ = Rᵀ := rfl
  obtain ⟨X,_,hX,hpx⟩ := box_round hu.transpose (fun _ => 1)
    (fun _ => 2*Fintype.card I) (fun _ => 2) (-a) x
    (fun i => ⟨hx.1 i,by simpa using hx.2 i⟩) (fun j => by
      rw [htx,Nat.cast_one]
      exact ⟨hcov j,hxu j⟩)
  obtain ⟨Y,_,hY,hpy⟩ := box_round hu (fun _ => 0) α (fun _ => B) 1 y
    (fun j => ⟨hy.1 j,hy.2 j⟩) (fun i => ⟨by rw [Nat.cast_zero]; exact hy0 i,hload i⟩)
  let u : I → ℝ := fun i => X i
  let v : J → ℝ := fun j => Y j
  have hX' : 1 ≤ Rᵀ *ᵥ u := by
    intro j
    have h := (hX j).1
    rw [htx,Nat.cast_one] at h
    exact h
  have hY' : R *ᵥ v ≤ a := fun i => (hY i).2
  refine ⟨X,Y,hX',hY',?_⟩
  have hle : a ⬝ᵥ u ≤ (1 : J → ℝ) ⬝ᵥ v := by
    rw [neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at hpx
    rw [dotProduct_comm x] at hpay
    exact hpx.trans (hpay.trans hpy)
  have hge : (1 : J → ℝ) ⬝ᵥ v ≤ a ⬝ᵥ u := by
    have h1 := dotProduct_le_dotProduct_of_nonneg_right hX'
      (show 0 ≤ v from fun j => Nat.cast_nonneg _)
    have h2 := dotProduct_le_dotProduct_of_nonneg_left hY'
      (show 0 ≤ u from fun i => Nat.cast_nonneg _)
    rw [mulVec_transpose] at h1
    rw [dotProduct_mulVec,dotProduct_comm u a] at h2
    exact h1.trans h2
  have heq := le_antisymm hle hge
  simp only [dotProduct,a,u,v,Pi.one_apply,one_mul] at heq
  exact_mod_cast heq

variable {V : Type} [Fintype V] [DecidableEq V] {C : Clutter V}

private lemma edge_action (C : Clutter V) (x : V → ℝ) (e : C.edges) :
    ((realMatrix C.incidenceMatrix)ᵀ *ᵥ x) e = ∑ v ∈ e.val, x v := by
  change (∑ v, ((C.incidenceMatrix v e):ℝ)*x v) = _
  simp only [Clutter.incidenceMatrix,ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,
    zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

private lemma edge_action_trans (C : Clutter V) (x : V → ℝ) (e : C.edges) :
    (realMatrix C.incidenceMatrixᵀ *ᵥ x) e = ∑ v ∈ e.val, x v :=
  edge_action C x e

private lemma incidence_flow (hu : C.incidenceMatrix.IsTotallyUnimodular) : C.HasMFMC := by
  intro α
  have ha (i : V) (j : C.edges) :
      realMatrix C.incidenceMatrix i j = 0 ∨ realMatrix C.incidenceMatrix i j = 1 := by
    by_cases h : i ∈ j.val <;> simp [realMatrix,Clutter.incidenceMatrix,h]
  have hc (j : C.edges) : ∃ i, realMatrix C.incidenceMatrix i j = 1 := by
    obtain ⟨v,hv⟩ := C.nonempty_mem _ j.property
    exact ⟨v,by simp [realMatrix,Clutter.incidenceMatrix,hv]⟩
  obtain ⟨x,y,hx,hy,hopt⟩ := integral_duality C.incidenceMatrix hu ha hc α
  let z := fun e => if h : e ∈ C.edges then y ⟨e,h⟩ else 0
  have hsum (f : Finset V → ℕ) : (∑ e ∈ C.edges, f e) = ∑ e : C.edges, f e.val := by
    rw [← sum_attach]
    rfl
  refine ⟨x,z,?_,?_,?_⟩
  · intro e he
    have h := hx ⟨e,he⟩
    rw [Pi.one_apply,edge_action] at h
    exact_mod_cast h
  · intro v
    rw [sum_filter,hsum]
    have h := hy v
    change (∑ e : C.edges, ((C.incidenceMatrix v e):ℝ)*(y e:ℝ)) ≤ (α v:ℝ) at h
    simp only [Clutter.incidenceMatrix,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul] at h
    simp only [z,dite_eq_left (Subtype.property _)]
    exact_mod_cast h
  rw [hsum]
  simpa only [z,dite_eq_left (Subtype.property _)] using hopt

-- A vector giving at least k units to every edge contains k covers.
-- The fractional first layer α/k can be rounded while reserving at least
-- k-1 units on every edge. We keep a minimal cover inside each layer.
private lemma first_layer (hu : C.incidenceMatrix.IsTotallyUnimodular)
    (m : ℕ) (α : V → ℕ) (hs : ∀ e ∈ C.edges, m+1 ≤ ∑ v ∈ e, α v) :
    ∃ z : V → ℕ, (∀ v, z v ≤ α v) ∧
      ∀ e ∈ C.edges, 1 ≤ ∑ v ∈ e, z v ∧ (∑ v ∈ e, z v) + m ≤ ∑ v ∈ e, α v := by
  let x := fun v => (α v:ℝ)/(m+1:ℝ)
  let u := fun e : C.edges => (∑ v ∈ e.val, α v)-m
  have hm : (0:ℝ) < m+1 := by positivity
  have hx (v : V) : 0 ≤ x v ∧ x v ≤ α v := by
    unfold x
    exact ⟨by positivity,(div_le_iff₀ hm).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (α v)])⟩
  have he (e : C.edges) : (↑(1:ℕ):ℝ) ≤ (realMatrix C.incidenceMatrixᵀ *ᵥ x) e ∧
      (realMatrix C.incidenceMatrixᵀ *ᵥ x) e ≤ u e := by
    rw [edge_action_trans]
    have h0 := hs e.val e.property
    have h1 : (m:ℝ)+1 ≤ ∑ v ∈ e.val, (α v:ℝ) := by exact_mod_cast h0
    unfold x u
    rw [← sum_div,Nat.cast_sub (by omega),Nat.cast_sum,Nat.cast_one]
    constructor
    · rw [le_div_iff₀ hm,one_mul]
      exact h1
    rw [div_le_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)]
  obtain ⟨z,hz,hz',_⟩ := box_round hu.transpose (fun _ => 1) u α 0 x hx he
  refine ⟨z,hz,?_⟩
  intro e hE
  have ht := hz' ⟨e,hE⟩
  rw [edge_action_trans] at ht
  have ht' : 1 ≤ ∑ v ∈ e, z v ∧ (∑ v ∈ e, z v) ≤ (∑ v ∈ e, α v)-m := by
    unfold u at ht
    exact_mod_cast ht
  have := hs e hE
  omega

private lemma many_covers (hu : C.incidenceMatrix.IsTotallyUnimodular)
    (hE : C.edges.Nonempty) (m : ℕ) (α : V → ℕ) (hs : ∀ e ∈ C.edges, m ≤ ∑ v ∈ e, α v) :
    let B := C.blocker hE
    ∃ y : Finset V → ℕ, (∀ v, ∑ e ∈ B.edges.filter (fun e => v ∈ e), y e ≤ α v) ∧
      (∑ e ∈ B.edges, y e) = m := by
  intro B
  induction m generalizing α with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨z,hz,hz'⟩ := first_layer hu m α hs
    let S := univ.filter fun v => 0 < z v
    have hcov : C.IsVertexCover S := by
      intro e he
      by_contra h
      have hzero : ∑ v ∈ e, z v = 0 := by
        apply sum_eq_zero
        intro v hv
        by_contra hn
        exact h ⟨v,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩,hv⟩⟩
      have := (hz' e he).1
      omega
    obtain ⟨F,hf,hsub⟩ := C.exists_minVertexCover_subset hcov
    have hf' : F ∈ B.edges := mem_filter.mpr ⟨mem_univ _,hf⟩
    let β := fun v => α v-z v
    have hs' (e : Finset V) (he : e ∈ C.edges) : m ≤ ∑ v ∈ e, β v := by
      have ht : (∑ v ∈ e, β v) + (∑ v ∈ e, z v) = ∑ v ∈ e, α v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun v _ => Nat.sub_add_cancel (hz v))
      have := (hz' e he).2
      omega
    obtain ⟨y,hy,hopt⟩ := ih β hs'
    let y' := fun e => y e + if e = F then 1 else 0
    have hy' (R : Finset (Finset V)) :
        (∑ e ∈ R, y' e) = (∑ e ∈ R, y e) + if F ∈ R then 1 else 0 := by
      unfold y'
      rw [sum_add_distrib,sum_ite_eq' R F (fun _ => 1)]
    refine ⟨y',?_,by rw [hy',hopt,ite_eq_left hf']⟩
    intro v
    rw [hy']
    apply (Nat.add_le_add_right (hy v) _).trans
    by_cases hv : v ∈ F
    · have hp : 0 < z v := (mem_filter.mp (hsub hv)).2
      rw [ite_eq_left (mem_filter.mpr ⟨hf',hv⟩)]
      unfold β
      have := hz v
      omega
    simp only [mem_filter,hf',true_and,hv,ite_false,Nat.add_zero]
    exact Nat.sub_le _ _

private lemma blocker_flow (hu : C.incidenceMatrix.IsTotallyUnimodular)
    (hE : C.edges.Nonempty) : (C.blocker hE).HasMFMC := by
  intro α
  obtain ⟨e,he,hmin⟩ := C.edges.exists_min_image (fun e => ∑ v ∈ e, α v) hE
  obtain ⟨y,hy,hopt⟩ := many_covers hu hE (∑ v ∈ e, α v) α hmin
  refine ⟨fun v => if v ∈ e then 1 else 0,y,?_,hy,?_⟩
  · intro X hX
    have hh : (X ∩ e).Nonempty := (mem_filter.mp hX).2.1 e he
    rw [sum_boole,filter_mem_eq_inter]
    exact card_pos.mpr hh
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] using hopt.symm

theorem prove_claim_17 : Audit.A3529.claim_17 := by
  intro V _ _ K _ C hE ht
  have hu := tu_of_minors ht
  exact ⟨Clutter.HasMFMC.isNormallyTorsionFree K (incidence_flow hu),
    Clutter.HasMFMC.isNormallyTorsionFree K (blocker_flow hu hE)⟩

end Sub.S10195
