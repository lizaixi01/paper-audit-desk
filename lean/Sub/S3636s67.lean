import Mathlib
import Audit.A3636
import Audit.A3636s67

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s67

open Audit.A3636 Audit.A3636s67 Finset
variable {m n : ℕ}

private theorem orient {V : Type} [Fintype V] (A : SgM V)
    (R L : V → V → Prop) [DecidableRel R] [DecidableRel L]
    (he : ∀ x y, A x y = -1 ↔ R x y) (hs : ∀ x y, R x y ↔ R y x)
    (hl : ∀ x y, R x y → (L x y ↔ ¬ L y x)) :
    sgNegEdges A = (((univ : Finset (V × V)).filter (fun p => L p.1 p.2 ∧ R p.1 p.2)).card : ℝ) := by
  let f (x y : V) : ℝ := if L x y ∧ R x y then 1 else 0
  have mask (x y : V) : (if A x y = -1 then (1:ℝ) else 0) = f x y + f y x := by
    by_cases h : R x y
    · have h' := (hs x y).mp h
      by_cases e : L y x
      · simp [f,h,h',he,e,hl x y h]
      · simp [f,h,h',he,e,hl x y h]
    · have h' := mt (hs x y).mpr h
      simp [f,h,h',he]
  have same : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := sum_comm
  have c : (∑ x, ∑ y, f x y) =
      (((univ : Finset (V × V)).filter (fun p => L p.1 p.2 ∧ R p.1 p.2)).card : ℝ) := by
    rw [← Fintype.sum_prod_type' f]
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [sgNegEdges, mask, sum_add_distrib]
  rw [same,c]
  ring

private theorem pathCount (A : SgM (Fin m)) (f : ℕ → Bool)
    (he : ∀ x y, A x y = -1 ↔ pathNeg m f x y) :
    sgNegEdges A = (pathNegCount m f : ℝ) := by
  rw [orient A (pathNeg m f) (fun x y => x.val < y.val) he
    (by intro i j; simp [pathNeg,pathAdj,or_comm,min_comm])
    (by rintro i j ⟨h,_⟩; unfold pathAdj at h; omega)]
  unfold pathNegCount
  congr 1
  refine card_bij (fun p _ => p.1.val) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    change (i,j) ∈ _ at h
    have hv : i.val < j.val ∧ pathNeg m f i j := (mem_filter.mp h).2
    have hi := hv.1
    have hj := j.isLt
    have hi' : i.val < m-1 := by omega
    exact mem_filter.mpr ⟨mem_range.mpr hi', by simpa [min_eq_left hv.1.le] using hv.2.2⟩
  · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
    have h₁ : i.val < j.val ∧ pathNeg m f i j := (mem_filter.mp hi).2
    have h₂ : k.val < l.val ∧ pathNeg m f k l := (mem_filter.mp hk).2
    change i.val = k.val at h
    unfold pathNeg pathAdj at h₁ h₂
    apply Prod.ext (Fin.ext h)
    exact (show j = l from Fin.ext (by omega))
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    rw [mem_range] at h₁
    refine ⟨(⟨k,by omega⟩,⟨k+1,by omega⟩),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact ⟨Nat.lt_succ_self k,Or.inl rfl,by simpa using h₂⟩

private theorem gridCount (A : SgM (Fin m)) (B : SgM (Fin n)) (f g : ℕ → Bool)
    (ha : ∀ x y, A x y = -1 ↔ pathNeg m f x y)
    (hb : ∀ x y, B x y = -1 ↔ pathNeg n g x y) :
    sgNegEdges (sgCartesian A B) = (gridNegEdgeCount m n f g : ℝ) := by
  refine orient (sgCartesian A B) (gridNeg m n f g) gridBefore ?_ ?_ ?_
  · rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k
    · subst k
      simp only [sgCartesian, Matrix.of_apply, if_true,hb,gridNeg]
      simp [pathNeg,pathAdj]
    · by_cases hj : j = l
      · subst l
        simp [sgCartesian, hi,ha,gridNeg]
      · norm_num [sgCartesian,hi,hj,gridNeg]
  · rintro ⟨i,j⟩ ⟨k,l⟩
    have symmP {d : ℕ} (a : ℕ → Bool) (u v : Fin d) : pathNeg d a u v ↔ pathNeg d a v u := by
      simp [pathNeg,pathAdj,or_comm,min_comm]
    exact or_congr (and_congr eq_comm (symmP f i k)) (and_congr eq_comm (symmP g j l))
  · rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [gridNeg,pathNeg,pathAdj,gridBefore]
    intro h
    omega


private noncomputable def signed (m : ℕ) (f : ℕ → Bool) : SgM (Fin m) :=
  Matrix.of fun i j => if pathAdj m i j then (if isNeg (f (min i.val j.val)) then -1 else 1) else 0

private theorem negSigned (f : ℕ → Bool) (i j : Fin m) :
    signed m f i j = -1 ↔ pathNeg m f i j := by
  simp only [signed,Matrix.of_apply,pathNeg]
  split_ifs <;> norm_num [*]

private theorem valid {r : ℕ} {f : ℕ → Bool} (hm : 1 ≤ m) (hr : r ≤ m-1)
    (hf : pathNegCount m f = r) : sgPath (signed m f) r := by
  refine ⟨hm,hr,⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩,?_,fun i j => ?_⟩
  · simp [signed,pathAdj]
  · simp [signed,pathAdj,min_comm,or_comm]
  · simp only [signed,Matrix.of_apply,sgEntry,sgSign]
    split_ifs <;> simp
  · rw [pathCount _ f (negSigned f), hf]
  · simp only [signed,Matrix.of_apply,pathAdj,sgNext]
    split_ifs <;> first | omega | norm_num


private noncomputable def flags (A : SgM (Fin m)) (k : ℕ) : Bool :=
  if h : k+1 < m then decide (A ⟨k,by omega⟩ ⟨k+1,h⟩ = -1) else false

private theorem lower (A : SgM (Fin m)) (i j : Fin m) (h : i.val + 1 = j.val) :
    A i j = -1 ↔ isNeg (flags A (min i.val j.val)) := by
  have h₁ : i.val + 1 < m := h.symm ▸ j.isLt
  have h₂ : (⟨i.val+1,h₁⟩ : Fin m) = j := Fin.ext h
  simp [min_eq_left (show i.val ≤ j.val by omega),isNeg,flags,h₁,h₂]

private theorem readPath {r : ℕ} {A : SgM (Fin m)} (ha : sgPath A r) (i j : Fin m) :
    A i j = -1 ↔ pathNeg m (flags A) i j := by
  by_cases h : i.val+1 = j.val
  · rw [lower A _ _ h]
    simp [pathNeg,pathAdj,h]
  by_cases h' : j.val+1 = i.val
  · rw [ha.2.2.1.2.1 i j,lower A _ _ h',min_comm]
    simp [pathNeg,pathAdj,h']
  have he := ha.2.2.2.2 i j
  simp [sgNext,h,h'] at he
  norm_num [pathNeg,pathAdj,h,h',he]

private theorem exactCount {r : ℕ} {A : SgM (Fin m)} (ha : sgPath A r) :
    pathNegCount m (flags A) = r := by
  have h := ha.2.2.2.1
  rw [pathCount _ _ (readPath ha)] at h
  exact_mod_cast h

theorem solution : Audit.A3636.claim_67 ↔ Audit.A3636s67.claim_1 := by
  constructor
  · intro h m n r s f g hm hn hr hs hf hg
    have he := h m n r s _ _ (valid hm hr hf) (valid hn hs hg)
    rw [gridCount _ _ f g (negSigned f) (negSigned g)] at he
    exact_mod_cast he
  · intro h m n r s A B ha hb
    rw [gridCount _ _ _ _ (readPath ha) (readPath hb)]
    exact_mod_cast h m n r s _ _ ha.1 hb.1 ha.2.1 hb.2.1 (exactCount ha) (exactCount hb)

end Sub.S3636s67
