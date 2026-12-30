import Mathlib
import Audit.A2694
import Audit.A2694s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2694s16

open Audit.A2694 Audit.A2694s16
private abbrev coord (n s : ℕ) : KNode n s ≃ (Fin n → Fin (2*s)) :=
  Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv

private theorem diff_coord {s : ℕ} (u v : Digit s) :
    ((u.1 ≠ v.1 ∧ u.2 = v.2) ↔
      (finProdFinEquiv u).val + s = (finProdFinEquiv v).val ∨
      (finProdFinEquiv v).val + s = (finProdFinEquiv u).val) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  have aa : a.val = 0 ∨ a.val = 1 := by omega
  have cc : c.val = 0 ∨ c.val = 1 := by omega
  simp only [finProdFinEquiv_apply_val, Fin.ext_iff]
  rcases aa with ha|ha <;> rcases cc with hc|hc <;>
    simp only [ha,hc,mul_zero,mul_one] <;> omega

private theorem adj_iff {n s : ℕ} (x y : KNode n s) :
    kEdge x y ↔ kellerAdj n s (coord n s x) (coord n s y) := by
  have ne (i : Fin n) : x i ≠ y i ↔ coord n s x i ≠ coord n s y i :=
    not_congr (finProdFinEquiv.apply_eq_iff_eq.symm)
  constructor
  · rintro ⟨⟨i,hi⟩,j,k,hjk,hj,hk⟩
    exact ⟨⟨i,(diff_coord (x i) (y i)).mp hi⟩,j,k,hjk,(ne j).mp hj,(ne k).mp hk⟩
  · rintro ⟨⟨i,hi⟩,j,k,hjk,hj,hk⟩
    exact ⟨⟨i,(diff_coord (x i) (y i)).mpr hi⟩,j,k,hjk,(ne j).mpr hj,(ne k).mpr hk⟩

private theorem full_iff (n s : ℕ) :
    kFull n s ↔ hasClique (kellerGraph n s) (2^n) := by
  let e := coord n s
  constructor
  · rintro ⟨K,hK,sz⟩
    refine ⟨K.map e.toEmbedding,(Finset.card_map _).trans sz,?_⟩
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    have hab : a ≠ b := fun z => hxy (congrArg e z)
    exact (adj_iff a b).mp (hK a ha b hb hab)
  · rintro ⟨C,sz,hC⟩
    refine ⟨C.map e.symm.toEmbedding, ?_,(Finset.card_map _).trans sz⟩
    intro x hx y hy hxy
    have mem (a : KNode n s) (ha : a ∈ C.map e.symm.toEmbedding) : e a ∈ C := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      exact (e.apply_symm_apply b).symm ▸ hb
    exact (adj_iff x y).mpr (hC _ (mem x hx) _ (mem y hy) (e.injective.ne hxy))

private theorem cover_iff {d : ℕ} (T : Set (VecR d)) :
    tiles T ↔ isCubeTiling d T := by
  constructor
  · intro ht
    constructor
    · intro x hx y hy hxy
      apply Set.disjoint_iff_inter_eq_empty.mp
      apply Set.disjoint_left.mpr
      intro p hp hq
      exact hxy ((ht p).unique ⟨hx,hp⟩ ⟨hy,hq⟩)
    · intro p
      exact (ht p).exists
  · rintro ⟨hd,hc⟩ p
    obtain ⟨x,hx,hp⟩ := hc p
    refine ⟨x,⟨hx,hp⟩,?_⟩
    rintro y ⟨hy,hq⟩
    by_contra ne
    exact (Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr (hd y hy x hx ne))) hq hp

private theorem free_iff {d : ℕ} (T : Set (VecR d)) :
    (tiles T ∧ freeT T) ↔ (isCubeTiling d T ∧ isFaceshareFree d T) := by
  constructor
  · rintro ⟨ht,hf⟩
    refine ⟨(cover_iff T).mp ht,?_⟩
    rintro x hx y hy _ ⟨_,h⟩
    exact hf x hx y hy h.exists
  · rintro ⟨ht,hf⟩
    refine ⟨(cover_iff T).mpr ht,?_⟩
    rintro x hx y hy ⟨i,hi,he⟩
    have ne : x ≠ y := by
      rintro rfl
      simp at hi
    apply hf x hx y hy ne
    refine ⟨ht.1 x hx y hy ne,i,⟨hi,he⟩,?_⟩
    rintro j ⟨hj,_⟩
    by_contra hji
    simp [he j hji] at hj


private theorem discrete_iff {d : ℕ} (s : ℕ) (T : Set (VecR d)) :
    sDiscrete s T ↔ isSDiscrete d s T := by
  constructor
  · intro h i
    obtain ⟨A,hA,hu⟩ := h i
    refine ⟨A,hA,?_⟩
    intro t ht
    obtain ⟨a,ha,z,hz⟩ := hu t ht
    exact ⟨a,ha,z,by rw [hz,add_sub_cancel_left]⟩
  · intro h i
    obtain ⟨A,hA,hu⟩ := h i
    refine ⟨A,hA,?_⟩
    intro t ht
    obtain ⟨a,ha,z,hz⟩ := hu t ht
    exact ⟨a,ha,z,by rw [← hz,add_sub_cancel]⟩

theorem solution : Audit.A2694.claim_16 ↔ Audit.A2694s16.claim_1 := by
  unfold Audit.A2694.claim_16 Audit.A2694s16.claim_1
  refine forall_congr' fun d => forall_congr' fun s => imp_congr_right fun _ =>
    imp_congr_right fun _ => iff_congr (full_iff d s) (exists_congr fun T => ?_)
  constructor
  · rintro ⟨⟨ht,hp,hf⟩,hd⟩
    obtain ⟨ht',hf'⟩ := (free_iff T).mp ⟨ht,hf⟩
    exact ⟨ht',hf',(discrete_iff s T).mp hd,hp⟩
  · rintro ⟨ht,hf,hd,hp⟩
    obtain ⟨ht',hf'⟩ := (free_iff T).mpr ⟨ht,hf⟩
    exact ⟨⟨ht',hp,hf'⟩,(discrete_iff s T).mpr hd⟩

end Sub.S2694s16
