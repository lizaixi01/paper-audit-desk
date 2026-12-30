import Mathlib
import Audit.A10338
import Audit.A10338s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10338s3

open Audit.A10338 Audit.A10338s3 Finset

private theorem deg3 {n k d : ℕ} (f : SliceN n k → ℝ) :
    sliceDegree f d ↔ hasDegree n k f d := by
  constructor
  · rintro ⟨⟨P,hP,hf⟩,hl⟩
    exact ⟨⟨P,hf,hP⟩,fun Q hQ => hl ⟨Q,rfl,hQ⟩⟩
  · rintro ⟨⟨P,hf,hP⟩,hl⟩
    refine ⟨⟨P,hP,hf⟩,?_⟩
    rintro i ⟨Q,hQ,hfQ⟩
    exact (hl Q hfQ).trans_eq hQ

private def atom3 {n : ℕ} (x : Fin n → ℝ) (t : Fin n × Bool) : ℝ :=
  if t.2 then x t.1 else 1 - x t.1

private theorem expand3 {n : ℕ} (x : Fin n → ℝ) (c : Fin n × Bool → ℕ) :
    (∏ t, atom3 x t ^ c t) =
    evalMon n (fun i => c (i,true)) (fun i => c (i,false)) x := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, atom3, evalMon, Bool.false_eq_true, ↓reduceIte]

private theorem count3 {n d : ℕ} (L : Factors n d) :
    ∃ a b : Fin n → ℕ, (∑ i, (a i + b i)) = d ∧
      ∀ k (x : SliceN n k), evalMon n a b x.val = monomialValue L x := by
  let c := fun t => (univ.filter fun j => L j = t).card
  have hc : ∑ t, c t = d := by
    simpa [c] using Finset.sum_fiberwise univ L (fun _ => (1 : ℕ))
  refine ⟨fun i => c (i,true),fun i => c (i,false),?_,?_⟩
  · simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using hc
  · intro k x
    rw [← expand3]
    change _ = ∏ j, atom3 x.val (L j)
    rw [← Finset.prod_fiberwise univ L (fun j => atom3 x.val (L j))]
    apply prod_congr rfl
    intro t _
    change atom3 x.val t ^ (univ.filter (fun j => L j = t)).card = _
    rw [← Finset.prod_const]
    apply prod_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]

private theorem list3 {n d : ℕ} (a b : Fin n → ℕ) (h : (∑ i, (a i + b i)) = d) :
    ∃ L : Factors n d, ∀ k (x : SliceN n k), monomialValue L x = evalMon n a b x.val := by
  let c : Fin n × Bool → ℕ := fun t => if t.2 then a t.1 else b t.1
  have hc : ∑ t, c t = d := by
    simpa only [Fintype.sum_prod_type,Fintype.sum_bool,c,Bool.false_eq_true,↓reduceIte] using h
  have eq : Fintype.card (Fin d) = Fintype.card (Σ t, Fin (c t)) := by
    simp only [Fintype.card_fin,Fintype.card_sigma,hc]
  let e := Fintype.equivOfCardEq eq
  refine ⟨fun i => (e i).1,?_⟩
  intro k x
  have hm := Equiv.prod_comp e (fun j => atom3 x.val j.1)
  rw [Fintype.prod_sigma] at hm
  simp only [prod_const,card_univ,Fintype.card_fin] at hm
  exact hm.trans (expand3 x.val c)

private theorem value3 {n k d : ℕ} (L : Factors n d) (x : SliceN n k) :
    monomialValue L x ≠ 0 → monomialValue L x = 1 := by
  intro h
  unfold monomialValue at *
  apply prod_eq_one
  intro i hi
  have hi0 : (if (L i).2 then x.val (L i).1 else 1 - x.val (L i).1) ≠ 0 :=
    fun hz => h (prod_eq_zero hi hz)
  rcases x.2.1 (L i).1 with hx | hx <;> split_ifs at * <;> simp_all

theorem solution : Audit.A10338.claim_3 ↔ Audit.A10338s3.claim_1 := by
  classical
  constructor
  · intro h n k d f hd
    obtain ⟨pos,bit⟩ := h n k d f ((deg3 f).mpr hd)
    constructor
    · intro hnn
      obtain ⟨b,hb,hf⟩ := pos hnn
      let r := Fintype.card (Factors n d)
      let e : Fin r ≃ Factors n d := (Fintype.equivFin _).symm
      choose a w ha hw using fun j => count3 (e j)
      refine ⟨r,fun j => b (e j),a,w,fun j => hb (e j),ha,?_⟩
      intro x
      refine (hf x).trans ?_
      rw [← Equiv.sum_comp e]
      exact sum_congr rfl fun j _ => congrArg (b (e j) * ·) (hw j k x).symm
    · intro hb
      obtain ⟨T,ht,sep⟩ := bit hb
      let r := Fintype.card T
      let e : Fin r ≃ T := (Fintype.equivFin _).symm
      choose a w ha hw using fun j => count3 (e j).val
      refine ⟨r,a,w,ha,?_,?_⟩
      · intro x
        have hs : (∑ t ∈ T, monomialValue t x) =
            ∑ i : Fin r, monomialValue (e i).val x := by
          rw [← Finset.sum_attach T (fun t => monomialValue t x)]
          exact (e.sum_comp (fun t : T => monomialValue t.val x)).symm
        exact (ht x).trans (hs.trans (sum_congr rfl fun j _ => (hw j k x).symm))
      · intro i j hij x
        have hne : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
        rw [hw i k x,hw j k x]
        exact sep _ (e i).property _ (e j).property hne x
  · intro h n k d f hd
    obtain ⟨pos,bit⟩ := h n k d f ((deg3 f).mp hd)
    constructor
    · intro hnn
      obtain ⟨r,c,a,b,hc,hab,hf⟩ := pos hnn
      choose L hL using fun j => list3 (a j) (b j) (hab j)
      refine ⟨fun t => ∑ j ∈ univ.filter (fun j => L j = t), c j,?_,?_⟩
      · exact fun t => sum_nonneg (fun i _ => hc i)
      · intro x
        refine (hf x).trans ?_
        rw [← Finset.sum_fiberwise univ L (fun j => c j * evalMon n (a j) (b j) x.val)]
        apply sum_congr rfl
        intro t _
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        rw [← hL j k x, (mem_filter.mp hj).2]
    · intro hb
      obtain ⟨r,a,b,hab,hf,hsep⟩ := bit hb
      choose L hL using fun j => list3 (a j) (b j) (hab j)
      have sep (i j : Fin r) (hne : i ≠ j) (x : SliceN n k) :
          ¬ (monomialValue (L i) x = 1 ∧ monomialValue (L j) x = 1) := by
        rw [hL i k x,hL j k x]
        exact hsep i j hne x
      refine ⟨univ.image L,?_,?_⟩
      · intro x
        refine (hf x).trans ?_
        symm
        apply sum_image' (fun j => evalMon n (a j) (b j) x.val)
        intro i hi
        have hiSame : i ∈ univ.filter (fun j => L j = L i) := mem_filter.mpr ⟨hi,rfl⟩
        rw [sum_eq_single_of_mem i hiSame]
        · exact hL i k x
        · intro j hj hji
          rw [← hL j k x]
          by_contra hz
          have hj1 := value3 (L j) x hz
          exact sep j i hji x ⟨hj1, by rwa [← (mem_filter.mp hj).2]⟩
      · intro t ht u hu htu x
        obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        obtain ⟨j,_,rfl⟩ := mem_image.mp hu
        exact sep i j (fun h => htu (congrArg L h)) x

end Sub.S10338s3
