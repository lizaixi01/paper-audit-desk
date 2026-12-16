import Audit.A5435
import Audit.A5435s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5466

open Audit.A5435 Audit.A5435s4 Finset
open scoped Classical

noncomputable def e : ℂ ≃ₗ[ℝ] Pt :=
  LinearEquiv.ofFinrankEq _ _ (by rw [Complex.finrank_real_complex]; simp [Pt])

noncomputable def pp (P : Finset ℂ) := P.map e.toEquiv.toEmbedding

theorem memPP (P : Finset ℂ) (z : ℂ) : e z ∈ pp P ↔ z ∈ P :=
  mem_map' _

theorem ppCard (P : Finset ℂ) : (pp P).card = P.card := card_map _

theorem ppOnto (A : Finset Pt) : ∃ P, pp P = A := by
  refine ⟨A.map e.symm.toEquiv.toEmbedding,?_⟩
  ext x
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [memPP]
  simp

theorem quads (P : Finset ℂ) : transQuadCount P = (translationQuads (pp P)).card := by
  let F := fun q : (ℂ × ℂ) × (ℂ × ℂ) => (e q.1.1,e q.1.2,e q.2.1,e q.2.2)
  let G := fun q : Quad => ((e.symm q.1,e.symm q.2.1),(e.symm q.2.2.1,e.symm q.2.2.2))
  unfold transQuadCount translationQuads qsetC
  simp only [product_eq_sprod]
  apply card_bij' (fun q _ => F q) (fun q _ => G q)
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [mem_filter,mem_product] at h
    rcases h with ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,_,hne⟩,hv⟩
    simp only [F,mem_filter,mem_product,memPP,ne_eq,e.injective.eq_iff,← map_sub]
    exact ⟨⟨ha,hb,hc,hd⟩,dist_ne_zero.mp hne,hv⟩
  · rintro ⟨a,b,c,d⟩ h
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    obtain ⟨w,rfl⟩ := e.surjective c
    obtain ⟨z,rfl⟩ := e.surjective d
    simp only [mem_filter,mem_product,memPP,ne_eq,← map_sub,e.injective.eq_iff] at h
    rcases h with ⟨⟨ha,hb,hc,hd⟩,hne,hv⟩
    have dsub : u-v = w-z := by linear_combination -hv
    simp only [G,LinearEquiv.symm_apply_apply,mem_filter,mem_product]
    exact ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,by rw [dist_eq_norm_sub,dist_eq_norm_sub,dsub],
      dist_ne_zero.mpr hne⟩,hv⟩
  · intro a _
    simp [F,G]
  · intro a _
    simp [F,G]

theorem weight (P : Finset ℂ) (b : ℂ) :
    (P.filter fun y => y + b ∈ P).card =
      (pp P ∩ (pp P).image fun x => x + e b).card := by
  apply card_bij (fun y _ => e (y+b))
  · intro y hy
    obtain ⟨h,t⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨(memPP _ _).mpr t,mem_image.mpr ⟨e y,(memPP _ _).mpr h,(map_add e y b).symm⟩⟩
  · exact fun _ _ _ _ h => add_right_cancel (e.injective h)
  · intro x hx
    obtain ⟨h,h'⟩ := mem_inter.mp hx
    obtain ⟨y,t,rfl⟩ := mem_image.mp h'
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [← map_add] at h
    exact ⟨y,mem_filter.mpr ⟨(memPP _ _).mp t,(memPP _ _).mp h⟩,map_add e y b⟩

theorem trans (P : Finset ℂ) (k : ℕ) (hk : 2 ≤ k) :
    (GkTransSet P k).ncard = (translations (pp P) k).card := by
  have h : e '' GkTransSet P k = (translations (pp P) k : Set Pt) := by
    ext z
    obtain ⟨b,rfl⟩ := e.surjective z
    rw [e.injective.mem_set_image]
    change k ≤ (P.filter fun y => y+b ∈ P).card ↔ e b ∈ translations (pp P) k
    unfold translations
    rw [mem_filter,← weight]
    refine ⟨fun a => ⟨?_,a⟩,And.right⟩
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (P.filter fun y => y+b ∈ P).card from by omega)
    obtain ⟨t,u⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨(e y,e (y+b)), mem_product.mpr ⟨(memPP _ _).mpr t,(memPP _ _).mpr u⟩,
      by simp [map_add]⟩
  rw [← Set.ncard_image_of_injective _ e.injective,h,Set.ncard_coe_finset]

theorem solution : Audit.A5435.claim_4 ↔ Audit.A5435s4.claim_1 := by
  constructor
  · rintro ⟨s,C,hC,t⟩
    refine ⟨?_,C+1,by positivity,?_⟩
    · intro A
      obtain ⟨P,rfl⟩ := ppOnto A
      rw [← quads,ppCard]
      exact s P
    · intro A k hk hk'
      obtain ⟨P,rfl⟩ := ppOnto A
      rw [ppCard] at hk'
      rw [← trans P k hk,ppCard]
      have a := t P k hk hk'
      have p : 0 < (P.card:ℝ)^3 / (k:ℝ)^2 := by
        have hp : 0 < P.card := by omega
        have h0 : 0 < k := by omega
        positivity
      rw [mul_div_assoc] at a
      exact a.trans_lt (mul_lt_mul_of_pos_right (by linarith) p)
  · rintro ⟨s,C,hC,t⟩
    refine ⟨fun P => ?_,C,hC,fun P k hk hk' => ?_⟩
    · rw [quads,← ppCard P]
      exact s _
    · have a := t (pp P) k hk (by rwa [ppCard])
      rw [ppCard] at a
      rw [trans P k hk,mul_div_assoc]
      exact a.le

end Sub.S5466
