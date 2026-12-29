import Mathlib
import Audit.A3490

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11011

open Audit.A3490 Finset
open scoped BigOperators Classical
abbrev BcV (n : ℕ) := Fin n → ZMod 3
theorem bcPick {N : ℕ} (Δ : Finset (BcV N)) (G : Finset (BcV N × BcV N))
    (D : Finset (BcV N)) (hG : G ⊆ Δ ×ˢ Δ) (P : Finset (BcV N × BcV N)) (hP : P ⊆ D ×ˢ D)
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r) (hp : P.Nonempty)
    (h : t * G.card ≤ P.card * r)
    (hd : ∀ v ∈ P, r ≤ ((sliceG Δ G v.1 ∩ sliceG Δ G v.2).card:ℝ)) :
    ∃ x ∈ D, ∃ a ∈ sliceG Δ G x, ∃ Y ⊆ D, t ≤ (Y.card:ℝ) ∧
      ∀ y ∈ Y, a ∈ sliceG Δ G y ∧ (x,y) ∈ P := by
  let R (g v : BcV N × BcV N) := g.1 - g.2 = v.1 ∧ g.1 ∈ sliceG Δ G v.2
  let L (g : BcV N × BcV N) := P.filter (R g)
  have hall : (P.card:ℝ) * r ≤ ∑ g ∈ G, ((L g).card:ℝ) := by
    have bound (v : BcV N × BcV N) (hv : v ∈ P) :
        r ≤ ∑ g ∈ G, if R g v then (1:ℝ) else 0 := by
      rw [sum_boole]
      refine (hd v hv).trans (Nat.cast_le.mpr ?_)
      have hsub : sliceG Δ G v.1 ∩ sliceG Δ G v.2 ⊆
          (G.filter fun g => R g v).image Prod.fst := by
        intro a ha
        obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
        obtain ⟨b,_,hab,he⟩ := (mem_filter.mp h₁).2
        exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨hab,he,h₂⟩,rfl⟩
      exact (card_le_card hsub).trans card_image_le
    have hsum := sum_le_sum bound
    rw [sum_const,nsmul_eq_mul,sum_comm] at hsum
    simpa only [sum_boole,L] using hsum
  have hn : G.Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hall
    exact (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) hr).not_ge hall
  have hh : (∑ _g ∈ G, t) ≤ ∑ g ∈ G, ((L g).card:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact h.trans hall
  obtain ⟨g,hg,hbig⟩ := exists_le_of_sum_le hn hh
  have hv (v) (h : v ∈ L g) : v ∈ P ∧ g.1 - g.2 = v.1 ∧ g.1 ∈ sliceG Δ G v.2 :=
    mem_filter.mp h
  have hy : ((L g).image Prod.snd).card = (L g).card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    exact Prod.ext ((hv a ha).2.1.symm.trans (hv b hb).2.1) he
  obtain ⟨v,hv'⟩ := card_pos.mp (Nat.cast_pos.mp (ht.trans_le hbig))
  have hx : g.1 - g.2 ∈ D := (hv v hv').2.1.symm ▸ (mem_product.mp (hP (hv v hv').1)).1
  obtain ⟨ha,hb⟩ := mem_product.mp (hG hg)
  refine ⟨_,hx,g.1,mem_filter.mpr ⟨ha,g.2,hb,hg,rfl⟩,(L g).image Prod.snd,?_,?_,?_⟩
  · intro y hy'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy'
    exact (mem_product.mp (hP (hv w hw).1)).2
  · rwa [hy]
  · intro y hy'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy'
    obtain ⟨hw',he,hmem⟩ := hv w hw
    exact ⟨hmem,by rwa [he]⟩

theorem bcPairs {α β : Type} [DecidableEq β] (Y : Finset α) (X : Finset β)
    (S : α → Finset β) (r M δ : ℝ) (hr : 0 < r) (hm : 0 < M) (he : 0 < δ)
    (hX : (X.card:ℝ) ≤ M) (hb : 2*δ*M^2 ≤ r^2)
    (hd : ∀ y ∈ Y, r ≤ ((X ∩ S y).card:ℝ)) :
    δ * (Y.card:ℝ)^2 ≤ (((Y ×ˢ Y).filter
      (fun p => δ*M ≤ ((S p.1 ∩ S p.2).card:ℝ))).card:ℝ) := by
  let f (y : α) (x : β) : ℝ := if x ∈ S y then 1 else 0
  let g (x : β) : ℝ := ∑ y ∈ Y, f y x
  let w (p : α × α) : ℝ := ((X ∩ (S p.1 ∩ S p.2)).card : ℝ)
  let P (p : α × α) := δ*M ≤ ((S p.1 ∩ S p.2).card:ℝ)
  have mass : Y.card * r ≤ ∑ x ∈ X, g x := by
    unfold g
    rw [sum_comm]
    simpa only [sum_const, nsmul_eq_mul] using
      (show ∑ _ ∈ Y, r ≤ ∑ y ∈ Y, ∑ x ∈ X, f y x by
        refine sum_le_sum fun y hy => ?_
        unfold f
        rw [sum_boole, filter_mem_eq_inter]
        exact hd y hy)
  have energy : ∑ x ∈ X, g x ^ 2 = ∑ p ∈ Y ×ˢ Y, w p := by
    unfold g
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have prod (x : β) : f y x * f z x = if x ∈ S y ∩ S z then 1 else 0 := by
      unfold f
      by_cases h : x ∈ S y <;> simp [h]
    simp_rw [prod]
    rw [sum_boole, filter_mem_eq_inter]
  have cs := sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, energy] at cs
  have upper : ∑ p ∈ Y ×ˢ Y, w p ≤ (Y.card : ℝ)^2 * (δ*M) +
      (((Y ×ˢ Y).filter P).card:ℝ) * M := calc
    _ ≤ ∑ p ∈ Y ×ˢ Y, (δ*M + if P p then M else 0) := by
      refine sum_le_sum fun p _ => ?_
      unfold w
      by_cases hp : P p
      · rw [ite_eq_left hp]
        exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
          (hX.trans (le_add_of_nonneg_left (by positivity)))
      · rw [ite_eq_right hp, add_zero]
        exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (le_of_not_ge hp)
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_product,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, sq]
  have hw : 0 ≤ ∑ p ∈ Y ×ˢ Y, w p := by unfold w; positivity
  have lower : (Y.card:ℝ)^2 * (2*δ*M^2) ≤ M * ((Y.card : ℝ)^2 * (δ*M) +
      (((Y ×ˢ Y).filter P).card:ℝ) * M) := calc
    _ ≤ (Y.card:ℝ)^2 * r^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (Y.card * r)^2 := (mul_pow _ _ _).symm
    _ ≤ (∑ x ∈ X, g x)^2 := pow_le_pow_left₀ (by positivity) mass 2
    _ ≤ _ := cs.trans (mul_le_mul hX upper hw hm.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M^2)
  change δ * (Y.card:ℝ)^2 * M^2 ≤ (((Y ×ˢ Y).filter P).card:ℝ) * M^2
  linarith only [lower]

theorem bcPush {N : ℕ} (Δ : Finset (BcV N)) (G : Finset (BcV N × BcV N))
    (a : BcV N) (Y : Finset (BcV N)) (hy : ∀ y ∈ Y, a ∈ sliceG Δ G y)
    (δ M : ℝ) (hd : δ * (Y.card:ℝ)^2 ≤ (((Y ×ˢ Y).filter
      (fun p => δ*M ≤ ((sliceG Δ G p.1 ∩ sliceG Δ G p.2).card:ℝ))).card:ℝ)) :
    ∃ B : Finset (BcV N), ∃ H : Finset (BcV N × BcV N), B ⊆ Δ ∧ B.card = Y.card ∧
      H ⊆ B ×ˢ B ∧ δ * (B.card:ℝ)^2 ≤ H.card ∧
      ∀ q ∈ H, δ*M ≤ (diffReps Δ (q.1-q.2):ℝ) := by
  have mem {z x : BcV N} (h : z ∈ sliceG Δ G x) : z - x ∈ Δ := by
    obtain ⟨b,hb,_,rfl⟩ := (mem_filter.mp h).2
    simpa
  let f := fun x : BcV N => a-x
  have hf : Function.Injective f := sub_right_injective
  let g := fun p : BcV N × BcV N => (f p.1, f p.2)
  have hg : Function.Injective g := fun _ _ h =>
    Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  let P := (Y ×ˢ Y).filter (fun p => δ*M ≤ ((sliceG Δ G p.1 ∩ sliceG Δ G p.2).card:ℝ))
  refine ⟨Y.image f,P.image g,?_,card_image_of_injective _ hf,?_,?_,?_⟩
  · intro b hb
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hb
    exact mem (hy y hy')
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_image_of_mem _ x,mem_image_of_mem _ y⟩
  · rw [card_image_of_injective _ hf,card_image_of_injective _ hg]
    exact hd
  · intro q hq
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hq
    refine le_trans (mem_filter.mp hp).2 (Nat.cast_le.mpr ?_)
    apply card_le_card_of_injOn (fun z => (z-x,z-y))
    · intro z hz
      obtain ⟨hx,hy'⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem hx,mem hy'⟩,
        show z-x-(z-y)=a-x-(a-y) by abel⟩
    · exact fun _ _ _ _ h => sub_left_injective (congrArg Prod.fst h)

theorem bcSlice {N : ℕ} (Δ : Finset (BcV N)) (G : Finset (BcV N × BcV N)) (x : BcV N) :
    (sliceG Δ G x).card ≤ repCountG G x := by
  apply card_le_card_of_injOn (fun a => (a,a-x))
  · intro a ha
    obtain ⟨b,_,hab,rfl⟩ := (mem_filter.mp ha).2
    simpa using (mem_filter.mpr ⟨hab,show (a,b).1-(a,b).2=a-b from rfl⟩ :
        (a,b) ∈ G.filter (fun p => p.1-p.2=a-b))
  · exact fun _ _ _ _ h => congrArg Prod.fst h

-- [NOTE] L871-L886, L899-L903: participation is in the first position. Only inclusion, the two upper size bounds and comity are used.
-- [REPAIR] L905-L912: the unit dyadic threshold in the definition corresponds to c_int = 1. We allow all positive fixed comparison constants.
-- [REPAIR] L988-L993 have no height restriction. claim_23 adopts α ≥ 0 from the construction L884-L886. We prove the unrestricted result first, including negative heights and μ=0.
-- [NOTE] N≥1 is the positive dimension used with real powers. The positive fixed constants allow the printed unit choices for size, participation, octuple and dyadic thresholds.
theorem bcAnyHeight (p : AddStructParams) (c i : ℝ) (hc : 0 < c) (hi : 0 < i) -- STRONGER form of Lemma 6.7
    (μ α : ℝ) {N : ℕ} (hn : 1 ≤ N) (Δ : Finset (BcV N)) -- No sign guard on either real variable
    (G : Finset (BcV N × BcV N)) (D : Finset (BcV N)) -- NOTE: BcV N = Fin N → ZMod 3
    (hg : IsAdditiveStructure p α μ Δ G D) (hco : HasComity c i α μ μ Δ G D) :
    let u := c*i/p.C_G
    let v := i^2/(2*p.C_rep^2)
    ∃ B : Finset (BcV N), ∃ H : Finset (BcV N × BcV N), B ⊆ Δ ∧
      u * (N:ℝ)^(3-α-3*μ) ≤ B.card ∧ H ⊆ B ×ˢ B ∧
      v * (N:ℝ)^(-(2*μ)) * (B.card:ℝ)^2 ≤ H.card ∧
      ∀ q ∈ H, v*p.C_rep*(N:ℝ)^(1+α-2*μ) ≤ (diffReps Δ (q.1-q.2):ℝ) := by
  have hp := p.hC_G
  have hM := p.hC_rep
  let u := c*i/p.C_G
  let v := i^2/(2*p.C_rep^2)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  dsimp only
  obtain ⟨_,hs,_,hrep,_,hgc,_⟩ := hg
  obtain ⟨β,hβ,hp'⟩ := hco
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : 0 < (N:ℝ) := by linarith
  let s (x : BcV N) := sliceG Δ G x
  let P := (D ×ˢ D).filter fun q =>
    i * (N:ℝ)^β ≤ ((s q.1 ∩ s q.2).card:ℝ) ∧
    ((s q.1 ∩ s q.2).card:ℝ) < 2*i*(N:ℝ)^β
  let t := u*(N:ℝ)^(3-α-3*μ)
  have ht : 0 < t := by unfold t; positivity
  have hP : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hp'
  have count : t*G.card ≤ P.card*(i*(N:ℝ)^β) := by
    calc
      _ ≤ t * (p.C_G*(N:ℝ)^(6-α-μ)) := by gcongr
      _ = (c*(N:ℝ)^(9-2*α-β-4*μ))*(i*(N:ℝ)^β) := by
        unfold t u
        rw [mul_mul_mul_comm,mul_mul_mul_comm c,← Real.rpow_add hn',← Real.rpow_add hn',
          show 3-α-3*μ+(6-α-μ) = 9-2*α-β-4*μ+β by ring]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hp' (by positivity)
  obtain ⟨x,hx,a,ha,Y,_,hy,hy'⟩ := bcPick Δ G D hs P (filter_subset _ _) t _
    ht (by positivity) (card_pos.mp (Nat.cast_pos.mp hP)) count
    (fun _ h => (mem_filter.mp h).2.1)
  let M := p.C_rep*(N:ℝ)^(1+α)
  let r := i*(N:ℝ)^(1+α-μ)
  let δ := v*(N:ℝ)^(-(2*μ))
  have hm : 0 < M := by unfold M; positivity
  have hr : 0 < r := by unfold r; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hbound : 2*δ*M^2 ≤ r^2 := by
    unfold M r δ v
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ)),
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ))]
    push_cast
    rw [← mul_assoc 2, mul_mul_mul_comm, ← Real.rpow_add hn',
      show -(2*μ)+(1+α)*2 = (1+α-μ)*2 by ring]
    exact le_of_eq (by field_simp)
  have pairs := bcPairs Y (s x) s r M δ hr hm hδ
    ((Nat.cast_le.mpr (bcSlice Δ G x)).trans (hrep x hx).2) hbound (by
      intro y h
      have hle : r ≤ i*(N:ℝ)^β := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 hβ.le) hi.le
      exact hle.trans (mem_filter.mp (hy' y h).2).2.1)
  obtain ⟨B,H,hB,he,hH,hsize,hgood⟩ := bcPush Δ G a Y (fun y h => (hy' y h).1) δ M pairs
  refine ⟨B,H,hB,he.symm ▸ hy,hH,hsize,?_⟩
  intro q hq
  have e : δ*M = v*p.C_rep*(N:ℝ)^(1+α-2*μ) := by
    unfold δ M
    rw [mul_mul_mul_comm,← Real.rpow_add hn',show -(2*μ)+(1+α)=1+α-2*μ by ring]
  exact e ▸ hgood q hq

theorem prove_claim_23 : claim_23 := by
  intro p c i hc hi
  have hp := p.hC_G
  have hM := p.hC_rep
  let u := c*i/p.C_G
  let v := i^2/(2*p.C_rep^2)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  refine ⟨3,2,2,by norm_num,by norm_num,by norm_num,?_⟩
  intro μ _
  refine ⟨u,v,v*p.C_rep,hu,hv,by positivity,?_⟩
  intro N hn α _ Δ G D hg hco
  exact bcAnyHeight p c i hc hi μ α hn Δ G D hg hco

end Sub.S11011
