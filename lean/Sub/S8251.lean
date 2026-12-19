import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8251

open Audit.A3749

open Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {l k s π a b : SpaceFlat q} {x y : SpacePoint q}
  {P : Finset (SpacePoint q)} {L B : Finset (SpaceFlat q)} {M ε : ℝ}

abbrev IsLine (l : SpaceFlat q) := Module.finrank (ZMod q) l.direction = 1

theorem throughTwo (hl : IsLine l) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (h₁ : x ∈ π) (h₂ : y ∈ π) : l ≤ π := by
  have ht : Submodule.span (ZMod q) {x -ᵥ y} = l.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hx hy)
    rw [finrank_span_singleton (vsub_ne_zero.mpr hne),hl]
  have hs : l.direction ≤ π.direction := by
    rw [← ht]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction h₁ h₂)
  intro z hz
  have hh := AffineSubspace.vadd_mem_of_mem_direction
    (hs (AffineSubspace.vsub_mem_direction hz hy)) h₂
  rwa [vsub_vadd] at hh

theorem uniqueCrossing (hl : IsLine l) (hk : IsLine k) (hne : l ≠ k)
    (hx : x ∈ l) (hx' : x ∈ k) (hy : y ∈ l) (hy' : y ∈ k) : x=y := by
  by_contra he
  exact hne (le_antisymm (throughTwo hl hx hy he hx' hy') (throughTwo hk hx' hy' he hx hy))

theorem planeRank (hl : IsLine l) (hs : IsLine s) (hne : l ≠ s) (hm : meetsAffine l s) :
    Module.finrank (ZMod q) (l ⊔ s).direction = 2 := by
  obtain ⟨p,hp,hp'⟩ := hm
  rw [AffineSubspace.direction_sup_eq_sup_direction hp hp']
  have hh := Submodule.finrank_sup_add_finrank_inf_eq l.direction s.direction
  rw [hl,hs] at hh
  by_contra he
  have h₁ : Module.finrank (ZMod q) l.direction =
      Module.finrank (ZMod q) (l.direction ⊔ s.direction : Submodule (ZMod q) (SpacePoint q)) := by
    exact le_antisymm (Submodule.finrank_mono le_sup_left) (hl.symm ▸
      Nat.le_of_lt_succ (lt_of_le_of_ne ((Nat.le_add_right _ _).trans_eq hh) he))
  have h₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left h₁
  have h₃ := Submodule.eq_of_le_of_finrank_eq le_sup_right (hs.trans (hl.symm.trans h₁))
  exact hne ((AffineSubspace.eq_iff_direction_eq_of_mem hp hp').mpr (h₂.trans h₃.symm))

-- Every line contributing a crossing outside s has two points in
-- the plane spanned by l and s.
theorem crossingPlane (hk : IsLine k) (hm : meetsAffine k s)
    (hx : x ∈ l) (hx' : x ∈ k) (ho : x ∉ s) : k ≤ l ⊔ s := by
  obtain ⟨y,hy,hy'⟩ := hm
  have he : x ≠ y := fun e => ho (e.symm ▸ hy')
  exact throughTwo hk hx' hy he ((show l ≤ l ⊔ s from le_sup_left) hx)
    ((show s ≤ l ⊔ s from le_sup_right) hy')

theorem lineSize (hl : IsLine l) (hx : x ∈ l) : Nat.card l = q := by
  have : Nonempty l := ⟨⟨x,hx⟩⟩
  have e : l.direction ≃ l := Equiv.vaddConst (⟨x,hx⟩ : l)
  rw [← Nat.card_congr e,Module.natCard_eq_pow_finrank (K:=ZMod q),
    hl,Nat.card_eq_fintype_card,ZMod.card,pow_one]

noncomputable def rayPoints (P : Finset (SpacePoint q)) (s l : SpaceFlat q) :=
  P.filter (fun p => p ∈ l ∧ p ∉ s)

theorem raySize (hl : IsLine l) (hs : IsLine s) (hne : l ≠ s) (hm : meetsAffine l s)
    (hp : ∀ x ∈ l, x ∈ P) : (rayPoints P s l).card + 1 = q := by
  obtain ⟨w,hw,hw'⟩ := hm
  let Q := P.filter (fun p => p ∈ l)
  have hh : (↑Q : Set (SpacePoint q)) = (l : Set (SpacePoint q)) := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hp _ h,h⟩⟩
  have hc : Q.card = q := by
    rw [← Set.ncard_coe_finset,hh,← Nat.card_coe_set_eq]
    exact lineSize hl hw
  have he : rayPoints P s l = Q.erase w := by
    ext p
    rw [rayPoints,mem_filter,mem_erase]
    constructor
    · rintro ⟨hp,hl',hs'⟩
      exact ⟨fun h => hs' (h.symm ▸ hw'),mem_filter.mpr ⟨hp,hl'⟩⟩
    rintro ⟨hn,hq⟩
    obtain ⟨hp,hl'⟩ := mem_filter.mp hq
    exact ⟨hp,hl',fun hh => hn (uniqueCrossing hl hs hne hl' hh hw hw')⟩
  rw [he,card_erase_add_one (show w ∈ Q from mem_filter.mpr ⟨hp _ hw,hw⟩),hc]

theorem rayOverlap (P : Finset (SpacePoint q)) (hl : IsLine l) (hk : IsLine k)
    (hm : meetsAffine k s) (hc : (rayPoints P s l).card + 1 = q) :
    ((rayPoints P s l ∩ rayPoints P s k).card:ℝ) ≤
      (if l=k then (q:ℝ) else 0) + (if k ≤ l ⊔ s then (1:ℝ) else 0) := by
  by_cases he : l=k
  · subst k
    rw [inter_self,ite_eq_left rfl]
    exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (by omega)) (by split <;> norm_num)
  rw [ite_eq_right he,zero_add]
  split
  next =>
    apply Nat.cast_le_one.mpr
    apply card_le_one_iff.mpr
    intro x y hx hy
    simp only [rayPoints,mem_inter,mem_filter] at hx hy
    exact uniqueCrossing hl hk he hx.1.2.1 hx.2.2.1 hy.1.2.1 hy.2.2.1
  next hn =>
    have he : rayPoints P s l ∩ rayPoints P s k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      simp only [rayPoints,mem_inter,mem_filter] at hx
      exact hn (crossingPlane hk hm hx.1.2.1 hx.2.2.1 hx.1.2.2)
    rw [he,card_empty,Nat.cast_zero]

theorem localOverlap (hs : kakeyaSetup P L M ε) (hb : B ⊆ L)
    (hstem : s ∈ L) (hmeet : ∀ k ∈ B, meetsAffine k s) (hl : l ∈ B) (hne : l ≠ s) :
    (∑ k ∈ B, ((rayPoints P s l ∩ rayPoints P s k).card:ℝ)) ≤ (q:ℝ)+M*q := by
  have hdim := hs.1 l (hb hl)
  have hst := hs.1 s hstem
  have hplane := hs.2.2.2.1 (l ⊔ s) (planeRank hdim hst hne (hmeet _ hl))
  have hcard := raySize hdim hst hne (hmeet _ hl) (hs.2.2.2.2.1 l (hb hl))
  apply (sum_le_sum (fun k hk => rayOverlap P hdim (hs.1 k (hb hk)) (hmeet k hk) hcard)).trans
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left hl,sum_boole]
  exact add_le_add_right ((Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hb))).trans hplane) _

-- Cauchy-Schwarz for incidence counts, with diagonal terms retained.
theorem coverageCS {α β : Type} [DecidableEq α] (P : Finset α) (B : Finset β)
    (U : β → Finset α) (hU : ∀ l ∈ B, U l ⊆ P) :
    (∑ l ∈ B, ((U l).card:ℝ))^2 ≤
      (P.card:ℝ) * ∑ l ∈ B, ∑ k ∈ B, ((U l ∩ U k).card:ℝ) := by
  let hit (x : α) (l : β) := if x ∈ U l then (1:ℝ) else 0
  have he (l : β) (hl : l ∈ B) : (U l).card = ∑ x ∈ P, hit x l := by
    unfold hit
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (hU _ hl)]
  have hd (l k : β) (hl : l ∈ B) :
      ((U l ∩ U k).card:ℝ) = ∑ x ∈ P, hit x l * hit x k := by
    have hh (x : α) : hit x l * hit x k = if x ∈ U l ∩ U k then (1:ℝ) else 0 := by
      simp only [hit,mem_inter]
      split_ifs <;> simp_all
    simp_rw [hh]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (inter_subset_left.trans (hU _ hl))]
  have hx : (∑ l ∈ B, ∑ k ∈ B, ((U l ∩ U k).card:ℝ)) =
      ∑ x ∈ P, (∑ l ∈ B, hit x l)^2 := by
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm (s:=P)]
    apply sum_congr rfl
    intro l hl
    rw [sum_comm (s:=P)]
    exact sum_congr rfl (fun k _ => hd l k hl)
  rw [sum_congr rfl he,sum_comm,hx]
  exact sq_sum_le_card_mul_sum_sq

theorem hairbrushCS (hs : kakeyaSetup P L M ε) (hb : B ⊆ L)
    (hstem : s ∈ L) (hmeet : ∀ k ∈ B, meetsAffine k s) (hne : s ∉ B) :
    ((B.card:ℝ) * ((q:ℝ)-1))^2 ≤ P.card * (B.card * ((q:ℝ)+M*q)) := by
  have hcard (l : SpaceFlat q) (hl : l ∈ B) :
      ((rayPoints P s l).card:ℝ) = (q:ℝ)-1 := by
    have hneq : l ≠ s := fun e => hne (e ▸ hl)
    have ht := raySize (hs.1 l (hb hl)) (hs.1 s hstem) hneq (hmeet _ hl)
      (hs.2.2.2.2.1 l (hb hl))
    exact eq_sub_iff_add_eq.mpr (by exact_mod_cast ht)
  have hh := coverageCS P B (rayPoints P s) (fun _ _ => filter_subset _ _)
  rw [sum_congr rfl hcard,sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hu := sum_le_sum (s:=B) (fun l hl => localOverlap hs hb hstem hmeet hl (fun e => hne (e ▸ hl)))
  rwa [sum_const,nsmul_eq_mul] at hu

theorem brushArithmetic {b p r M ε : ℝ} (hb : 0 ≤ b) (hr : 2 ≤ r)
    (hm : 1 ≤ M) (he : 0 < ε)
    (hp : p ≤ M*r^((5:ℝ)/2+ε)) (hs : (b*(r-1))^2 ≤ p*(b*(r+M*r))) :
    b ≤ 4*(1+M)*M*r^((3:ℝ)/2+4*(1+M)*M*ε) := by
  have hr' : 0 < r := by linarith
  have hm' : 0 < M := by linarith
  have hC : 1 ≤ 4*(1+M)*M := by nlinarith
  have hl : b ≤ 4*(1+M)*M*r^((3:ℝ)/2+ε) := by
    rcases hb.eq_or_lt with hz|hb'
    · rw [← hz];positivity
    apply le_of_mul_le_mul_right _ (by positivity : 0 < r^2*b)
    calc
      _ = 4*(b*(r/2))^2 := by ring
      _ ≤ 4*(b*(r-1))^2 := by gcongr;linarith
      _ ≤ 4*(p*(b*(r+M*r))) := by gcongr
      _ ≤ 4*(M*r^((5:ℝ)/2+ε)*(b*(r+M*r))) := by gcongr
      _ = _ := by
        rw [show (5:ℝ)/2+ε = (3:ℝ)/2+ε+1 by ring,Real.rpow_add hr',Real.rpow_one]
        ring
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)

theorem prove_claim_19 : Audit.A3749.claim_19 := by
  intro M hm
  have hm' : 0 < M := by linarith
  refine ⟨4*(1+M)*M,1,by positivity,one_pos,?_⟩
  intro q _ ε he _ P L h t P₁ L₁ P₂ L₂ a _ b _ _ _ s hs
  let B := hairbrush L₁ a b s
  have h₁ : L₁ ⊆ L := filter_subset _ _
  have h₂ : L₂ ⊆ L₁ := filter_subset _ _
  have hstem := h₁ (h₂ (mem_filter.mp hs).1)
  have hb : B ⊆ L := (filter_subset _ _).trans h₁
  have hmeet : ∀ k ∈ B, meetsAffine k s := by
    intro k hk
    obtain ⟨_,_,x,hx,hx',_⟩ := mem_filter.mp hk
    exact ⟨x,hx,hx'⟩
  have hn : s ∉ B := fun hx => (mem_filter.mp hx).2.1 rfl
  have hu := hairbrushCS h hb hstem hmeet hn
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (Fact.out : Nat.Prime q).two_le
  exact brushArithmetic (Nat.cast_nonneg B.card) hq hm he h.2.2.2.2.2 hu

end Sub.S8251
