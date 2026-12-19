import Mathlib
import Audit.A7320

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8343

open Audit.A7320

variable {H J : Set ℕ} {x y n : ℕ} {z : ℤ}

theorem castIn : InH H (x:ℤ) ↔ x ∈ H := by
  simp [InH]

theorem sgGaps (h : IsNumericalSemigroup H) : (Gaps H).Finite :=
  h.2.2.subset (fun _ hx => ⟨Set.mem_univ _,hx⟩)

theorem sgBeyond (h : IsNumericalSemigroup H) (hx : Frobenius H < x) : x ∈ H :=
  by_contra fun hw => not_le.mpr hx (le_csSup (sgGaps h).bddAbove (show x ∈ Gaps H from hw))

theorem sgFGap (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    Frobenius H ∉ H := by
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem H).mp hn
  exact Nat.sSup_mem (show (Gaps H).Nonempty from ⟨x,hx⟩) (sgGaps h).bddAbove

theorem sgMult (h : IsNumericalSemigroup H) : Mult H ∈ H ∧ Mult H ≠ 0 := by
  exact Nat.sInf_mem (s:=H \ {0}) ⟨Frobenius H+1,sgBeyond h (by omega),by simp⟩

theorem sgMin (hx : x ∈ H) (hp : x ≠ 0) : Mult H ≤ x :=
  Nat.sInf_le (s:=H \ {0}) ⟨hx,hp⟩

theorem sgPFpos (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (hz : z ∈ PF H) : 0 < z := by
  by_contra! hh
  by_cases he : z=0
  · exact hz.1 ⟨0,h.1,by simp [he]⟩
  let k := ((Frobenius H:ℤ)-z).toNat
  have hk : Frobenius H < k := by unfold k;omega
  obtain ⟨u,hu,he'⟩ := hz.2 k (sgBeyond h hk) (by omega)
  exact sgFGap h hn ((show u = Frobenius H by unfold k at he';omega) ▸ hu)

theorem sgMMnonneg (h : IsNumericalSemigroup H) (hz : z ∈ MMinusM H) : 0 ≤ z := by
  obtain ⟨hm,hp⟩ := sgMult h
  obtain ⟨⟨v,hv,he⟩,he'⟩ := hz (Mult H) ⟨castIn.mpr hm,by omega⟩
  have := sgMin hv (by omega)
  omega

theorem sgMMnat (h : IsNumericalSemigroup H) (z : ℤ) :
    InH (HStar H) z ↔ z ∈ MMinusM H := by
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact hn
  intro hz
  have hv := sgMMnonneg h hz
  exact ⟨z.toNat,by change (z.toNat:ℤ) ∈ MMinusM H;rwa [Int.toNat_of_nonneg hv],
    Int.toNat_of_nonneg hv⟩

theorem sgStar (h : IsNumericalSemigroup H) :
    x ∈ HStar H ↔ x ∈ H ∨ (x:ℤ) ∈ PF H := by
  constructor
  · intro hx
    by_cases ha : x ∈ H
    · exact Or.inl ha
    right
    refine ⟨fun e => ha (castIn.mp e),?_⟩
    intro k hk hp
    exact (hx k ⟨castIn.mpr hk,by omega⟩).1
  rintro hx y ⟨⟨k,hk,rfl⟩,hp⟩
  refine ⟨?_,by omega⟩
  rcases hx with ha|ha
  · rw [← Nat.cast_add]
    exact castIn.mpr (h.2.1 _ ha _ hk)
  exact ha.2 _ hk (by omega)

theorem sgInStar (h : IsNumericalSemigroup H) : H ⊆ HStar H :=
  fun _ hx => (sgStar h).mpr (Or.inl hx)

theorem sgGapBound (h : IsNumericalSemigroup H) (hx : x ∈ Gaps H) :
    x ≤ Frobenius H := le_csSup (sgGaps h).bddAbove hx

theorem sgFPF (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    (Frobenius H:ℤ) ∈ PF H := by
  refine ⟨fun e => sgFGap h hn (castIn.mp e),?_⟩
  intro v _ hv
  rw [← Nat.cast_add,castIn]
  exact sgBeyond h (by omega)

theorem sgStarGaps (h : IsNumericalSemigroup H) : Gaps (HStar H) ⊆ Gaps H :=
  fun _ hx hy => hx (sgInStar h hy)

def pfNat (H : Set ℕ) := {x : ℕ | (x:ℤ) ∈ PF H}

theorem pfGap : pfNat H ⊆ Gaps H := fun _ hx hy => hx.1 (castIn.mpr hy)

theorem pfSize (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    (pfNat H).ncard = TypeH H := by
  have he : PF H = (Nat.cast : ℕ → ℤ) '' pfNat H := by
    ext z
    constructor
    · intro hz
      have ht := Int.toNat_of_nonneg (sgPFpos h hn hz).le
      exact ⟨z.toNat,by change (z.toNat:ℤ) ∈ PF H;rwa [ht],ht⟩
    rintro ⟨x,hx,rfl⟩
    exact hx
  rw [TypeH,he,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Nat.cast_injective]

theorem sgStarGenus (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    Genus (HStar H) + TypeH H = Genus H := by
  have he : Gaps H = Gaps (HStar H) ∪ pfNat H := by
    ext x
    change x ∉ H ↔ x ∉ HStar H ∨ (x:ℤ) ∈ PF H
    rw [sgStar h]
    have hh : (x:ℤ) ∈ PF H → x ∉ H := fun hx hy => hx.1 (castIn.mpr hy)
    tauto
  have hd : Disjoint (Gaps (HStar H)) (pfNat H) :=
    Set.disjoint_left.mpr (fun _ hx hy => hx ((sgStar h).mpr (Or.inr hy)))
  rw [Genus,Genus,Nat.card_coe_set_eq,Nat.card_coe_set_eq,he,
    Set.ncard_union_eq hd ((sgGaps h).subset (sgStarGaps h)) ((sgGaps h).subset pfGap),
    pfSize h hn]

noncomputable def smallStar (H : Set ℕ) := Set.Iic (Frobenius H) ∩ HStar H
noncomputable def reflections (H : Set ℕ) :=
  insert (Frobenius H) ((fun x => Frobenius H - x) '' Gaps H)

theorem sizeStar (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    (smallStar H).ncard + Genus H = Frobenius H + 1 + TypeH H := by
  have he : Set.Iic (Frobenius H) = smallStar H ∪ Gaps (HStar H) := by
    ext x
    constructor
    · intro hx
      by_cases ha : x ∈ HStar H
      · exact Or.inl ⟨hx,ha⟩
      exact Or.inr ha
    exact fun hx => hx.elim And.left (fun hw => sgGapBound h (sgStarGaps h hw))
  have hd : Disjoint (smallStar H) (Gaps (HStar H)) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy hx.2)
  have hh := Set.ncard_Iic_nat (Frobenius H)
  rw [he,Set.ncard_union_eq hd ((Set.finite_Iic _).inter_of_left _)
    ((sgGaps h).subset (sgStarGaps h))] at hh
  rw [← sgStarGenus h hn,Genus,Nat.card_coe_set_eq]
  omega

theorem sizeRefl (h : IsNumericalSemigroup H) :
    (reflections H).ncard = Genus H + 1 := by
  have hi : Set.InjOn (fun x => Frobenius H - x) (Gaps H) := by
    intro a ha b hb he
    change Frobenius H-a = Frobenius H-b at he
    have := sgGapBound h ha
    have := sgGapBound h hb
    omega
  have hh : Frobenius H ∉ (fun x => Frobenius H - x) '' Gaps H := by
    rintro ⟨x,hx,e⟩
    change Frobenius H-x = Frobenius H at e
    have := sgGapBound h hx
    exact hx (by rw [show x=0 by omega];exact h.1)
  rw [reflections,Set.ncard_insert_of_notMem hh ((sgGaps h).image _),hi.ncard_image,
    Genus,Nat.card_coe_set_eq]

-- The reflection of a gap, together with F itself, contains the
-- part of H* up to F. Equality is equivalent to almost symmetry.
theorem starSubset (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    smallStar H ⊆ reflections H := by
  rintro x ⟨hx,hx'⟩
  have hxle : x ≤ Frobenius H := hx
  by_cases he : x = Frobenius H
  · rw [he];exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  refine ⟨Frobenius H-x,?_,Nat.sub_sub_self hxle⟩
  intro hv
  have hm := (hx' (Frobenius H-x:ℕ) ⟨castIn.mpr hv,by omega⟩).1
  rw [← Nat.cast_add,castIn,Nat.add_sub_of_le hxle] at hm
  exact sgFGap h hn hm

theorem finiteRefl (h : IsNumericalSemigroup H) : (reflections H).Finite :=
  ((sgGaps h).image _).insert _

theorem sgInequality (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    2 * Genus H ≥ Frobenius H + TypeH H := by
  have h₁ := Set.ncard_le_ncard (starSubset h hn) (finiteRefl h)
  rw [sizeRefl h] at h₁
  have h₂ := sizeStar h hn
  omega

theorem sgCriterion (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    IsAlmostSymmetric H ↔ ∀ u, u ∉ HStar H → Frobenius H-u ∈ H := by
  have h₁ := sizeStar h hn
  have h₂ := sizeRefl h
  have hf := (sgStar h (x:=Frobenius H)).mpr (Or.inr (sgFPF h hn))
  constructor
  · intro he u hu
    unfold IsAlmostSymmetric at he
    have heq := Set.eq_of_subset_of_ncard_le (starSubset h hn) (by omega) (finiteRefl h)
    by_contra hw
    have hle := sgGapBound h (sgStarGaps h hu)
    have hx : u ∈ reflections H := Set.mem_insert_of_mem _ ⟨_,hw,Nat.sub_sub_self hle⟩
    rw [← heq] at hx
    exact hu hx.2
  intro he
  have hsub : reflections H ⊆ smallStar H := by
    rintro u (rfl|⟨v,hv,rfl⟩)
    · exact ⟨Set.mem_Iic.mpr le_rfl,hf⟩
    refine ⟨Set.mem_Iic.mpr (Nat.sub_le _ _),?_⟩
    by_contra hw
    exact hv ((Nat.sub_sub_self (sgGapBound h hv)) ▸ he _ hw)
  rw [Set.Subset.antisymm (starSubset h hn) hsub] at h₁
  unfold IsAlmostSymmetric
  omega

theorem sgStarSemi (h : IsNumericalSemigroup H) : IsNumericalSemigroup (HStar H) := by
  refine ⟨sgInStar h h.1,?_,((sgGaps h).subset (sgStarGaps h)).subset (fun _ hx => hx.2)⟩
  intro x hx y hy z hz
  rw [Nat.cast_add,add_assoc]
  exact hx _ (hy _ hz)

theorem sgStarGapBound (h : IsNumericalSemigroup H) (hx : x ∉ HStar H) :
    x + Mult H ≤ Frobenius H := by
  by_contra! he
  apply hx
  rintro z ⟨⟨y,hy,rfl⟩,hp⟩
  have := sgMin hy (by omega)
  rw [← Nat.cast_add]
  exact ⟨castIn.mpr (sgBeyond h (by omega)),by omega⟩

-- The Frobenius identity uses a nonempty set of gaps of H*.
theorem sgStarF (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (hs : HStar H ≠ Set.univ) : Frobenius (HStar H) + Mult H = Frobenius H := by
  have hl := sgStarGapBound h (sgFGap (sgStarSemi h) hs)
  have hm := sgMult h
  have hx : Frobenius H - Mult H ∉ HStar H := by
    intro hv
    have hg := (hv (Mult H) ⟨castIn.mpr hm.1,by have := hm.2;omega⟩).1
    rw [← Nat.cast_add,castIn, Nat.sub_add_cancel (by omega : Mult H ≤ Frobenius H)] at hg
    exact sgFGap h hn hg
  have hh := sgGapBound (sgStarSemi h) hx
  omega

theorem apUpper (h : IsNumericalSemigroup H) (hx : x ∈ Ap H n) :
    x ≤ Frobenius H + n := by
  by_contra! hbig
  exact hx.2 ⟨x-n,sgBeyond h (by omega),by omega⟩

theorem apTop (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) (hp : n ≠ 0) :
    sSup (Ap H n) = Frobenius H + n := by
  have hm : Frobenius H + n ∈ Ap H n := by
    refine ⟨sgBeyond h (by omega),?_⟩
    rw [Nat.cast_add,add_sub_cancel_right,castIn]
    exact sgFGap h hn
  exact le_antisymm (csSup_le ⟨_,hm⟩ (fun _ hx => apUpper h hx))
    (le_csSup ⟨_,fun _ hx => apUpper h hx⟩ hm)

theorem beyondZ (h : IsNumericalSemigroup H) (hz : (Frobenius H : ℤ) < z) :
    InH H z := ⟨z.toNat,sgBeyond h (by omega),by omega⟩

theorem starIff (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    InH (HStar H) z ↔ InH H z ∨ z ∈ PF H := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [castIn,← sgStar h]
  rintro (⟨u,hu,rfl⟩|hf)
  · exact castIn.mpr (sgInStar h hu)
  have hz := sgPFpos h hn hf
  have he : (z.toNat:ℤ) = z := by omega
  exact ⟨_,(sgStar h).mpr (Or.inr (he.symm ▸ hf)),he⟩

def gapProperty (H : Set ℕ) :=
  ∀ t : ℤ, ¬InH H t → InH H ((Frobenius H:ℤ)-t) ∨ t ∈ PF H

theorem gapIff (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    gapProperty H ↔ IsAlmostSymmetric H := by
  rw [sgCriterion h hn]
  constructor
  · intro hp u hu
    have hv : ¬InH (HStar H) u := fun e => hu (castIn.mp e)
    rw [starIff h hn,not_or] at hv
    obtain ⟨a,ha,he⟩ := (hp u hv.1).resolve_right hv.2
    exact (show a=Frobenius H-u by omega) ▸ ha
  intro hp t ht
  by_cases he : t ∈ PF H
  · exact Or.inr he
  left
  by_cases hz : t < 0
  · exact beyondZ h (by omega)
  have hw : t.toNat ∉ HStar H := by
    intro hu
    have hx : InH (HStar H) t := ⟨_,hu,by omega⟩
    exact ((starIff h hn).mp hx).elim ht he
  have hl := sgGapBound h (sgStarGaps h hw)
  exact ⟨_,hp _ hw,by omega⟩

theorem canonicalMem : z ∈ KH H ↔ ¬InH H ((Frobenius H:ℤ)-z) := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [sub_sub_cancel]
  exact fun hz => ⟨_,hz,(sub_sub_cancel _ _).symm⟩

theorem canonicalBelow (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    KH H ⊂ MMinusM H ↔ gapProperty H := by
  constructor
  · intro hh t ht
    by_cases he : t ∈ PF H
    · exact Or.inr he
    by_contra! hb
    have hv := (sgMMnat h _).mpr (hh.1 (canonicalMem.mpr hb.1))
    exact ((starIff h hn).mp hv).elim ht he
  intro hg
  constructor
  · intro t ht
    apply (sgMMnat h _).mp
    rw [starIff h hn]
    by_cases hv : InH H t
    · exact Or.inl hv
    exact Or.inr ((hg _ hv).resolve_left (canonicalMem.mp ht))
  intro hs
  have hm := (sgMMnat h _).mp ((starIff h hn).mpr (Or.inr (sgFPF h hn)))
  exact canonicalMem.mp (hs hm) ⟨0,h.1,by simp⟩

theorem dualIff (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) (hs : HStar H ≠ Set.univ) :
    gapProperty H ↔ KH (HStar H) = {x : ℤ | x+(Mult H:ℤ) ∈ MaxIdeal H} := by
  have hF := sgStarF h hn hs
  have hv (x : ℤ) : x ∈ KH (HStar H) ↔
      ¬InH (HStar H) ((Frobenius H:ℤ)-(x+Mult H)) := by
    rw [canonicalMem,show (Frobenius (HStar H):ℤ)-x=(Frobenius H:ℤ)-(x+Mult H) by omega]
  constructor
  · intro hg
    ext x
    rw [hv,Set.mem_ofPred_eq]
    constructor
    · intro hx
      rw [starIff h hn,not_or] at hx
      have hh := (hg _ hx.1).resolve_right hx.2
      rw [sub_sub_cancel] at hh
      exact ⟨hh,fun e => hx.2 (by rw [e,sub_zero];exact sgFPF h hn)⟩
    intro hx h'
    have hm := ((sgMMnat h _).mp h' _ hx).1
    rw [sub_add_cancel,castIn] at hm
    exact sgFGap h hn hm
  intro he t ht
  by_cases hz : t ∈ PF H
  · exact Or.inr hz
  let x := (Frobenius H:ℤ)-t-Mult H
  have hx : x ∈ KH (HStar H) := by
    rw [hv,show (Frobenius H:ℤ)-(x+Mult H)=t by unfold x;omega,starIff h hn]
    exact not_or.mpr ⟨ht,hz⟩
  rw [he,Set.mem_ofPred_eq,show x+Mult H=(Frobenius H:ℤ)-t by unfold x;omega] at hx
  exact Or.inl hx.1

theorem prove_claim_2 : Audit.A7320.claim_2 := by
  intro H h hn hs
  exact ⟨canonicalBelow h hn,gapIff h hn,(gapIff h hn).symm.trans (dualIff h hn hs)⟩

-- Every integer outside H lies below a maximal such integer
-- in the order whose positive differences are elements of H.
theorem dominatedGap (h : IsNumericalSemigroup H) (hz : ¬ InH H z) :
    ∃ s ∈ H, z+s ∈ PF H := by
  let D := {s : ℕ | s ∈ H ∧ ¬InH H (z+s)}
  have h₀ : 0 ∈ D := ⟨h.1,by simpa⟩
  have hb : BddAbove D := by
    refine ⟨((Frobenius H:ℤ)-z).toNat,?_⟩
    intro s hs
    by_contra! hv
    exact hs.2 (beyondZ h (by omega))
  obtain ⟨hs,hg⟩ := (show sSup D ∈ D from Nat.sSup_mem ⟨0,h₀⟩ hb)
  refine ⟨_,hs,hg,?_⟩
  intro v hv hp
  by_contra hm
  have he : sSup D + v ∈ D := ⟨h.2.1 _ hs _ hv,by rwa [Nat.cast_add,← add_assoc]⟩
  have := le_csSup hb he
  omega

def reflectsPF (H : Set ℕ) := ∀ f ∈ PF H, f ≠ (Frobenius H:ℤ) →
  (Frobenius H:ℤ)-f ∈ PF H

theorem complementaryGap (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (hf : z ∈ PF H) (he : z ≠ (Frobenius H:ℤ)) :
    ¬ InH H ((Frobenius H:ℤ)-z) := by
  rintro ⟨v,hv,eq⟩
  have hh := hf.2 v hv (by omega)
  rw [show z+v=(Frobenius H:ℤ) by omega,castIn] at hh
  exact sgFGap h hn hh

theorem symmetryPF (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) :
    IsAlmostSymmetric H ↔ reflectsPF H := by
  rw [← gapIff h hn]
  constructor
  · intro hg f hf he
    have hs := hg _ (complementaryGap h hn hf he)
    rw [sub_sub_cancel] at hs
    exact hs.resolve_left hf.1
  intro hr z hz
  obtain ⟨s,hs,hf⟩ := dominatedGap h hz
  by_cases he : z+s = (Frobenius H:ℤ)
  · exact Or.inl ⟨_,hs,by omega⟩
  by_cases hp : s=0
  · exact Or.inr (by simpa [hp] using hf)
  have ht := (hr _ hf he).2 s hs hp
  rw [show (Frobenius H:ℤ)-(z+s)+s= (Frobenius H:ℤ)-z by omega] at ht
  exact Or.inl ht

theorem finitePF (h : IsNumericalSemigroup H) :
    (PF H).Finite := by
  have hs : PF H ⊆ Set.Icc (-((Mult H):ℤ)) ((Frobenius H):ℤ) := by
    intro z hz
    obtain ⟨u,_,he⟩ := hz.2 _ (sgMult h).1 (sgMult h).2
    exact ⟨by omega,le_of_not_gt (fun he => hz.1 (beyondZ h he))⟩
  exact (Set.finite_Icc _ _).subset hs

theorem prove_claim_4 : Audit.A7320.claim_4 := by
  intro H h hn
  unfold IsPseudoSymmetric IsAlmostSymmetric
  constructor
  · rintro ⟨he,ht⟩
    omega
  intro hp
  have hf := sgFGap h hn
  have he : 2*(Frobenius H/2) = Frobenius H := by omega
  have hg : ¬InH H ((Frobenius H/2:ℕ):ℤ) := by
    rw [castIn]
    intro hv
    exact hf (by rw [← he,two_mul];exact h.2.1 _ hv _ hv)
  obtain ⟨s,hs,hs'⟩ := dominatedGap h hg
  have hn' : (Frobenius H:ℤ) ≠ ((Frobenius H/2:ℕ):ℤ)+s :=
    fun e => hg ⟨_,hs,by omega⟩
  have hl : 2 ≤ TypeH H := by
    rw [TypeH,Nat.card_coe_set_eq]
    have hu := Set.ncard_le_ncard (Set.pair_subset (sgFPF h hn) hs') (finitePF h)
    rwa [Set.ncard_pair hn'] at hu
  have := sgInequality h hn
  omega

theorem apTopEq (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) (hp : n ≠ 0) :
    ApMax H n = Frobenius H + n := apTop h hn hp

theorem betaEntry (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) (hv : n ∈ H)
    (hp : n ≠ 0) (hf : z ∈ PF H) (he : z ≠ (Frobenius H:ℤ)) :
    ∃ a ∈ ApBeta H n, (a:ℤ)-n=z := by
  obtain ⟨a,ha,he'⟩ := hf.2 n hv hp
  have hu : (a:ℤ)-n=z := by omega
  exact ⟨a,⟨⟨ha,by rw [hu];exact hf.1⟩,
    by rw [apTopEq h hn hp];omega,by rw [hu];exact hf⟩,hu⟩

theorem reflectBeta (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) (hv : n ∈ H)
    (hp : n ≠ 0) : reflectsPF H ↔ ∀ b ∈ ApBeta H n, ApMax H n+n-b ∈ ApBeta H n := by
  have ht := apTopEq h hn hp
  constructor
  · intro hr b hb
    obtain ⟨_,he,hf⟩ := hb
    have hh := hr _ hf (by omega)
    have hh' := sgPFpos h hn hf
    obtain ⟨a,ha,ha'⟩ := betaEntry h hn hv hp hh (by omega)
    rwa [show ApMax H n+n-b=a by omega]
  intro hr f hf he
  obtain ⟨b,hb,hb'⟩ := betaEntry h hn hv hp hf he
  have ha := (hr b hb).2.2
  have hu := apUpper h hb.1
  rwa [show ((ApMax H n+n-b:ℕ):ℤ)-n=(Frobenius H:ℤ)-f by omega] at ha

theorem reflectAlpha (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ) (hp : n ≠ 0)
    (ha : IsAlmostSymmetric H) (hx : x ∈ ApAlpha H n) :
    ApMax H n - x ∈ ApAlpha H n := by
  obtain ⟨hx,h₁,h₂,h₃⟩ := hx
  have ht := apTopEq h hn hp
  have hu := apUpper h hx
  obtain ⟨b,hb,he⟩ := (((gapIff h hn).mpr ha) _ hx.2).resolve_right h₃
  have hg : ¬ InH H ((b:ℤ)-n) := by
    rintro ⟨k,hk,hk'⟩
    have hsum := h.2.1 _ hk _ hx.1
    exact sgFGap h hn ((show k+x=Frobenius H by omega) ▸ hsum)
  rw [show ApMax H n-x=b by omega]
  refine ⟨⟨hb,hg⟩,by omega,by omega,?_⟩
  intro hh
  have hv := hh.2 x hx.1 h₁
  rw [show (b:ℤ)-n+x=(Frobenius H:ℤ) by omega,castIn] at hv
  exact sgFGap h hn hv

theorem prove_claim_3 : Audit.A7320.claim_3 := by
  intro H h hn n hv hp
  have he := reflectBeta h hn hv hp
  have ht := symmetryPF h hn
  constructor
  · exact ⟨fun ha => ⟨fun _ hx => reflectAlpha h hn hp ha hx,he.mp (ht.mp ha)⟩,
      fun hh => ht.mpr (he.mpr hh.2)⟩
  exact ⟨fun hh => he.mpr hh.2,
    fun hr => ⟨fun _ hx => reflectAlpha h hn hp (ht.mpr hr) hx,he.mp hr⟩⟩

variable {P Q : Set ℕ} {r s : ℕ} {u v w : ℤ}

theorem closedShift (h : IsNumericalSemigroup H) (hu : InH H u)
    (hs : s ∈ H) (hv : 0 ≤ v) : InH H (u+s*v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  have hm (i : ℕ) : a+s*i ∈ H := by
    induction i with
    | zero => simpa
    | succ i ih => rw [Nat.mul_succ,← add_assoc];exact h.2.1 _ ih _ hs
  exact ⟨_,hm v.toNat,by push_cast;rw [Int.toNat_of_nonneg hv]⟩

theorem exchangeTerms (hc : r.Coprime s) (hs : 0 < s)
    {a b : ℤ} (he : (r:ℤ)*a+s*b=r*u+s*v) :
    ∃ k : ℤ, a=u+s*k ∧ b=v-r*k := by
  have hd : (s:ℤ) ∣ a-u := hc.isCoprime.symm.dvd_of_dvd_mul_left
    ⟨v-b,by linear_combination he⟩
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,by omega,?_⟩
  apply mul_left_cancel₀ (by positivity : (s:ℤ) ≠ 0)
  linear_combination he - (r:ℤ)*hk

theorem glueIn (h : Gluing H P Q r s) (hu : InH P u) (hv : InH Q v) :
    InH H (r*u+s*v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h
  exact ⟨r*a+s*b,by rw [he];exact ⟨_,ha,_,hb,rfl⟩,by push_cast;rfl⟩

-- Two simultaneous gaps survive the gluing after adding rs.
-- Coprimality forces any other representation to differ by (sk,-rk).
theorem glueGap (h : Gluing H P Q r s) (hs : 0 < s) (hu : ¬InH P u) (hv : ¬InH Q v) :
    ¬InH H (r*u+s*v+(r:ℤ)*s) := by
  obtain ⟨hP,hQ,hr,hS,hc,_,_,he⟩ := h
  rintro ⟨n,hn,hz⟩
  rw [he] at hn
  obtain ⟨a,ha,b,hb,rfl⟩ := hn
  push_cast at hz
  obtain ⟨k,hk,hl⟩ := exchangeTerms hc hs (u:=u) (v:=v+r) (a:=a) (b:=b)
    (by linear_combination hz)
  by_cases h : k ≤ 0
  · have hh := closedShift hP (castIn.mpr ha) hS (neg_nonneg.mpr h)
    apply hu
    rwa [hk,show u+(s:ℤ)*k+s*(-k)=u by ring] at hh
  have hh := closedShift hQ (castIn.mpr hb) hr (show 0 ≤ k-1 by omega)
  apply hv
  rwa [hl,show v+(r:ℤ)-r*k+r*(k-1)=v by ring] at hh

theorem prove_claim_18 : Audit.A7320.claim_18 := by
  intro H P Q r s _ hs h
  ext n
  constructor
  · rintro ⟨hn,hg⟩
    have he := h.2.2.2.2.2.2.2
    rw [he] at hn
    obtain ⟨a,ha,b,hb,rfl⟩ := hn
    refine ⟨a,⟨ha,?_⟩,b,⟨hb,?_⟩,rfl⟩
    · intro hh
      apply hg
      convert glueIn h hh (castIn.mpr hb) using 1
      push_cast
      ring
    intro hh
    apply hg
    convert glueIn h (castIn.mpr ha) hh using 1
    push_cast
    ring
  rintro ⟨a,ha,b,hb,rfl⟩
  refine ⟨?_,?_⟩
  · rw [h.2.2.2.2.2.2.2]
    exact ⟨_,ha.1,_,hb.1,rfl⟩
  intro hg
  apply glueGap h hs ha.2 hb.2
  convert hg using 1
  push_cast
  ring

theorem liftPF (h : Gluing H P Q r s) (hr : 0 < r) (hs : 0 < s) (hu : u ∈ PF P) (hv : v ∈ PF Q) :
    (r:ℤ)*u+s*v+r*s ∈ PF H := by
  refine ⟨glueGap h hs hu.1 hv.1,?_⟩
  intro n hn hp
  have ha := h.2.2.1
  have hb := h.2.2.2.1
  rw [h.2.2.2.2.2.2.2] at hn
  obtain ⟨a,h₁,b,h₂,rfl⟩ := hn
  by_cases hz : a=0
  · subst a
    have hn' : b ≠ 0 := fun he => hp (by simp [he])
    convert glueIn h (hu.2 _ hb hs.ne') (hv.2 _ h₂ hn') using 1
    push_cast
    ring
  have hsum := h.2.1.2.1 _ ha _ h₂
  convert glueIn h (hu.2 _ h₁ hz) (hv.2 _ hsum (by omega)) using 1
  push_cast
  ring

theorem splitPF (h : Gluing H P Q r s) (hr : 0 < r) (hs : 0 < s)
    (hw : w ∈ PF H) :
    ∃ f ∈ PF P, ∃ g ∈ PF Q, w = r*f+s*g+(r:ℤ)*s := by
  have he := h.2.2.2.2.2.2.2
  have hc : r*s ∈ H := by
    rw [he]
    exact ⟨_,h.2.2.2.1,0,h.2.1.1,by simp⟩
  obtain ⟨n,hn,eq⟩ := hw.2 _ hc (by positivity)
  have hp : n ∈ Ap H (r*s) := ⟨hn,by rw [eq,add_sub_cancel_right];exact hw.1⟩
  rw [prove_claim_18 H P Q r s hr hs h] at hp
  obtain ⟨a,ha,b,hb,rfl⟩ := hp
  push_cast at eq
  refine ⟨(a:ℤ)-s,⟨ha.2,?_⟩,(b:ℤ)-r,⟨hb.2,?_⟩,by linear_combination -eq⟩
  · intro v hv hv'
    have hh : r*v ∈ H := by rw [he];exact ⟨v,hv,0,h.2.1.1,by simp⟩
    have hl := hw.2 _ hh (by positivity)
    by_contra hz
    apply glueGap h hs hz hb.2
    convert hl using 1
    push_cast
    linear_combination eq
  intro v hv hv'
  have hh : s*v ∈ H := by rw [he];exact ⟨0,h.1.1,v,hv,by simp⟩
  have hl := hw.2 _ hh (by positivity)
  by_contra hz
  apply glueGap h hs ha.2 hz
  convert hl using 1
  push_cast
  linear_combination eq

theorem gapNoShift (h : IsNumericalSemigroup H) (hs : s ∈ H) (hp : 0 < s)
    (hu : u ∈ PF H) (hv : v ∈ PF H) {k : ℤ} (he : v=u+s*k) : k ≤ 0 := by
  by_contra! hk
  obtain ⟨a,ha,ha'⟩ := closedShift h (castIn.mpr h.1) hs hk.le
  have hp' : 0 < (s:ℤ)*k := by positivity
  simp only [Nat.cast_zero,zero_add] at ha'
  apply hv.1
  rw [he,← ha']
  exact hu.2 _ ha (by omega)

-- Uniqueness of the two components is needed for the product of the types.
theorem prove_claim_19 : Audit.A7320.claim_19 := by
  intro H P Q r s hr hs h
  constructor
  · ext w
    constructor
    · exact splitPF h hr hs
    rintro ⟨u,hu,v,hv,rfl⟩
    exact liftPF h hr hs hu hv
  rw [TypeH,TypeH,TypeH,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    ← Set.ncard_prod]
  symm
  apply Set.ncard_congr (fun p _ => (r:ℤ)*p.1+s*p.2+r*s)
  · exact fun p hp => liftPF h hr hs hp.1 hp.2
  · rintro ⟨a,b⟩ ⟨u,v⟩ ⟨ha,hb⟩ ⟨hu,hv⟩ he
    obtain ⟨k,h₁,h₂⟩ := exchangeTerms h.2.2.2.2.1 hs (a:=a) (b:=b) (u:=u) (v:=v)
      (add_right_cancel he)
    have ht := gapNoShift h.1 h.2.2.2.1 hs hu ha h₁
    have ht' := gapNoShift h.1 h.2.2.2.1 hs ha hu (k:=-k) (by rw [h₁];ring)
    rw [show k=0 by omega,mul_zero,add_zero] at h₁
    rw [show k=0 by omega,mul_zero,sub_zero] at h₂
    exact Prod.ext h₁ h₂
  intro w hw
  obtain ⟨u,hu,v,hv,he⟩ := splitPF h hr hs hw
  exact ⟨(u,v),⟨hu,hv⟩,he.symm⟩

-- Use -1 as an auxiliary largest missing integer only when a
-- component is the whole of ℕ. This keeps the gluing formula valid
-- without using sSup of an empty set of natural gaps.
theorem fullSymmetric : IsSymmetric Set.univ := by
  intro z
  by_cases hz : 0 ≤ z
  · exact Or.inl ⟨z.toNat,Set.mem_univ _,by omega⟩
  right
  exact ⟨((Frobenius Set.univ:ℤ)-z).toNat,Set.mem_univ _,by omega⟩

theorem lastMissing (h : IsNumericalSemigroup H) :
    ∃ u : ℤ, -1 ≤ u ∧ u ∈ PF H ∧ ∀ v : ℤ, u < v → InH H v := by
  by_cases hn : H=Set.univ
  · subst H
    refine ⟨-1,le_rfl,⟨?_,?_⟩,?_⟩
    · rintro ⟨n,_,he⟩
      omega
    · intro n _ hn
      exact ⟨n-1,Set.mem_univ _,by omega⟩
    intro v hv
    exact ⟨v.toNat,Set.mem_univ _,by omega⟩
  exact ⟨Frobenius H,by omega,sgFPF h hn,fun _ hv => beyondZ h hv⟩

theorem glueAbove (h : Gluing H P Q r s) (hr : 0 < r) (hs : 0 < s)
    (hu : ∀ t : ℤ, u < t → InH P t) (hv : ∀ t : ℤ, v < t → InH Q t)
    (hw : (r:ℤ)*u+s*v+r*s < w) : InH H w := by
  obtain ⟨a,b,he⟩ := h.2.2.2.2.1.isCoprime
  have h₁ : 0 < (s:ℤ) := by omega
  have h₂ : 0 < (r:ℤ) := by omega
  let k := (u-a*w)/s+1
  let x := a*w+s*k
  let y := b*w-r*k
  have hl : u < x ∧ x ≤ u+s := by
    have := Int.emod_add_mul_ediv (u-a*w) s
    have := Int.emod_nonneg (u-a*w) h₁.ne'
    have := Int.emod_lt_of_pos (u-a*w) h₁
    unfold x k
    rw [mul_add,mul_one]
    omega
  have eq : (r:ℤ)*x+s*y = w := by
    unfold x y
    linear_combination w*he
  have ht : v < y := by
    by_contra! hx
    nlinarith [mul_le_mul_of_nonneg_left hl.2 h₂.le,mul_le_mul_of_nonneg_left hx h₁.le]
  exact eq ▸ glueIn h (hu x hl.1) (hv y ht)

theorem gluingsSemi (h : Gluing H P Q r s) (hr : 0 < r) (hs : 0 < s)
    (hu : ∀ t : ℤ, u < t → InH P t) (hv : ∀ t : ℤ, v < t → InH Q t) :
    IsNumericalSemigroup H := by
  have he := h.2.2.2.2.2.2.2
  constructor
  · rw [he]
    exact ⟨0,h.1.1,0,h.2.1.1,by simp⟩
  constructor
  · rw [he]
    rintro _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,h.1.2.1 _ ha _ hc,_,h.2.1.2.1 _ hb _ hd,by ring⟩
  apply (Set.finite_Iic ((r*u+s*v+(r:ℤ)*s:ℤ).toNat)).subset
  intro t ht
  rw [Set.mem_Iic]
  by_contra! hn
  exact ht.2 (castIn.mp (glueAbove h hr hs hu hv (by omega)))

theorem splitGenerator (h : x ∈ H) (hp : x ≠ 0) (he : x ∉ MinGens H) :
    ∃ a ∈ H, 0 < a ∧ a < x := by
  by_contra! hn
  apply he
  refine ⟨h,hp,?_⟩
  intro a ha b _ hh
  by_cases hv : a=0
  · exact Or.inl hv
  have := hn a ha (Nat.pos_of_ne_zero hv)
  omega

-- A nonsymmetric component supplies a pseudo-Frobenius number below
-- its largest gap. Reflecting its lift would give a pseudo-Frobenius
-- number divisible by r, impossible since r is not a generator of Q.
theorem glueObstruction (h : Gluing H P Q r s) (hr : 0 < r) (hs : 0 < s)
    (hbad : ¬IsSymmetric P) : ¬IsAlmostSymmetric H := by
  have hn : P ≠ Set.univ := by intro hv;apply hbad;rw [hv];exact fullSymmetric
  have hp := h.1
  have hq := h.2.1
  let F : ℤ := Frobenius P
  have hF : F ∈ PF P := sgFPF hp hn
  have hu : ∀ t : ℤ, F < t → InH P t := fun _ ht => beyondZ hp ht
  obtain ⟨g,hg,hg',hv⟩ := lastMissing hq
  let D := r*F+s*g+(r:ℤ)*s
  have top : D ∈ PF H := liftPF h hr hs hF hg'
  have ht : 0 ≤ D := by
    have hf : 0 < F := sgPFpos hp hn hF
    unfold D
    nlinarith [mul_nonneg (show 0 ≤ (r:ℤ)-1 by omega) (show 0 ≤ (s:ℤ) by omega),
      mul_le_mul_of_nonneg_left hg (show 0 ≤ (s:ℤ) by omega)]
  have he : (D.toNat:ℤ) = D := by omega
  have hc := gluingsSemi h hr hs hu hv
  have hx : D.toNat ∉ H := by intro hm;exact top.1 ⟨_,hm,he⟩
  have hn' : H ≠ Set.univ := (Set.ne_univ_iff_exists_notMem H).mpr ⟨_,hx⟩
  have eq : (Frobenius H:ℤ)=D := by
    have hs' := sgGapBound hc hx
    have ht' : (Frobenius H:ℤ) ≤ D := by
      by_contra! hw
      exact sgFGap hc hn' (castIn.mp (glueAbove h hr hs hu hv hw))
    omega
  unfold IsSymmetric at hbad
  push Not at hbad
  obtain ⟨z,hz,hz'⟩ := hbad
  obtain ⟨t,ht,hf⟩ := dominatedGap hp hz
  let f := z+t
  have hne : f ≠ F := by
    intro hh
    exact hz' ⟨_,ht,by unfold f F at hh;omega⟩
  have hgap : ¬InH P (F-f) := complementaryGap hp hn hf hne
  intro ha
  have hh : (r:ℤ)*f+s*g+r*s ≠ (Frobenius H:ℤ) := by
    rw [eq]
    intro hw
    apply hne
    apply mul_left_cancel₀ (by positivity : (r:ℤ) ≠ 0)
    unfold D at hw
    linear_combination hw
  have hstar := (symmetryPF hc hn').mp ha _ (liftPF h hr hs hf hg') hh
  obtain ⟨a,ha',ha₀,ha₁⟩ := splitGenerator h.2.2.1 hr.ne' (fun hw => h.2.2.2.2.2.1 _ hw rfl)
  have hsa : s*a ∈ H := by
    rw [h.2.2.2.2.2.2.2]
    exact ⟨0,hp.1,a,ha',by simp⟩
  have hsmall : ¬ InH Q ((a:ℤ)-r) := by rintro ⟨n,_,hw⟩;omega
  apply glueGap h hs hgap hsmall
  have hw := hstar.2 _ hsa (by positivity)
  convert hw using 1
  rw [eq]
  unfold D f
  push_cast
  ring

theorem prove_claim_20 : Audit.A7320.claim_20 := by
  intro H P Q r s hr hs h hn
  rcases hn with hn|hn
  · exact glueObstruction h hr hs hn
  obtain ⟨hP,hQ,ha,hb,hc,hh,hl,he⟩ := h
  apply glueObstruction (P:=Q) (Q:=P) _ hs hr hn
  refine ⟨hQ,hP,hb,ha,hc.symm,hl,hh,?_⟩
  rw [he]
  ext x
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact ⟨v,hv,u,hu,add_comm _ _⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨v,hv,u,hu,add_comm _ _⟩

end Sub.S8343
