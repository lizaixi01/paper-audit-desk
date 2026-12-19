import Mathlib
import Audit.A7320

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8210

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

theorem prove_claim_5 : Audit.A7320.claim_5 := by
  intro H h _
  ext x
  rw [Ap,Set.mem_ofPred_eq,sgStar h,sgMMnat h]
  change ((_ ∨ _) ∧ ¬ _) ↔ _ ∨ (_ ∧ _)
  constructor
  · exact fun hh => hh.1.elim (fun e => Or.inr ⟨e,hh.2⟩) Or.inl
  rintro (hp|⟨hx,ha⟩)
  · refine ⟨Or.inr hp,?_⟩
    intro hw
    obtain ⟨hm,hm'⟩ := sgMult h
    have ht := (hw (Mult H) ⟨castIn.mpr hm,by omega⟩).1
    rw [sub_add_cancel] at ht
    exact hp.1 ht
  exact ⟨Or.inl hx,ha⟩

-- Translating H by a positive element d and adjoining 0 makes its
-- nonzero part d+H, whose stabilizer under addition is precisely H.
theorem prove_claim_6 : Audit.A7320.claim_6 := by
  intro H h _
  obtain ⟨hm,hp⟩ := sgMult h
  let d := Mult H + Mult H
  have hd : d ∈ H := h.2.1 _ hm _ hm
  have hlt : Mult H < d := by unfold d;omega
  let T : Set ℕ := {x | x=0 ∨ ∃ a ∈ H, x=d+a}
  have hT : IsNumericalSemigroup T := by
    refine ⟨Or.inl rfl,?_,?_⟩
    · rintro x (rfl|⟨a,ha,rfl⟩) y hy
      · simpa using hy
      rcases hy with rfl|⟨b,hb,rfl⟩
      · exact Or.inr ⟨a,ha,by omega⟩
      exact Or.inr ⟨a+(d+b),h.2.1 _ ha _ (h.2.1 _ hd _ hb),by omega⟩
    apply (Set.finite_Iic (d+Frobenius H)).subset
    intro x hx
    rw [Set.mem_Iic]
    by_contra! he
    exact hx.2 (Or.inr ⟨x-d,sgBeyond h (by omega),by omega⟩)
  refine ⟨T,hT,⟨?_,?_⟩,?_⟩
  · rintro x (rfl|⟨a,ha,rfl⟩)
    · exact h.1
    exact h.2.1 _ hd _ ha
  · intro hs
    rcases hs hm with he|⟨a,_,ha⟩ <;> omega
  ext x
  constructor
  · intro hx
    have htd : d ∈ T := Or.inr ⟨0,h.1,by omega⟩
    obtain ⟨⟨v,hv,he⟩,hp'⟩ := hx d ⟨castIn.mpr htd,by omega⟩
    rcases hv with hv|⟨a,ha,hv⟩
    · omega
    exact (show a=x by omega) ▸ ha
  rintro hx y ⟨⟨v,hv,rfl⟩,hy⟩
  rcases hv with hv|⟨a,ha,hv⟩
  · omega
  exact ⟨⟨d+(x+a),Or.inr ⟨x+a,h.2.1 _ hx _ ha,rfl⟩,by omega⟩,by omega⟩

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

theorem multGenerator (h : IsNumericalSemigroup H) : Mult H ∈ MinGens H := by
  obtain ⟨hm,hp⟩ := sgMult h
  refine ⟨hm,hp,?_⟩
  intro a ha b _ he
  by_cases hz : a=0
  · exact Or.inl hz
  have := sgMin ha hz
  omega

theorem genBound (h : IsNumericalSemigroup H) (hx : x ∈ MinGens H) :
    x ≤ Frobenius H + Mult H := by
  by_contra! hbig
  obtain ⟨hm,hp⟩ := sgMult h
  have hv : x-Mult H ∈ H := sgBeyond h (by omega)
  have he := hx.2.2 _ hm _ hv (by omega)
  omega

theorem finiteGens (h : IsNumericalSemigroup H) : (MinGens H).Finite :=
  (Set.finite_Iic _).subset (fun _ hx => Set.mem_Iic.mpr (genBound h hx))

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

-- If F+m were indecomposable, then every positive element would
-- remain in H* after subtracting the multiplicity m.
theorem generatorShift (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (hg : Frobenius H + Mult H ∈ MinGens H)
    (hx : x ∈ H) (hp : x ≠ 0) : x-Mult H ∈ HStar H := by
  have hle := sgMin hx hp
  by_contra hw
  have hb := sgGapBound h (sgStarGaps h hw)
  have hy := (sgCriterion h hn).mp ha _ hw
  have he := hg.2.2 _ hx _ hy (by omega)
  have he' : x-Mult H = Frobenius H := by omega
  exact hw (he'.symm ▸ (sgStar h).mpr (Or.inr (sgFPF h hn)))

theorem residueGen (h : IsNumericalSemigroup H)
    (hs : ∀ v ∈ H, v ≠ 0 → v-Mult H ∈ HStar H)
    (hx : x ∈ H) (hp : x ≠ 0) :
    ∃ g ∈ MinGens H, g % Mult H = x % Mult H := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hg : x ∈ MinGens H
    · exact ⟨x,hg,rfl⟩
    have hd : ¬ ∀ a ∈ H, ∀ b ∈ H, a+b=x → a=0 ∨ b=0 :=
      fun hh => hg ⟨hx,hp,hh⟩
    push Not at hd
    obtain ⟨a,ha,b,hb,he,ha',hb'⟩ := hd
    obtain ⟨⟨u,hu,hu'⟩,hpos⟩ := hs a ha ha' b ⟨castIn.mpr hb,by omega⟩
    have hv := sgMin ha ha'
    have hm := (sgMult h).2
    obtain ⟨g,hg,he'⟩ := ih u (by omega) hu (by omega)
    exact ⟨g,hg,he'.trans (by rw [show x=Mult H+u by omega,Nat.add_mod_left])⟩

theorem atLeastMult (h : IsNumericalSemigroup H)
    (hs : ∀ x ∈ H, x ≠ 0 → x-Mult H ∈ HStar H) :
    Mult H ≤ EmbDim H := by
  have hm := (sgMult h).2
  have hr : Set.Iio (Mult H) ⊆ (fun g => g % Mult H) '' MinGens H := by
    intro r hr
    rw [Set.mem_Iio] at hr
    have hb : Frobenius H < Mult H*(Frobenius H+1)+r := by
      have hh := Nat.mul_le_mul_right (Frobenius H+1) (show 1 ≤ Mult H by omega)
      rw [one_mul] at hh
      omega
    obtain ⟨g,hg,he'⟩ := residueGen h hs (sgBeyond h hb) (by omega)
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr] at he'
    exact ⟨g,hg,he'⟩
  have hl := (Set.ncard_le_ncard hr ((finiteGens h).image _)).trans
    (Set.ncard_image_le (finiteGens h))
  rw [Set.ncard_Iio_nat] at hl
  rw [EmbDim,Nat.card_coe_set_eq]
  exact hl

theorem prove_claim_8 : Audit.A7320.claim_8 := by
  intro H h hn ht ha he
  have hm := (sgMult h).2
  rw [apTop h hn hm] at he
  have hg : Frobenius H + Mult H ∈ MinGens H := by
    rw [he]
    exact Nat.sSup_mem ⟨_,multGenerator h⟩ (finiteGens h).bddAbove
  have hs := fun x => generatorShift (x:=x) h hn ha hg
  exact not_le.mpr ht (atLeastMult h hs)

theorem sgStarSemi (h : IsNumericalSemigroup H) : IsNumericalSemigroup (HStar H) := by
  refine ⟨sgInStar h h.1,?_,((sgGaps h).subset (sgStarGaps h)).subset (fun _ hx => hx.2)⟩
  intro x hx y hy z hz
  rw [Nat.cast_add,add_assoc]
  exact hx _ (hy _ hz)

theorem nontrivialStar (h : IsNumericalSemigroup H) (ht : EmbDim H < Mult H) :
    HStar H ≠ Set.univ := by
  intro he
  exact (not_le.mpr ht) (atLeastMult h (fun _ _ _ => by rw [he];exact Set.mem_univ _))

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

theorem starSymmetry (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (hs : HStar H ≠ Set.univ) :
    (IsAlmostSymmetric H → (IsAlmostSymmetric (HStar H) ↔ Mult H = TypeH H + TypeH (HStar H))) ∧
    (IsAlmostSymmetric (HStar H) → (IsAlmostSymmetric H ↔ Mult H = TypeH H + TypeH (HStar H))) := by
  have := sgStarF h hn hs
  have := sgStarGenus h hn
  unfold IsAlmostSymmetric
  omega

-- Both upper bounds in Proposition 3.9 remain valid. A gap x that is
-- pseudo-Frobenius for H* is reflected to a minimal generator of H.
theorem dualToGen (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (hx : x ∈ pfNat (HStar H)) :
    Frobenius H - x ∈ MinGens H := by
  have hg : x ∉ HStar H := pfGap hx
  have hl := sgStarGapBound h hg
  have hm := (sgMult h).2
  refine ⟨(sgCriterion h hn).mp ha _ hg,by omega,?_⟩
  intro a ha' b hb he
  by_contra! hh
  have hu := hx.2 a (sgInStar h ha') hh.1
  rw [← Nat.cast_add,castIn] at hu
  have hv := (hu b ⟨castIn.mpr hb,by omega⟩).1
  rw [← Nat.cast_add,castIn,show x+a+b=Frobenius H by omega] at hv
  exact sgFGap h hn hv

theorem validUpperBounds (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (ht : EmbDim H < Mult H) :
    TypeH H + TypeH (HStar H) ≤ Mult H ∧ TypeH (HStar H) ≤ EmbDim H := by
  have hs := nontrivialStar h ht
  have hs' := sgStarSemi h
  constructor
  · have := sgStarF h hn hs
    have := sgStarGenus h hn
    have := sgInequality hs' hs
    unfold IsAlmostSymmetric at ha
    omega
  have hi : pfNat (HStar H) ⊆ (fun g => Frobenius H-g) '' MinGens H := by
    intro x hx
    have hb := sgStarGapBound h (pfGap hx)
    exact ⟨_,dualToGen h hn ha hx,Nat.sub_sub_self (by omega : x ≤ Frobenius H)⟩
  rw [← pfSize hs' hs,EmbDim,Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hi ((finiteGens h).image _)).trans (Set.ncard_image_le (finiteGens h))

-- A cofinite example for Proposition 3.9. Every integer at least 16
-- belongs, and below 16 the positive elements are 8,9,10,12,13,14.
def exampleH : Set ℕ := {u | u=0 ∨ 8 ≤ u ∧ u ≠ 11 ∧ u ≠ 15}
def exampleDual : Set ℕ := {u | u=0 ∨ u=4 ∨ 8 ≤ u}

theorem exampleSG : IsNumericalSemigroup exampleH := by
  refine ⟨Or.inl rfl,?_,?_⟩
  · intro x hx y hy
    simp only [exampleH,Set.mem_ofPred_eq] at *
    omega
  apply (Set.finite_Iic 15).subset
  intro x hx
  have hh := hx.2
  simp only [exampleH,Set.mem_ofPred_eq] at hh
  rw [Set.mem_Iic]
  omega

theorem exampleIH (v : ℤ) :
    InH exampleH v ↔ v=0 ∨ 8 ≤ v ∧ v ≠ 11 ∧ v ≠ 15 := by
  constructor
  · rintro ⟨n,hn,rfl⟩
    simp only [exampleH,Set.mem_ofPred_eq] at hn
    omega
  intro hv
  refine ⟨v.toNat,?_,by omega⟩
  simp only [exampleH,Set.mem_ofPred_eq]
  omega

theorem exampleID (v : ℤ) : InH exampleDual v ↔ v=0 ∨ v=4 ∨ 8 ≤ v := by
  constructor
  · rintro ⟨n,hn,rfl⟩
    simp only [exampleDual,Set.mem_ofPred_eq] at hn
    omega
  intro hv
  refine ⟨v.toNat,?_,by omega⟩
  simp only [exampleDual,Set.mem_ofPred_eq]
  omega

theorem examplePF (v : ℤ) : v ∈ PF exampleH ↔ v=4 ∨ v=11 ∨ v=15 := by
  constructor
  · rintro ⟨hv,hh⟩
    have h₈ := hh 8 (by simp [exampleH]) (by decide)
    have h₉ := hh 9 (by simp [exampleH]) (by decide)
    have h₁₀ := hh 10 (by simp [exampleH]) (by decide)
    rw [exampleIH] at hv h₈ h₉ h₁₀
    omega
  intro hv
  refine ⟨by rw [exampleIH];omega,?_⟩
  intro n hn hp
  rw [exampleIH]
  simp only [exampleH,Set.mem_ofPred_eq] at hn
  omega

theorem exampleStar : HStar exampleH = exampleDual := by
  ext n
  rw [sgStar exampleSG,examplePF]
  simp only [exampleH,exampleDual,Set.mem_ofPred_eq]
  omega

theorem exampleDPF (v : ℤ) : v ∈ PF exampleDual ↔ v=5 ∨ v=6 ∨ v=7 := by
  constructor
  · rintro ⟨hv,hh⟩
    have h₄ := hh 4 (by simp [exampleDual]) (by decide)
    have h₉ := hh 9 (by simp [exampleDual]) (by decide)
    rw [exampleID] at hv h₄ h₉
    omega
  intro hv
  refine ⟨by rw [exampleID];omega,?_⟩
  intro n hn hp
  rw [exampleID]
  simp only [exampleDual,Set.mem_ofPred_eq] at hn
  omega

theorem exampleEmb : EmbDim exampleH = 6 := by
  have he : MinGens exampleH = (↑({8,9,10,12,13,14} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [MinGens,exampleH,Set.mem_ofPred_eq,Finset.mem_coe,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hp,hn⟩
      have ha := hn 8 (by omega) (x-8)
      have hb := hn 9 (by omega) (x-9)
      omega
    intro hx
    exact ⟨by omega,by omega,fun a ha b hb he => by omega⟩
  rw [EmbDim,he,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  decide

theorem exampleGenus : Genus exampleH = 9 := by
  have he : Gaps exampleH = (↑({1,2,3,4,5,6,7,11,15} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Gaps,exampleH,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [Genus,he,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  decide

theorem exampleFrob : Frobenius exampleH = 15 := by
  have hx : 15 ∈ Gaps exampleH := by simp [Gaps,exampleH]
  refine le_antisymm (csSup_le ⟨15,hx⟩ ?_) (le_csSup (sgGaps exampleSG).bddAbove hx)
  intro x h
  simp only [Gaps,exampleH,Set.mem_ofPred_eq] at h
  omega

theorem exampleMult : Mult exampleH = 8 := by
  have h := sgMult exampleSG
  refine le_antisymm (sgMin (by simp [exampleH]) (by decide)) ?_
  simp only [exampleH,Set.mem_ofPred_eq] at h ⊢
  omega

theorem exampleType : TypeH exampleH = 3 := by
  have he : PF exampleH = (↑({4,11,15} : Finset ℤ) : Set ℤ) := by
    ext z
    simp only [examplePF,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  rw [TypeH,he,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  decide

theorem exampleDualType : TypeH (HStar exampleH) = 3 := by
  have he : PF exampleDual = (↑({5,6,7} : Finset ℤ) : Set ℤ) := by
    ext z
    simp only [exampleDPF,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  rw [exampleStar,TypeH,he,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  decide

-- The lower bound would require 6+1 ≤ 3+3.
theorem refute_claim_9 : ¬ Audit.A7320.claim_9 := by
  intro h
  have hne : exampleH ≠ Set.univ :=
    (Set.ne_univ_iff_exists_notMem _).mpr ⟨1,by simp [exampleH]⟩
  have ha : IsAlmostSymmetric exampleH := by
    rw [IsAlmostSymmetric,exampleGenus,exampleFrob,exampleType]
    decide
  have hl := (h exampleH exampleSG hne ha (by rw [exampleEmb,exampleMult];decide)).1.1
  rw [exampleEmb,exampleType,exampleDualType] at hl
  omega

end Sub.S8210
