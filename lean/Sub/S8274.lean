import Mathlib
import Audit.A7320

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8274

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

theorem prove_claim_1 : Audit.A7320.claim_1 := by
  intro H h hn
  exact sgInequality h hn

-- Choose representatives in the positive ideal M: m represents
-- residue zero. There is at most one choice per residue class.
noncomputable def positiveAp (H : Set ℕ) :=
  {x | x ∈ H ∧ x ≠ 0 ∧ ∀ y ∈ H, y ≠ 0 → x ≠ Mult H+y}

theorem positiveFinite (h : IsNumericalSemigroup H) : (positiveAp H).Finite := by
  apply (Set.finite_Iic (Frobenius H+Mult H)).subset
  intro x hx
  rw [Set.mem_Iic]
  by_contra! hh
  exact hx.2.2 (x-Mult H) (sgBeyond h (by omega)) (by omega) (by omega)

theorem genPositive (h : IsNumericalSemigroup H) : MinGens H ⊆ positiveAp H := by
  intro x hx
  refine ⟨hx.1,hx.2.1,?_⟩
  intro y hy hp he
  obtain ⟨hm,hm'⟩ := sgMult h
  exact (hx.2.2 _ hm _ hy he.symm).elim hm' hp

theorem addMultiples (h : IsNumericalSemigroup H) (hx : x ∈ H) (k : ℕ) :
    x+Mult H*k ∈ H := by
  induction k with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact h.2.1 _ ih _ (sgMult h).1

theorem positiveOrdered (h : IsNumericalSemigroup H) (hx : x ∈ positiveAp H)
    (hy : y ∈ positiveAp H) (he : x % Mult H = y % Mult H) : y ≤ x := by
  by_contra! hsmall
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hsmall.le).mp he
  cases k with
  | zero => simp at hk;omega
  | succ k =>
    rw [Nat.mul_succ] at hk
    have := hx.2.1
    exact hy.2.2 _ (addMultiples h hx.1 k) (by omega) (by omega)

theorem positiveSize (h : IsNumericalSemigroup H) :
    (positiveAp H).ncard ≤ Mult H := by
  rw [← Set.ncard_Iio_nat (Mult H)]
  apply Set.ncard_le_ncard_of_injOn (fun x => x % Mult H)
  · exact fun _ _ => Set.mem_Iio.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (sgMult h).2))
  intro x hx y hy he
  exact le_antisymm (positiveOrdered h hy hx he.symm) (positiveOrdered h hx hy he)

theorem noTranslation (h : IsNumericalSemigroup H) (ht : EmbDim H < Mult H) :
    ∃ x ∈ H, x ≠ 0 ∧ x - Mult H ∉ HStar H := by
  by_contra! he
  exact not_le.mpr ht (atLeastMult h he)

theorem typeGap (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ht : EmbDim H < Mult H) : TypeH H + 2 ≤ Mult H := by
  obtain ⟨mhm,mhp⟩ := sgMult h
  let Z := (fun p => p+Mult H) '' pfNat H
  have hs : Z ⊆ positiveAp H := by
    rintro _ ⟨p,hp,rfl⟩
    change p+Mult H ∈ positiveAp H
    have hv := hp.2 _ mhm mhp
    rw [← Nat.cast_add,castIn] at hv
    refine ⟨hv,by omega,?_⟩
    intro y hy _ he
    exact pfGap hp ((show y=p by omega) ▸ hy)
  have hz : Mult H ∉ Z := by
    rintro ⟨p,hp,he⟩
    have := sgPFpos h hn hp
    change p+Mult H=Mult H at he
    omega
  obtain ⟨x,hx,hx',hw⟩ := noTranslation h ht
  have hpx : x ∈ positiveAp H := by
    refine ⟨hx,hx',?_⟩
    intro y hy _ he
    exact hw (by rw [he,Nat.add_sub_cancel_left];exact sgInStar h hy)
  have hzx : x ∉ insert (Mult H) Z := by
    rintro (he|⟨p,hp,he⟩)
    · exact hw (by rw [he,Nat.sub_self];exact sgInStar h h.1)
    change p+Mult H=x at he
    exact hw (by rw [← he,Nat.add_sub_cancel];exact (sgStar h).mpr (Or.inr hp))
  have hsub : insert x (insert (Mult H) Z) ⊆ positiveAp H :=
    Set.insert_subset hpx (Set.insert_subset (genPositive h (multGenerator h)) hs)
  have hh := (Set.ncard_le_ncard hsub (positiveFinite h)).trans (positiveSize h)
  have hz' := (positiveFinite h).subset hs
  rw [Set.ncard_insert_of_notMem hzx (hz'.insert _),Set.ncard_insert_of_notMem hz hz'] at hh
  have hc : Z.ncard = TypeH H :=
    (Set.ncard_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)).trans (pfSize h hn)
  rw [hc] at hh
  exact hh

-- The single positive representative which is not a generator
-- is F+m. This uses the embedding dimension assumption essentially.
theorem positiveClassification (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (he : EmbDim H = Mult H-1) :
    positiveAp H = insert (Frobenius H+Mult H) (MinGens H) := by
  have hm := (sgMult h).2
  have hp : Frobenius H + Mult H ∈ positiveAp H := by
    refine ⟨sgBeyond h (by omega),by omega,?_⟩
    intro y hy _ hh
    exact sgFGap h hn ((show y=Frobenius H by omega) ▸ hy)
  have hg : Frobenius H + Mult H ∉ MinGens H := by
    intro h'
    have hl := atLeastMult h (fun _ hx hx' => generatorShift h hn ha h' hx hx')
    omega
  symm
  apply Set.eq_of_subset_of_ncard_le (Set.insert_subset hp (genPositive h)) _ (positiveFinite h)
  rw [Set.ncard_insert_of_notMem hg (finiteGens h)]
  rw [EmbDim,Nat.card_coe_set_eq] at he
  have := positiveSize h
  omega

theorem sumShift (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (he : EmbDim H = Mult H-1)
    (hx : x ∈ H) (hx' : x ≠ 0) (hy : y ∈ H) (hy' : y ≠ 0) :
    x+y=Frobenius H+Mult H ∨ ∃ w ∈ H, w ≠ 0 ∧ x+y=Mult H+w := by
  by_cases hp : x+y ∈ positiveAp H
  · rw [positiveClassification h hn ha he] at hp
    rcases hp with hp|hp
    · exact Or.inl hp
    exact ((hp.2.2 _ hx _ hy rfl).elim hx' hy').elim
  right
  by_contra! hf
  exact hp ⟨h.2.1 _ hx _ hy,by omega,hf⟩

theorem dualShift (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (he : EmbDim H = Mult H-1)
    (hx : x ∈ H) (hx' : x ≠ 0) (hy : y ∈ HStar H) (hy' : y ≠ 0) :
    x+y-Mult H ∈ HStar H := by
  have hp := sgMin hx hx'
  rintro v ⟨⟨u,hu,rfl⟩,hu'⟩
  refine ⟨?_,by omega⟩
  rw [← Nat.cast_add,castIn]
  rcases sumShift h hn ha he hx hx' hu (by omega) with hh|⟨w,hw,hw',hh⟩
  · exact sgBeyond h (by omega)
  rw [show x+y-Mult H+u = y+w by omega]
  have ht := (hy w ⟨castIn.mpr hw,by omega⟩).1
  rwa [← Nat.cast_add,castIn] at ht

theorem recoverGap (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (ha : IsAlmostSymmetric H) (he : EmbDim H = Mult H-1)
    (ht : EmbDim H < Mult H) (hu : x ∉ HStar (HStar H)) :
    Frobenius (HStar H) - x ∈ HStar H := by
  have hy : ∃ y ∈ HStar H, y ≠ 0 ∧ x+y ∉ HStar H := by
    by_contra! hf
    apply hu
    rintro z ⟨⟨y,hy,rfl⟩,hy'⟩
    rw [← Nat.cast_add]
    exact ⟨castIn.mpr (hf _ hy (by omega)),by omega⟩
  obtain ⟨y,hy,hy',hbad⟩ := hy
  have hle := sgStarGapBound h hbad
  have hm := (sgMult h).2
  have hv := (sgCriterion h hn).mp ha _ hbad
  have hF := sgStarF h hn (nontrivialStar h ht)
  have he' := dualShift h hn ha he hv (by omega) hy hy'
  rwa [show Frobenius H-(x+y)+y-Mult H = Frobenius (HStar H)-x by omega] at he'

-- Direct argument for Corollary 3.10. No general lower bound
-- on the sum of the two types is assumed.
theorem prove_claim_10 : Audit.A7320.claim_10 := by
  intro H h hn ha he
  have hm := (sgMult h).2
  have ht : EmbDim H < Mult H := by omega
  have hv := nontrivialStar h ht
  have hs := (sgCriterion (sgStarSemi h) hv).mpr (fun _ hu => recoverGap h hn ha he ht hu)
  have hsum := ((starSymmetry h hn hv).1 ha).mp hs
  have hh := typeGap h hn ht
  exact ⟨hs,by omega⟩

theorem symmetricType (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (hs : IsSymmetric H) : TypeH H = 1 := by
  have he : PF H = {(Frobenius H:ℤ)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,he⟩ := (hs z).resolve_left hz.1
      by_cases ha' : a=0
      · rw [Set.mem_singleton_iff]
        omega
      have hh := hz.2 a ha ha'
      rw [show z+a = (Frobenius H:ℤ) by omega,castIn] at hh
      exact (sgFGap h hn hh).elim
    rintro rfl
    exact sgFPF h hn
  rw [TypeH,he,Nat.card_coe_set_eq,Set.ncard_singleton]

theorem symmetricAlmost (h : IsNumericalSemigroup H) (hn : H ≠ Set.univ)
    (hs : IsSymmetric H) : IsAlmostSymmetric H := by
  apply (sgCriterion h hn).mpr
  intro u hu
  have hg := sgStarGaps h hu
  obtain ⟨a,ha,he⟩ := (hs u).resolve_left (fun e => hg (castIn.mp e))
  exact (show a=Frobenius H-u by omega) ▸ ha

theorem prove_claim_11 : Audit.A7320.claim_11 := by
  intro H h hn hs ht
  have ha := symmetricAlmost h hn hs
  constructor
  · exact prove_claim_10 H h hn ha
  rintro ⟨he,_⟩
  have hsum := ((starSymmetry h hn (nontrivialStar h ht)).1 ha).mp he
  have hh := symmetricType h hn hs
  have hu := (validUpperBounds h hn ha ht).2
  omega

-- A sum of k points in an interval is characterized by the same
-- inequalities with endpoints multiplied by k. For the converse,
-- take k copies of the average.
theorem closureOpen (L U r : ℝ) :
    r ∈ AddSubmonoid.closure (Set.Ioo L U) ↔
      r=0 ∨ ∃ k : ℕ, k*L < r ∧ r < k*U := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr ⟨1,by simpa using Set.mem_Ioo.mp hx⟩
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl|⟨k,hk,hk'⟩
      · simpa using hy
      rcases hy with rfl|⟨j,hj,hj'⟩
      · rw [add_zero];exact Or.inr ⟨k,hk,hk'⟩
      exact Or.inr ⟨k+j,by rw [Nat.cast_add,add_mul,add_mul];exact ⟨add_lt_add hk hj,add_lt_add hk' hj'⟩⟩
  rintro (rfl|⟨k,hk,hk'⟩)
  · exact AddSubmonoid.zero_mem _
  have hn : k ≠ 0 := by intro he;subst k;simp at hk hk';linarith
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr : r/k ∈ Set.Ioo L U := ⟨(lt_div_iff₀' hp).mpr hk,(div_lt_iff₀' hp).mpr hk'⟩
  have ht := (AddSubmonoid.closure (Set.Ioo L U)).nsmul_mem
    (AddSubmonoid.subset_closure hr) k
  rwa [nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at ht

theorem closureClosed (L U r : ℝ) :
    r ∈ AddSubmonoid.closure (Set.Icc L U) ↔
      ∃ k : ℕ, k*L ≤ r ∧ r ≤ k*U := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx => exact ⟨1,by simpa using Set.mem_Icc.mp hx⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k,hk,hk'⟩ := hx
      obtain ⟨j,hj,hj'⟩ := hy
      exact ⟨k+j,by rw [Nat.cast_add,add_mul,add_mul];exact ⟨add_le_add hk hj,add_le_add hk' hj'⟩⟩
  rintro ⟨k,hk,hk'⟩
  by_cases hn : k=0
  · subst k
    simp at hk hk'
    rw [le_antisymm hk' hk]
    exact AddSubmonoid.zero_mem _
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr : r/k ∈ Set.Icc L U := ⟨(le_div_iff₀' hp).mpr hk,(div_le_iff₀' hp).mpr hk'⟩
  have ht := (AddSubmonoid.closure (Set.Icc L U)).nsmul_mem
    (AddSubmonoid.subset_closure hr) k
  rwa [nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at ht

variable {a b : ℕ}

noncomputable def opened (a b : ℕ) := SReal (Set.Ioo ((b:ℝ)/a) ((b:ℝ)/(a-1)))
noncomputable def closedS (a b : ℕ) := SReal (Set.Icc ((b:ℝ)/a) ((b:ℝ)/(a-1)))

theorem openedIff (ha : 2 ≤ a) :
    n ∈ opened a b ↔ n=0 ∨ ∃ k : ℕ, b*k < a*n ∧ (a-1)*n < b*k := by
  have ha' : (1:ℝ)<a := by exact_mod_cast ha
  rw [opened,SReal,Set.mem_ofPred_eq,closureOpen,Nat.cast_eq_zero]
  apply or_congr Iff.rfl
  apply exists_congr
  intro k
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by linarith : (0:ℝ)<a),
    lt_div_iff₀ (by linarith : (0:ℝ)<a-1),mul_comm (k:ℝ),mul_comm (n:ℝ),mul_comm (n:ℝ),
    show (a:ℝ)-1 = ((a-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]]
  norm_cast

theorem closedIff (ha : 2 ≤ a) :
    n ∈ closedS a b ↔ ∃ k : ℕ, b*k ≤ a*n ∧ (a-1)*n ≤ b*k := by
  have ha' : (1:ℝ)<a := by exact_mod_cast ha
  rw [closedS,SReal,Set.mem_ofPred_eq,closureClosed]
  apply exists_congr
  intro k
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ)<a),
    le_div_iff₀ (by linarith : (0:ℝ)<a-1),mul_comm (k:ℝ),mul_comm (n:ℝ),mul_comm (n:ℝ),
    show (a:ℝ)-1 = ((a-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]]
  norm_cast

theorem openGap (ha : 2 ≤ a) (hb : a ≤ b) : b ∉ opened a b := by
  intro h
  rcases (openedIff ha).mp h with hv|⟨k,hk,hk'⟩
  · omega
  rw [mul_comm b k] at hk hk'
  have hp : 0 < b := by omega
  have := (Nat.mul_lt_mul_right hp).mp hk
  have := (Nat.mul_lt_mul_right hp).mp hk'
  omega

-- A point excluded from the closed interval semigroup has a strictly
-- interior complement b-n. Adding this complement would hit the gap b.
theorem complementOpen (ha : 2 ≤ a) (hb : a ≤ b) (hx : n ∉ closedS a b) :
    n < b ∧ b-n ∈ opened a b := by
  let k := a*n/b
  have hp : 0 < b := by omega
  have hv : b*k ≤ a*n := Nat.mul_div_le _ _
  have h₁ : b*k < (a-1)*n := by
    by_contra! hh
    exact hx ((closedIff ha).mpr ⟨k,hv,hh⟩)
  have h₂ : a*n < b*k+b := by
    have hr := Nat.mod_lt (a*n) hp
    have he : b*k + a*n%b = a*n := Nat.div_add_mod _ _
    omega
  have he : (a-1)*n+n = a*n := by rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  have hn : n < b := by omega
  refine ⟨hn,(openedIff ha).mpr (Or.inr ⟨a-(k+1),?_⟩)⟩
  have h₃ : a*n < a*b := Nat.mul_lt_mul_of_pos_left hn (by omega)
  have h₄ : (a-1)*n < (a-1)*b := Nat.mul_lt_mul_of_pos_left hn (by omega)
  have h₅ : (a-1)*b+b = a*b := by rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  rw [Nat.mul_sub,Nat.mul_succ,mul_comm b a,Nat.mul_sub,Nat.mul_sub]
  omega

theorem addInterior (ha : 2 ≤ a) (hx : x ∈ closedS a b) (hy : y ∈ opened a b) (hp : y ≠ 0) :
    x+y ∈ opened a b := by
  obtain ⟨i,hi,hi'⟩ := (closedIff ha).mp hx
  obtain ⟨j,hj,hj'⟩ := ((openedIff ha).mp hy).resolve_left hp
  apply (openedIff ha).mpr
  right
  exact ⟨i+j,by rw [Nat.mul_add,Nat.mul_add,Nat.mul_add];omega⟩

theorem prove_claim_12 : Audit.A7320.claim_12 := by
  intro a b ha hb
  change HStar (opened a b) = closedS a b
  ext n
  constructor
  · intro h
    by_contra hx
    obtain ⟨hn,ho⟩ := complementOpen ha hb hx
    have hh := (h ((b-n:ℕ):ℤ) ⟨castIn.mpr ho,by omega⟩).1
    rw [← Nat.cast_add,castIn,Nat.add_sub_of_le hn.le] at hh
    exact openGap ha hb hh
  rintro hx _ ⟨⟨y,hy,rfl⟩,hp⟩
  rw [← Nat.cast_add]
  exact ⟨castIn.mpr (addInterior ha hx hy (by omega)),by omega⟩

end Sub.S8274
