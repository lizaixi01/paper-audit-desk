import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8246

open Audit.A3749

open Finset
open scoped Pointwise

variable {α β : Type} [DecidableEq β] {U : Finset α} {V : Finset β}

def fiberOf (U : Finset α) (f : α → β) (b : β) := U.filter (fun a => f a = b)

theorem totalBound (U : Finset α) (f : α → β) (V : Finset β) :
    ∑ y ∈ V, ((fiberOf U f y).card:ℝ) ≤ (U.card:ℝ) := by
  rw [← Nat.cast_sum]
  unfold fiberOf
  rw [sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem manyFibers (f : α → β) {t : ℝ} (h : ∀ y ∈ V, t ≤ ((fiberOf U f y).card:ℝ)) :
    (V.card:ℝ) * t ≤ (U.card:ℝ) := by
  have hs := (sum_le_sum h).trans (totalBound U f V)
  rwa [sum_const,nsmul_eq_mul] at hs

variable {B : Finset α} {f g : α × α → β} {t : ℝ}

noncomputable def lowValues (B : Finset α) (f : α × α → β) (t : ℝ) :=
  ((B ×ˢ B).image f).filter (fun v => ((fiberOf (B ×ˢ B) f v).card:ℝ) < t)

noncomputable def lowRow (B : Finset α) (f : α × α → β) (t : ℝ) (x : α) :=
  B.filter (fun z => f (x,z) ∈ lowValues B f t)

noncomputable def regular (B : Finset α) (f : α × α → β) (t : ℝ) :=
  B.filter (fun x => ((lowRow B f t x).card:ℝ) ≤ B.card/4)

theorem lowTotal (B : Finset α) (f : α × α → β) (ht : 0 ≤ t) :
    ∑ x ∈ B, ((lowRow B f t x).card:ℝ) ≤ (((B ×ˢ B).image f).card:ℝ)*t := by
  let V := lowValues B f t
  have hh : ∀ y ∈ V, ((fiberOf (B ×ˢ B) f y).card:ℝ) ≤ t :=
    fun _ hy => (mem_filter.mp hy).2.le
  have hs := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at hs
  unfold fiberOf at hs
  rw [sum_card_fiberwise_eq_card_filter,card_filter,sum_product] at hs
  apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le _ _)) ht))
  rw [← Nat.cast_sum]
  exact le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (sum_congr rfl fun _ _ => card_filter _ _))

-- At most a quarter of the rows lose more than a quarter of their
-- entries when values with fewer than t representations are removed.
theorem regularSize [DecidableEq α] (hb : B.Nonempty) (ht : 0 ≤ t)
    (hs : (((B ×ˢ B).image f).card:ℝ)*t ≤ (B.card:ℝ)^2/16) :
    3*(B.card:ℝ)/4 ≤ (regular B f t).card := by
  let C := regular B f t
  have hc : C ⊆ B := filter_subset _ _
  have hr : ∀ x ∈ B \ C, (B.card:ℝ)/4 ≤ (lowRow B f t x).card := by
    intro x hx
    have hv := mem_sdiff.mp hx
    exact le_of_not_gt (fun he => hv.2 (mem_filter.mpr ⟨hv.1,he.le⟩))
  have hl := (sum_le_sum hr).trans
    ((sum_le_sum_of_subset_of_nonneg (sdiff_subset : B \ C ⊆ B)
      (fun _ _ _ => Nat.cast_nonneg _)).trans ((lowTotal B f ht).trans hs))
  rw [sum_const,nsmul_eq_mul] at hl
  have hp : (0:ℝ) < B.card := Nat.cast_pos.mpr hb.card_pos
  have he : ((B \ C).card:ℝ) + C.card = B.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hc
  change 3*(B.card:ℝ)/4 ≤ C.card
  apply le_of_mul_le_mul_right _ hp
  nlinarith [congrArg (fun a : ℝ => a*B.card) he]

theorem richEntry {x z : α} (hx : x ∈ B) (hz : z ∈ B) (h : z ∉ lowRow B f t x) :
    t ≤ ((fiberOf (B ×ˢ B) f (f (x,z))).card:ℝ) := by
  by_contra! he
  exact h (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨mem_image.mpr
    ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,rfl⟩,he⟩⟩)

variable [DecidableEq α] {x y z : α}

def blocks (B : Finset α) (f g : α × α → β) (x y z : α) :=
  fiberOf (B ×ˢ B) f (f (x,z)) ×ˢ fiberOf (B ×ˢ B) g (g (y,z))

def pool (B : Finset α) (f g : α × α → β) (x y : α) := B.biUnion (blocks B f g x y)

theorem poolData {p : (α × α) × (α × α)} (hp : p ∈ pool B f g x y) :
    p.1.1 ∈ B ∧ p.1.2 ∈ B ∧ p.2.1 ∈ B ∧ p.2.2 ∈ B ∧
    ∃ z ∈ B, f p.1 = f (x,z) ∧ g p.2 = g (y,z) := by
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp hp
  simp only [blocks,fiberOf,mem_product,mem_filter] at h
  exact ⟨h.1.1.1,h.1.1.2,h.2.1.1,h.2.1.2,z,hz,h.1.2,h.2.2⟩

-- Common choices of z give disjoint families of pairs of representations.
theorem poolSize (hx : x ∈ regular B f t) (hy : y ∈ regular B g t)
    (hi : Function.Injective fun z => f (x,z)) (ht : 0 ≤ t) :
    (B.card:ℝ)/2 * t^2 ≤ (pool B f g x y).card := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  let U := lowRow B f t x ∪ lowRow B g t y
  let J := B \ U
  have hu : U ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
  have hj : (B.card:ℝ)/2 ≤ J.card := by
    have he : (J.card:ℝ) + U.card = B.card := by exact_mod_cast card_sdiff_add_card_eq_card hu
    have hh : (U.card:ℝ) ≤ (lowRow B f t x).card + ((lowRow B g t y).card:ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  have hsub : J.biUnion (blocks B f g x y) ⊆ pool B f g x y := by
    intro w hw
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hi'⟩
  have hd : (↑J : Set α).PairwiseDisjoint (blocks B f g x y) := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    intro p ha hb
    have h₁ := (mem_filter.mp (mem_product.mp ha).1).2
    have h₂ := (mem_filter.mp (mem_product.mp hb).1).2
    exact hn (hi (h₁.symm.trans h₂))
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hsub))
  rw [card_biUnion hd,Nat.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_right hj (sq_nonneg t))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hb,hv⟩ := mem_sdiff.mp hi
  have hs := richEntry (f:=f) (t:=t) hx hb (fun hw => hv (mem_union_left _ hw))
  have hr := richEntry (f:=g) (t:=t) hy hb (fun hw => hv (mem_union_right _ hw))
  rw [blocks,card_product,Nat.cast_mul,pow_two]
  exact mul_le_mul hs hr ht (Nat.cast_nonneg _)

variable {F : Type} [Field F] [DecidableEq F] {A C D : Finset F} {R : ℝ}

structure TwoSmall (A : Finset F) (R : ℝ) : Prop where
  present : A.Nonempty
  nz : ∀ x ∈ A, x ≠ 0
  two : 2 ≤ R
  sum : ((A+A).card:ℝ) ≤ R*A.card
  prod : ((A*A).card:ℝ) ≤ R*A.card

theorem TwoSmall.pos (h : TwoSmall A R) : 0 < R := by linarith [h.two]
theorem TwoSmall.count (h : TwoSmall A R) : 0 < (A.card:ℝ) := Nat.cast_pos.mpr h.present.card_pos

-- Pass to the unit group for the multiplicative size estimates.
variable [Fintype F]

def asUnits (A : Finset F) := (univ : Finset Fˣ).filter (fun u => u.val ∈ A)

theorem TwoSmall.unitsMem (h : TwoSmall A R) {a : F} (ha : a ∈ A) :
    Units.mk0 a (h.nz _ ha) ∈ asUnits A := mem_filter.mpr ⟨mem_univ _,ha⟩

theorem TwoSmall.unitsSize (h : TwoSmall A R) : (asUnits A).card = A.card := by
  have he : (asUnits A).image Units.val = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hu).2
    intro ha
    exact mem_image.mpr ⟨_,h.unitsMem ha,rfl⟩
  rw [← card_image_of_injective _ Units.val_injective,he]

theorem TwoSmall.unitsGrowth (h : TwoSmall A R) (m : ℕ) :
    (((asUnits A)^m / asUnits A).card:ℝ) ≤ R^(m+1)*A.card := by
  have hp := h.count
  have hc : (asUnits A).Nonempty := card_pos.mp (by rw [h.unitsSize];exact h.present.card_pos)
  have hs : ((asUnits A * asUnits A).image Units.val) ⊆ A*A := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hu
    exact mem_mul.mpr ⟨_,(mem_filter.mp ha).2,_,(mem_filter.mp hb).2,rfl⟩
  have ht := card_le_card hs
  rw [card_image_of_injective _ Units.val_injective] at ht
  have hk := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_pow_div_pow_mul hc (asUnits A) m 1)
  push_cast at hk
  rw [pow_one,h.unitsSize] at hk
  have he : ((asUnits A * asUnits A).card:ℝ) / A.card ≤ R :=
    (div_le_iff₀ hp).mpr ((Nat.cast_le.mpr ht).trans h.prod)
  exact hk.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) hp.le)

theorem TwoSmall.ratio (h : TwoSmall A R) : ((A / A).card:ℝ) ≤ R^2*A.card := by
  have hs : A / A ⊆ (asUnits A / asUnits A).image Units.val := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hz
    exact mem_image.mpr ⟨_,mem_div.mpr ⟨_,h.unitsMem ha,_,h.unitsMem hb,rfl⟩,
      Units.val_div_eq_div_val _ _⟩
  have hu := h.unitsGrowth 1
  rw [pow_one] at hu
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans hu

def expanded (A : Finset F) := ((asUnits A)^3 / asUnits A).image Units.val

theorem TwoSmall.expandedBound (h : TwoSmall A R) :
    ((expanded A).card:ℝ) ≤ R^4*A.card :=
  (Nat.cast_le.mpr card_image_le).trans (h.unitsGrowth 3)

theorem TwoSmall.expandedMem (h : TwoSmall A R) {a b c d : F}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    a * (b*c/d) ∈ expanded A := by
  have hm : (Units.mk0 a (h.nz _ ha))*Units.mk0 b (h.nz _ hb)*Units.mk0 c (h.nz _ hc)
      ∈ asUnits A ^ 3 := by
    rw [pow_succ,sq]
    exact mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,h.unitsMem ha,_,h.unitsMem hb,rfl⟩,_,h.unitsMem hc,rfl⟩
  refine mem_image.mpr ⟨_,mem_div.mpr ⟨_,hm,_,h.unitsMem hd,rfl⟩,?_⟩
  rw [Units.val_div_eq_div_val,Units.val_mul,Units.val_mul]
  simp only [Units.val_mk0]
  ring

def addPair (p : F × F) := p.1+p.2
def mulPair (p : F × F) := p.1*p.2
def divPair (p : F × F) := p.1/p.2

omit [Fintype F] in
theorem addRange (A : Finset F) : (A ×ˢ A).image addPair = A+A := by
  ext z
  simp only [mem_image,Prod.exists,addPair,mem_add]
  aesop

omit [Fintype F] in
theorem mulRange (A : Finset F) : (A ×ˢ A).image mulPair = A*A := by
  ext z
  simp only [mem_image,Prod.exists,mulPair,mem_mul]
  aesop

omit [Fintype F] in
theorem divRange (A : Finset F) : (A ×ˢ A).image divPair = A/A := by
  ext z
  simp only [mem_image,Prod.exists,divPair,mem_div]
  aesop

noncomputable def firstSet (A : Finset F) (R : ℝ) := regular A addPair (A.card/R^5)

theorem regularEstimate {N L : ℝ} (hn : 0 ≤ N) (_hl : 0 ≤ L)
    (hr : 2 ≤ R) {m : ℕ} (hh : L ≤ R^m*N) :
    L*(N/R^(m+4)) ≤ N^2/16 := by
  have hp : 0 < R := by linarith
  have ht : (16:ℝ) ≤ R^4 := by
    exact (by norm_num : (16:ℝ)=2^4).trans_le (pow_le_pow_left₀ (by norm_num) hr _)
  calc
    _ ≤ (R^m*N)*(N/R^(m+4)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = N^2/R^4 := by rw [pow_add];field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg N) (by norm_num) ht

omit [Fintype F] in
theorem TwoSmall.firstBound (h : TwoSmall A R) :
    3*(A.card:ℝ)/4 ≤ (firstSet A R).card := by
  have hr := h.pos
  apply regularSize h.present (by positivity)
  rw [addRange]
  exact regularEstimate (m:=1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h.two (by rw [pow_one];exact h.sum)

abbrev Four (F : Type) := (F × F) × F × F

def fourSet (S : Finset F) := (S ×ˢ S) ×ˢ (S ×ˢ S)
def fourDiff (p : Four F) := addPair p.1 - addPair p.2
def scaleFour (u : F) (p : Four F) : Four F := ((p.1.1*u,p.1.2*u),p.2.1*u,p.2.2*u)

omit [DecidableEq F] [Fintype F] in
theorem scaleInjective {u : F} (hu : u ≠ 0) : Function.Injective (scaleFour u) := by
  rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨a',b'⟩,c',d'⟩ he
  simp only [scaleFour,Prod.mk.injEq] at he ⊢
  exact ⟨⟨mul_right_cancel₀ hu he.1.1,mul_right_cancel₀ hu he.1.2⟩,
    mul_right_cancel₀ hu he.2.1,mul_right_cancel₀ hu he.2.2⟩

noncomputable def largeDiffs (A : Finset F) (R : ℝ) :=
  univ.filter (fun z => (A.card:ℝ)/2 * ((A.card:ℝ)/R^5)^2 ≤
    ((fiberOf (fourSet (expanded A)) fourDiff z).card:ℝ))

-- Any difference from the first set, scaled by bc/d, has many
-- four-term representations in the small multiplicative enlargement.
theorem TwoSmall.scaledDiff (h : TwoSmall A R) {a e b c d : F}
    (ha : a ∈ firstSet A R) (he : e ∈ firstSet A R)
    (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    (a-e)*(b*c/d) ∈ largeDiffs A R := by
  have hr := h.pos
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  apply (poolSize ha he (fun _ _ h => add_left_cancel h) (by positivity)).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (scaleFour (b*c/d))
  · intro p hp
    obtain ⟨hp₁,hp₂,hp₃,hp₄,z,_,ha',he'⟩ := poolData hp
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨mem_product.mpr ⟨h.expandedMem hp₁ hb hc hd,h.expandedMem hp₂ hb hc hd⟩,
        mem_product.mpr ⟨h.expandedMem hp₃ hb hc hd,h.expandedMem hp₄ hb hc hd⟩⟩
    simp only [fourDiff,addPair,scaleFour] at ha' he' ⊢
    linear_combination (b*c/d)*ha' - (b*c/d)*he'
  exact (scaleInjective (div_ne_zero (mul_ne_zero (h.nz _ hb) (h.nz _ hc)) (h.nz _ hd))).injOn

theorem TwoSmall.largeBound (h : TwoSmall A R) :
    ((largeDiffs A R).card:ℝ) ≤ R^27*A.card := by
  have hA := h.count
  have hr := h.pos
  let t := (A.card:ℝ)/2*((A.card:ℝ)/R^5)^2
  have hp : 0 < t := by unfold t;positivity
  apply le_of_mul_le_mul_right _ hp
  have hf : ∀ z ∈ largeDiffs A R, t ≤ ((fiberOf (fourSet (expanded A)) fourDiff z).card:ℝ) :=
    fun _ hz => (mem_filter.mp hz).2
  apply (manyFibers fourDiff hf).trans
  calc
    ((fourSet (expanded A)).card:ℝ) = ((expanded A).card:ℝ)^4 := by
      simp only [fourSet,card_product,Nat.cast_mul]
      ring
    _ ≤ (R^4*A.card)^4 := pow_le_pow_left₀ (by positivity) h.expandedBound _
    _ = (2*R^26*A.card)*t := by unfold t;field_simp
    _ ≤ (R*R^26*A.card)*t := by gcongr;exact h.two
    _ = _ := by ring

noncomputable def secondSet (C : Finset F) (R : ℝ) :=
  regular C mulPair (C.card/R^7) ∩ regular C divPair (C.card/R^7)

omit [Fintype F] in
theorem secondSub (C : Finset F) (R : ℝ) : secondSet C R ⊆ C :=
  fun _ hx => (mem_filter.mp (mem_inter.mp hx).1).1

theorem TwoSmall.secondBound (h : TwoSmall A R) (hs : C ⊆ A)
    (hc : 3*(A.card:ℝ)/4 ≤ C.card) :
    (C.card:ℝ)/2 ≤ (secondSet C R).card := by
  have hr := h.pos
  have hp : 0 < (C.card:ℝ) := by linarith [h.count]
  have hn : C.Nonempty := card_pos.mp (Nat.cast_pos.mp hp)
  have hb : (A.card:ℝ) ≤ R*C.card := by nlinarith [h.two]
  have hm := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (mul_subset_mul hs hs))
  have hd := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (div_subset_div hs hs))
  have he : R^2 * A.card ≤ R^3*C.card := by
    rw [show (3:ℕ) = 2+1 by decide,pow_succ R 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hu : ((C*C).card:ℝ) ≤ R^3*C.card := by
    apply (hm.trans h.prod).trans
    exact (mul_le_mul_of_nonneg_right (by nlinarith [h.two] : R ≤ R^2) h.count.le).trans he
  let t := (C.card:ℝ)/R^7
  have ht : 0 ≤ t := by unfold t;positivity
  have hm' : 3*(C.card:ℝ)/4 ≤ (regular C mulPair t).card := by
    apply regularSize hn ht
    rw [mulRange]
    exact regularEstimate (m:=3) hp.le (Nat.cast_nonneg _) h.two hu
  have hd' : 3*(C.card:ℝ)/4 ≤ (regular C divPair t).card := by
    apply regularSize hn ht
    rw [divRange]
    exact regularEstimate (m:=3) hp.le (Nat.cast_nonneg _) h.two ((hd.trans h.ratio).trans he)
  have hsub : regular C mulPair t ∪ regular C divPair t ⊆ C :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hle : (regular C mulPair t).card + (regular C divPair t).card ≤
      (secondSet C R).card + C.card := by
    rw [← card_inter_add_card_union]
    exact Nat.add_le_add_left (card_le_card hsub) _
  have hh := (Nat.cast_le (α:=ℝ)).mpr hle
  push_cast at hh
  linarith

-- If pq = xz and r/s = y/z, then pqr/s = xy. Telescope the
-- difference pqr/s - cd by replacing p,q,r with c,d,s in that order.
def telescope (c d : F) (w : Four F) : Four F :=
  (((w.1.1-c)*(w.1.2*w.2.1/w.2.2),(w.1.2-d)*(c*w.2.1/w.2.2)),
    (w.2.1-w.2.2)*(c*d/w.2.2),w.2.2)

def firstThree (w : Four F) := w.1.1 + w.1.2 + w.2.1
def carrierFour (D C : Finset F) := (D ×ˢ D) ×ˢ (D ×ˢ C)

omit [Fintype F] [DecidableEq F] in
theorem telescopeValue {a b c d p q r s z : F} (hs : s ≠ 0) (hz : z ≠ 0)
    (he : p*q = a*z) (he' : r/s=b/z) :
    firstThree (telescope c d ((p,q),r,s)) = a*b-c*d := by
  calc
    _ = p*q*(r/s)-c*d := by
      unfold firstThree telescope
      dsimp only
      field_simp
      ring
    _ = _ := by rw [he,he'];field_simp

omit [Fintype F] [DecidableEq F] in
theorem recoverFactors {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) {w w' : Four F}
    (hq : w.1.2 ≠ 0) (hr : w.2.1 ≠ 0) (hs : w.2.2 ≠ 0)
    (he : telescope c d w = telescope c d w') : w=w' := by
  rcases w with ⟨⟨p,q⟩,r,s⟩
  rcases w' with ⟨⟨p',q'⟩,r',s'⟩
  simp only [telescope,Prod.mk.injEq] at he
  dsimp only at hq hr hs
  obtain ⟨⟨h₁,h₂⟩,h₃,rfl⟩ := he
  have e₃ : r=r' := sub_left_inj.mp (mul_right_cancel₀ (div_ne_zero (mul_ne_zero hc hd) hs) h₃)
  subst r'
  have e₂ : q=q' := sub_left_inj.mp (mul_right_cancel₀ (div_ne_zero (mul_ne_zero hc hr) hs) h₂)
  subst q'
  have e₁ : p=p' := sub_left_inj.mp (mul_right_cancel₀ (div_ne_zero (mul_ne_zero hq hr) hs) h₁)
  subst p'
  rfl

theorem TwoSmall.manyProducts (h : TwoSmall A R)
    {a b c d : F} (ha : a ∈ secondSet (firstSet A R) R) (hb : b ∈ secondSet (firstSet A R) R)
    (hc : c ∈ secondSet (firstSet A R) R) (hd : d ∈ secondSet (firstSet A R) R) :
    ((firstSet A R).card:ℝ)/2 * (((firstSet A R).card:ℝ)/R^7)^2 ≤
      ((fiberOf (carrierFour (largeDiffs A R) (firstSet A R)) firstThree (a*b-c*d)).card:ℝ) := by
  let C := firstSet A R
  have hs : C ⊆ A := filter_subset _ _
  have ha' := h.nz _ (hs (secondSub C R ha))
  have hc' := secondSub C R hc
  have hd' := secondSub C R hd
  have hr := h.pos
  have hi : Function.Injective (fun z => mulPair (a,z)) := mul_right_injective₀ ha'
  apply (poolSize (mem_inter.mp ha).1 (mem_inter.mp hb).2 hi (by positivity)).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (telescope c d)
  · intro w hw
    obtain ⟨hp,hq,hr,ht,z,hz,he,he'⟩ := poolData hw
    have h₁ := h.scaledDiff hp hc' (hs hq) (hs hr) (hs ht)
    have h₂ := h.scaledDiff hq hd' (hs hc') (hs hr) (hs ht)
    have h₃ := h.scaledDiff hr ht (hs hc') (hs hd') (hs ht)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,mem_product.mpr ⟨h₃,ht⟩⟩,?_⟩
    exact telescopeValue (h.nz _ (hs ht)) (h.nz _ (hs hz)) he he'
  intro w hw w' _ he
  obtain ⟨_,hq,hr,ht,_⟩ := poolData hw
  exact recoverFactors (h.nz _ (hs hc')) (h.nz _ (hs hd')) (h.nz _ (hs hq))
    (h.nz _ (hs hr)) (h.nz _ (hs ht)) he

noncomputable def chosen (A : Finset F) (R : ℝ) := secondSet (firstSet A R) R

omit [Fintype F] in
theorem chosenSub : chosen A R ⊆ A :=
  (secondSub _ _).trans (filter_subset _ _)

theorem TwoSmall.chosenSize (h : TwoSmall A R) :
    (A.card:ℝ) ≤ 4*(chosen A R).card := by
  have hh := h.secondBound (C:=firstSet A R) (filter_subset _ _) h.firstBound
  unfold chosen
  linarith [h.firstBound]

theorem volumeEstimate {N M D X Y : ℝ} (hr : 2 ≤ R) (hn : 0 < N)
    (hm : 3*N/4 ≤ M) (hx : M/2 ≤ X) (hd : 0 ≤ D) (hs : D ≤ R^27*N)
    (hy : Y * (M/2*(M/R^7)^2) ≤ D^3*M) : Y ≤ R^100*X := by
  have hR : 0 < R := by linarith
  have hM : 0 < M := by linarith
  have hX : 0 < X := by linarith
  have h₁ : N ≤ 2*M := by linarith
  have h₂ : M ≤ 2*X := by linarith
  have h₃ : (32:ℝ) ≤ R^5 :=
    (by norm_num : (32:ℝ) = 2^5).trans_le (pow_le_pow_left₀ (by norm_num) hr _)
  let t := M/2 * (M/R^7)^2
  have ht : 0 < t := by unfold t;positivity
  apply le_of_mul_le_mul_right _ ht
  apply hy.trans
  calc
    _ ≤ (R^27*(2*M))^3*M := by gcongr;exact hs.trans (by gcongr)
    _ = (16*R^95*M)*t := by unfold t;field_simp;ring
    _ ≤ (16*R^95*(2*X))*t := by gcongr
    _ = (32*R^95*X)*t := by ring
    _ ≤ (R^5*R^95*X)*t := by gcongr
    _ = _ := by ring

theorem TwoSmall.finalBound (h : TwoSmall A R) :
    let X := chosen A R
    (((X*X)-(X*X)).card:ℝ) ≤ R^100*X.card := by
  intro X
  let C := firstSet A R
  let D := largeDiffs A R
  let S := (X*X)-(X*X)
  have hu : ∀ z ∈ S, (C.card:ℝ)/2 * ((C.card:ℝ)/R^7)^2 ≤
      ((fiberOf (carrierFour D C) firstThree z).card:ℝ) := by
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_mul.mp hq
    exact h.manyProducts ha hb hc hd
  have hv := manyFibers firstThree hu
  have he : ((carrierFour D C).card:ℝ) = (D.card:ℝ)^3*C.card := by
    simp only [carrierFour,card_product,Nat.cast_mul]
    ring
  rw [he] at hv
  exact volumeEstimate h.two h.count h.firstBound
    (h.secondBound (filter_subset _ _) h.firstBound) (Nat.cast_nonneg _) h.largeBound hv

-- The additive and multiplicative selections above give the needed
-- subsets directly, without any all-elements representation hypothesis.
theorem selectSubset {K : ℝ} (ha : A.Nonempty) (hk : 1 ≤ K)
    (hs : ((A+A).card:ℝ) ≤ K*A.card) (hp : ((A*A).card:ℝ) ≤ K*A.card) :
    ∃ X ⊆ A, (A.card:ℝ) ≤ 8*X.card ∧
      (((X*X)-(X*X)).card:ℝ) ≤ (2*K)^100*X.card := by
  have hA := ha.card_pos
  by_cases he : A.card = 1
  · refine ⟨A,Subset.refl _,by rw [he];norm_num,?_⟩
    have hu : ((A*A)-(A*A)).card ≤ 1 := by
      apply (card_sub_le.trans (Nat.mul_le_mul card_mul_le card_mul_le)).trans
      rw [he]
    apply (Nat.cast_le.mpr hu).trans
    rw [he,Nat.cast_one,mul_one]
    exact one_le_pow₀ (by linarith)
  let B := A.erase 0
  have hs' : A.card ≤ 2*B.card := by
    unfold B
    by_cases hz : (0:F) ∈ A
    · have := card_erase_add_one hz
      omega
    rw [erase_eq_of_notMem hz]
    omega
  have hh : (A.card:ℝ) ≤ 2*B.card := by exact_mod_cast hs'
  have hb : B ⊆ A := erase_subset _ _
  have hbound : K*A.card ≤ 2*K*B.card := by nlinarith
  have hm : TwoSmall B (2*K) := by
    refine ⟨card_pos.mp (by omega),fun _ hx => (mem_erase.mp hx).1,by linarith,?_,?_⟩
    · exact (Nat.cast_le.mpr (card_le_card (add_subset_add hb hb))).trans (hs.trans hbound)
    exact (Nat.cast_le.mpr (card_le_card (mul_subset_mul hb hb))).trans (hp.trans hbound)
  exact ⟨chosen B (2*K),chosenSub.trans hb,by linarith [hm.chosenSize],hm.finalBound⟩

omit [Fintype F] in
theorem sameDifference (X : Finset F) : auditSub X X = X-X := by
  ext z
  simp only [auditSub,mem_image,Prod.exists,mem_sub]
  aesop

theorem prove_claim_7 : Audit.A3749.claim_7 := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, C = (2:ℝ)^100 := ⟨_,rfl⟩
  have hc : (100:ℝ) ≤ C := by rw [hC];norm_num
  have cp : 0 < C := by linarith only [hc]
  have hp8 : (0:ℝ) < 1/8 := by norm_num
  refine ⟨(1:ℝ)/8,C,hp8,cp,?_⟩
  intro q _ A K ha hs hp
  change (((A ×ˢ A).image addPair).card:ℝ) ≤ _ at hs
  change (((A ×ˢ A).image mulPair).card:ℝ) ≤ _ at hp
  rw [addRange] at hs
  rw [mulRange] at hp
  have hk : 1 ≤ K := by
    have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card_add_left (t:=A) ha)).trans hs
    have ht : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha.card_pos
    exact le_of_mul_le_mul_right (by rwa [one_mul]) ht
  obtain ⟨X,hX,hsize,hbound⟩ := selectSubset ha hk hs hp
  refine ⟨X,hX,?_,?_⟩
  · have hneg : K^(-C) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (neg_nonpos.mpr cp.le)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg
      (by norm_num : (0:ℝ) ≤ 1/8)) (Nat.cast_nonneg _))
    linarith only [hsize]
  rw [sameDifference]
  change ((((X ×ˢ X).image mulPair)-((X ×ˢ X).image mulPair)).card:ℝ) ≤ _
  rw [mulRange]
  apply hbound.trans
  rw [mul_pow]
  have hr := Real.rpow_le_rpow_of_exponent_le hk hc
  rw [Real.rpow_ofNat] at hr
  rw [← hC]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr cp.le) (Nat.cast_nonneg _)

open Finset
open scoped Pointwise

variable {F : Type} [Field F] [DecidableEq F] {A S T X Y : Finset F} {K : ℝ} {m n : ℕ} {x y : F}

structure SmallProd (A : Finset F) (K : ℝ) : Prop where
  unit : 1 ∈ A
  one : 1 ≤ K
  bound : (((A*A)-(A*A)).card:ℝ) ≤ K * A.card

theorem SmallProd.nonempty (h : SmallProd A K) : A.Nonempty := ⟨1,h.unit⟩

theorem SmallProd.base (h : SmallProd A K) : 1 ≤ 2*K := by linarith [h.one]

theorem SmallProd.sub (h : SmallProd A K) : A ⊆ A*A := by
  intro a ha
  exact mem_mul.mpr ⟨a,ha,1,h.unit,mul_one _⟩

theorem SmallProd.difference (h : SmallProd A K) :
    ((A-A).card:ℝ) ≤ K * A.card :=
  (Nat.cast_le.mpr (card_le_card (sub_subset_sub h.sub h.sub))).trans h.bound

-- Maintain a power of 2K as the bound on the number of translates.
-- Measuring S-A allows the centers to be chosen inside S itself.
def Thin (A : Finset F) (K : ℝ) (n : ℕ) (S : Finset F) : Prop :=
  ((S-A).card:ℝ) ≤ (2*K)^n * A.card

def Loose (A : Finset F) (K : ℝ) (n : ℕ) (S : Finset F) : Prop :=
  ∃ X : Finset F, (X.card:ℝ) ≤ (2*K)^n ∧ S ⊆ X + (A-A)

theorem Thin.mono (h : Thin A K n T) (hs : S ⊆ T) : Thin A K n S :=
  (Nat.cast_le.mpr (card_le_card (sub_subset_sub hs (Subset.refl A)))).trans h

theorem Thin.raise (h : Thin A K n T) (hk : 1 ≤ 2*K) (hn : n ≤ m) : Thin A K m T :=
  le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hn) (by positivity))

theorem Thin.centers (h : Thin A K n S) (ha : A.Nonempty) :
    ∃ X ⊆ S, (X.card:ℝ) ≤ (2*K)^n ∧ S ⊆ X + (A-A) := by
  have he : -A - -A = A-A := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_neg.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_neg.mp hv
      exact mem_sub.mpr ⟨b,hb,a,ha,(neg_sub_neg _ _).symm⟩
    intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨-v,mem_neg.mpr ⟨_,hv,rfl⟩,-u,mem_neg.mpr ⟨_,hu,rfl⟩,neg_sub_neg _ _⟩
  have hb : ((S + -A).card:ℝ) ≤ (2*K)^n * (-A).card := by
    rw [← sub_eq_add_neg,card_neg]
    exact h
  simpa only [he] using ruzsa_covering_add ha.neg hb

theorem Thin.loose (h : Thin A K n S) (ha : A.Nonempty) : Loose A K n S := by
  obtain ⟨X,_,hx,hs⟩ := h.centers ha
  exact ⟨X,hx,hs⟩

theorem SmallProd.prodThin (h : SmallProd A K) : Thin A K 1 (A*A) := by
  apply le_trans (Nat.cast_le.mpr (card_le_card (sub_subset_sub (Subset.refl (A*A)) h.sub)))
  apply h.bound.trans
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (by linarith [h.one]) (by positivity)

theorem SmallProd.pluennecke (h : SmallProd A K) (u v : ℕ) :
    ((u • A - v • A).card:ℝ) ≤ (2*K)^(u+v) * A.card := by
  have hp : (0:ℝ) < A.card := Nat.cast_pos.mpr h.nonempty.card_pos
  have hu := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A u v)
  push_cast at hu
  apply hu.trans
  have hd : ((A-A).card:ℝ) / A.card ≤ 2*K :=
    ((div_le_iff₀ hp).mpr h.difference).trans (by linarith [h.one])
  gcongr

theorem SmallProd.double (h : SmallProd A K) : Thin A K 5 ((A-A)+(A-A)) := by
  have hs : ((A-A)+(A-A))-A ⊆ (2:ℕ) • A - (3:ℕ) • A := by
    rw [show (3:ℕ) = 2+1 by decide,add_smul,one_smul,two_smul]
    intro z hz
    obtain ⟨s,hs,e,he,rfl⟩ := mem_sub.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hs
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hu
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hv
    exact mem_sub.mpr ⟨a+c,mem_add.mpr ⟨_,ha,_,hc,rfl⟩,b+d+e,
      mem_add.mpr ⟨_,mem_add.mpr ⟨_,hb,_,hd,rfl⟩,_,he,rfl⟩,by ring⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (h.pluennecke 2 3)

theorem Thin.translate (h : Thin A K n S) (hx : (X.card:ℝ) ≤ (2*K)^m) :
    Thin A K (m+n) (X+S) := by
  have hs : X+S-A ⊆ X+(S-A) := by
    intro z hz
    obtain ⟨s,hs,a,ha,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_add.mp hs
    exact mem_add.mpr ⟨_,hx,_,mem_sub.mpr ⟨_,hu,_,ha,rfl⟩,by ring⟩
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_add_le)
  rw [Nat.cast_mul] at hc
  apply hc.trans
  rw [pow_add,mul_assoc]
  exact mul_le_mul hx h (by positivity) ((Nat.cast_nonneg _).trans hx)

theorem smallJoin {α : Type} {X Y Z : Finset α} (hx : (X.card:ℝ) ≤ (2*K)^m)
    (hy : (Y.card:ℝ) ≤ (2*K)^n) (hz : Z.card ≤ X.card * Y.card) :
    (Z.card:ℝ) ≤ (2*K)^(m+n) := by
  rw [pow_add]
  refine (Nat.cast_le.mpr hz).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hx hy (by positivity) ((Nat.cast_nonneg _).trans hx)

theorem Loose.add (hs : Loose A K m S) (ht : Loose A K n T) (h : SmallProd A K) :
    Thin A K (m+n+5) (S+T) := by
  obtain ⟨X,hX,hs⟩ := hs
  obtain ⟨Y,hY,ht⟩ := ht
  apply (h.double.translate (smallJoin hX hY card_add_le)).mono
  rw [add_add_add_comm]
  exact add_subset_add hs ht

theorem Loose.sub (hs : Loose A K m S) (ht : Loose A K n T) (h : SmallProd A K) :
    Thin A K (m+n+5) (S-T) := by
  obtain ⟨X,hX,hs⟩ := hs
  obtain ⟨Y,hY,ht⟩ := ht
  apply (h.double.translate (smallJoin hX hY card_sub_le)).mono
  intro z hz
  obtain ⟨s,h₁,t,h₂,rfl⟩ := mem_sub.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hs h₁)
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp (ht h₂)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
  exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,ha,_,hc,rfl⟩,_,
    mem_add.mpr ⟨_,hb,_,mem_sub.mpr ⟨_,hv,_,hu,rfl⟩,rfl⟩,by ring⟩

theorem scaleMember (x : F) (ha : y ∈ A) : x*y ∈ auditDilate A x :=
  mem_image.mpr ⟨_,ha,rfl⟩

theorem SmallProd.scalar (h : SmallProd A K) (hx : x ∈ A) :
    Thin A K 1 (auditDilate A x) := by
  apply h.prodThin.mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_mul.mpr ⟨_,hx,_,ha,rfl⟩

theorem addScalar (hx : Loose A K m (auditDilate A x)) (hy : Loose A K n (auditDilate A y))
    (h : SmallProd A K) : Thin A K (m+n+5) (auditDilate A (x+y)) := by
  apply (hx.add hy h).mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_add.mpr ⟨_,scaleMember x ha,_,scaleMember y ha,(add_mul _ _ _).symm⟩

theorem subScalar (hx : Loose A K m (auditDilate A x)) (hy : Loose A K n (auditDilate A y))
    (h : SmallProd A K) : Thin A K (m+n+5) (auditDilate A (x-y)) := by
  apply (hx.sub hy h).mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_sub.mpr ⟨_,scaleMember x ha,_,scaleMember y ha,(sub_mul _ _ _).symm⟩

theorem mulScalar (hx : Loose A K m (auditDilate A x)) (hy : Loose A K n (auditDilate A y))
    (h : SmallProd A K) : Thin A K (m+(n+n+5)) (auditDilate A (x*y)) := by
  obtain ⟨X,hX,hs⟩ := hx
  have hc : ((auditDilate X y).card : ℝ) ≤ (2*K)^m := (Nat.cast_le.mpr card_image_le).trans hX
  apply ((hy.sub hy h).translate hc).mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,d,hd,he⟩ := mem_add.mp (hs (scaleMember x ha))
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hd
  refine mem_add.mpr ⟨_,scaleMember y hv,_,mem_sub.mpr ⟨_,scaleMember y hs,_,scaleMember y ht,rfl⟩,?_⟩
  linear_combination y*he

theorem Thin.cardBound (hs : Thin A K n S) (h : SmallProd A K) :
    (S.card:ℝ) ≤ (2*K)^n * A.card := by
  have hi : S.image (fun x => x-1) ⊆ S-A := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_sub.mpr ⟨_,hv,1,h.unit,rfl⟩
  have he := card_le_card hi
  rw [card_image_of_injective _ sub_left_injective] at he
  exact (Nat.cast_le.mpr he).trans hs

open Finset

def collisionSum {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) : ℕ :=
  ∑ p ∈ S, ∑ q ∈ S, if f q = f p then 1 else 0

theorem collisionsLower {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) : S.card^2 ≤ T.card * collisionSum S f := by
  let R (y : β) := S.filter fun x => f x = y
  have hc : S.card = ∑ y ∈ T, (R y).card := card_eq_sum_card_fiberwise (f := f) (fun _ => hf _)
  have he : collisionSum S f = ∑ y ∈ T, (R y).card ^ 2 := by
    unfold collisionSum
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ _p ∈ R y, (R y).card := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_const, smul_eq_mul, sq]
  rw [hc, he]
  exact sq_sum_le_card_mul_sum_sq

def sumProjection {F : Type} [Field F] (x : F) (p : F × F) := p.1 + x*p.2

theorem chargePair {F : Type} [Field F] [DecidableEq F] (U : Finset F) (p q : F × F) :
    (∑ x ∈ U, if sumProjection x q = sumProjection x p then 1 else 0) ≤
      (if q = p then U.card else 0) + 1 := by
  by_cases he : q = p
  · simp [he]
  rw [ite_eq_right he, zero_add, sum_boole, Nat.cast_id]
  apply card_le_one_iff.mpr
  intro x y hx hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  unfold sumProjection at h1 h2
  have hne : q.2 - p.2 ≠ 0 := by
    intro h
    have hq := sub_eq_zero.mp h
    rw [hq] at h1
    exact he (Prod.ext (add_right_cancel h1) hq)
  apply mul_right_cancel₀ hne
  linear_combination h1 - h2

theorem collisionsUpper {F : Type} [Field F] [DecidableEq F] (U : Finset F)
    (S : Finset (F × F)) :
    (∑ x ∈ U, collisionSum S (sumProjection x)) ≤ S.card * (U.card + S.card) := by
  unfold collisionSum
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ S, (U.card + S.card) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      apply (sum_le_sum (fun q _ => chargePair U p q)).trans
      simp [sum_add_distrib, hp]
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem projectBound {F : Type} [Field F] [DecidableEq F] (U : Finset F)
    (S : Finset (F × F)) (T : F → Finset F) (hu : U.Nonempty) (hs : S.Nonempty)
    (ht : ∀ x : F, ∀ p ∈ S, sumProjection x p ∈ T x) :
    ∃ x ∈ U, U.card * S.card ≤ (T x).card * (U.card + S.card) := by
  have hsum : (∑ x ∈ U, U.card * collisionSum S (sumProjection x)) ≤
      ∑ _x ∈ U, S.card * (U.card + S.card) := by
    rw [← mul_sum, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (collisionsUpper U S)
  obtain ⟨x,hx,he⟩ := exists_le_of_sum_le hu hsum
  refine ⟨x,hx, Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hs)⟩
  calc
    S.card * (U.card * S.card) = U.card * S.card ^ 2 := by ring
    _ ≤ U.card * ((T x).card * collisionSum S (sumProjection x)) :=
      Nat.mul_le_mul_left _ (collisionsLower _ _ _ (ht x))
    _ = (T x).card * (U.card * collisionSum S (sumProjection x)) := by ring
    _ ≤ (T x).card * (S.card * (U.card + S.card)) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

-- For Theorem 4.3 we use the set of ratios of differences. A scalar
-- belongs to this set whenever its two-term projection is not injective.
def ratios (A : Finset F) : Set F :=
  {r | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ r = (a-b)/(c-d)}

theorem detectsRatio {r : F} (hh : (A+auditDilate A r).card < A.card*A.card) :
    r ∈ ratios A := by
  have hm : Set.MapsTo (sumProjection r) (↑(A ×ˢ A)) (↑(A+auditDilate A r)) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_add.mpr ⟨_,h₁,_,scaleMember r h₂,rfl⟩
  rw [← card_product] at hh
  obtain ⟨p,hp,q,hq,he,hw⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh hm
  rw [sumProjection,sumProjection] at hw
  have hd : p.2 ≠ q.2 := by
    intro h
    rw [h] at hw
    exact he (Prod.ext (add_right_cancel hw) h)
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  exact ⟨_,hq₁,_,hp₁,_,hp₂,_,hq₂,hd,(eq_div_iff (sub_ne_zero.mpr hd)).mpr
    (by linear_combination hw)⟩

def fractions (A : Finset F) (K : ℝ) (m : ℕ) (r : F) : Prop :=
  ∃ a b : F, b ≠ 0 ∧ r = a/b ∧ Thin A K m (auditDilate A a) ∧ Thin A K m (auditDilate A b)

theorem fractions.mono (hh : fractions A K m x) (h : SmallProd A K) (he : m ≤ n) :
    fractions A K n x := by
  obtain ⟨a,b,hb,hx,ha',hb'⟩ := hh
  exact ⟨a,b,hb,hx,ha'.raise h.base he,hb'.raise h.base he⟩

theorem SmallProd.diffScale (h : SmallProd A K) (hx : x ∈ A) (hy : y ∈ A) :
    Thin A K 7 (auditDilate A (x-y)) :=
  (subScalar ((h.scalar hx).loose h.nonempty) ((h.scalar hy).loose h.nonempty) h).raise h.base (by decide)

theorem SmallProd.ratioScale (h : SmallProd A K) (hr : x ∈ ratios A) :
    fractions A K 7 x := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hcd,rfl⟩ := hr
  exact ⟨_,_,sub_ne_zero.mpr hcd,rfl,h.diffScale ha hb,h.diffScale hc hd⟩

theorem SmallProd.pairScale (h : SmallProd A K)
    (hx : Thin A K 7 (auditDilate A x)) (hy : Thin A K 7 (auditDilate A y)) :
    Thin A K 26 (auditDilate A (x*y)) :=
  (mulScalar (hx.loose h.nonempty) (hy.loose h.nonempty) h).raise h.base (by decide)

theorem fractions.add (hx : fractions A K 7 x) (hy : fractions A K 7 y)
    (h : SmallProd A K) : fractions A K 57 (x+y) := by
  obtain ⟨a,b,hb,rfl,ha',hb'⟩ := hx
  obtain ⟨c,d,hd,rfl,hc',hd'⟩ := hy
  exact ⟨a*d+c*b,b*d,mul_ne_zero hb hd,by field_simp,
    (addScalar ((h.pairScale ha' hd').loose h.nonempty)
      ((h.pairScale hc' hb').loose h.nonempty) h).raise h.base (by decide),
    (h.pairScale hb' hd').raise h.base (by decide)⟩

theorem fractions.mul (hx : fractions A K 7 x) (hy : fractions A K 7 y)
    (h : SmallProd A K) : fractions A K 57 (x*y) := by
  obtain ⟨a,b,hb,rfl,ha',hb'⟩ := hx
  obtain ⟨c,d,hd,rfl,hc',hd'⟩ := hy
  exact ⟨a*c,b*d,mul_ne_zero hb hd,div_mul_div_comm _ _ _ _,
    (h.pairScale ha' hc').raise h.base (by decide),
    (h.pairScale hb' hd').raise h.base (by decide)⟩

theorem fractions.size (hx : fractions A K 57 x) (h : SmallProd A K) :
    ((A+auditDilate A x).card:ℝ) ≤ (2*K)^119*A.card := by
  obtain ⟨a,b,hb,rfl,ha',hb'⟩ := hx
  have ht : (A+auditDilate A (a/b)).image (fun z => b*z) ⊆ auditDilate A b + auditDilate A a := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    exact mem_add.mpr ⟨_,scaleMember b hu,_,scaleMember a hs,by field_simp⟩
  have hc := card_le_card ht
  rw [card_image_of_injective _ (mul_right_injective₀ hb)] at hc
  exact (Nat.cast_le.mpr hc).trans ((((hb'.loose h.nonempty).add
    (ha'.loose h.nonempty) h).raise h.base (by decide : 57+57+5 ≤ 119)).cardBound h)

variable {J : ℝ}

theorem fractions.detect (hx : fractions A K 57 x) (h : SmallProd A K)
    (hj : (2*K)^119 ≤ J) (hl : 2*J < A.card) : x ∈ ratios A := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr h.nonempty.card_pos
  have ht : J < A.card := by linarith only [hp,hl]
  have hh := (hx.size h).trans (mul_le_mul_of_nonneg_right hj hp.le)
  have he := hh.trans_lt (mul_lt_mul_of_pos_right ht hp)
  rw [← Nat.cast_mul] at he
  exact detectsRatio (Nat.cast_lt.mp he)

theorem SmallProd.inRatios (h : SmallProd A K) (hj : (2*K)^119 ≤ J) (hl : 2*J < A.card)
    (hx : x ∈ A) : x ∈ ratios A := by
  have hs : fractions A K 1 x := ⟨x,1,one_ne_zero,(div_one x).symm,h.scalar hx,h.scalar h.unit⟩
  exact (hs.mono h (by decide : 1 ≤ 57)).detect h hj hl

theorem SmallProd.ratioZero (h : SmallProd A K) (hj : (2*K)^119 ≤ J) (hl : 2*J < A.card) :
    (0:F) ∈ ratios A := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hs,_⟩ := h.inRatios hj hl h.unit
  exact ⟨a,ha,a,ha,c,hc,d,hd,hs,by simp⟩

def ratioField (h : SmallProd A K) (hj : (2*K)^119 ≤ J) (hl : 2*J < A.card) : Subfield F where
  carrier := ratios A
  one_mem' := h.inRatios hj hl h.unit
  zero_mem' := h.ratioZero hj hl
  add_mem' hx hy := ((h.ratioScale hx).add (h.ratioScale hy) h).detect h hj hl
  mul_mem' hx hy := ((h.ratioScale hx).mul (h.ratioScale hy) h).detect h hj hl
  neg_mem' := by
    rintro x ⟨a,ha,b,hb,c,hc,d,hd,hne,rfl⟩
    exact ⟨b,hb,a,ha,c,hc,d,hd,hne,by rw [← neg_div,neg_sub]⟩
  inv_mem' := by
    rintro x ⟨a,ha,b,hb,c,hc,d,hd,hne,rfl⟩
    by_cases he : a=b
    · simpa [he] using h.ratioZero hj hl
    exact ⟨c,hc,d,hd,a,ha,b,hb,he,inv_div _ _⟩

theorem fieldEstimate {u n t : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hl : 2*t < n)
    (hh : u*(n*n) ≤ t*n*(u+n*n)) : u ≤ 2*t*n := by
  by_contra! hx
  have h₃ := mul_le_mul_of_nonneg_right hl.le hu
  have h₄ : u*n ≤ t*(u+n*n) := by
    apply le_of_mul_le_mul_right _ hn
    convert hh using 1 <;> ring
  nlinarith [mul_lt_mul_of_pos_right hx hn]

theorem ratioFieldSize [Fintype F] (h : SmallProd A K) (hj : (2*K)^119 ≤ J) (hl : 2*J < A.card) :
    (Nat.card (ratioField h hj hl):ℝ) ≤ 2*J*A.card := by
  classical
  let G := ratioField h hj hl
  let U := (G : Set F).toFinset
  have hu : U.Nonempty := ⟨1,Set.mem_toFinset.mpr G.one_mem⟩
  have hc : Nat.card G = U.card := by rw [Nat.card_eq_fintype_card];exact (Set.toFinset_card _).symm
  let T (x : F) := A + auditDilate A x
  have ht (x : F) (p : F × F) (hp : p ∈ A ×ˢ A) : sumProjection x p ∈ T x :=
    mem_add.mpr ⟨_,(mem_product.mp hp).1,_,scaleMember _ (mem_product.mp hp).2,rfl⟩
  obtain ⟨x,hx,he⟩ := projectBound U (A ×ˢ A) T hu (h.nonempty.product h.nonempty) ht
  have hx' : x ∈ ratios A := Set.mem_toFinset.mp hx
  have hb := (((h.ratioScale hx').mono h (by decide : 7 ≤ 57)).size h).trans
    (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))
  rw [card_product] at he
  have hr := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at hr
  change (Nat.card G:ℝ) ≤ _
  rw [hc]
  apply fieldEstimate (Nat.cast_pos.mpr h.nonempty.card_pos) (Nat.cast_nonneg _) hl
  exact hr.trans (mul_le_mul_of_nonneg_right hb (by positivity))

-- Normalize a large selected subset by a nonzero element u. The set
-- of ratios computed above contains the entire normalized subset.
theorem normalized [Fintype F] {u : F} (hu : u ∈ X) (hn : u ≠ 0)
    (hk : 1 ≤ K) (hr : (((X*X)-(X*X)).card:ℝ) ≤ K*X.card)
    (hj : (2*K)^119 ≤ J) (hl : 2*J < X.card) :
    ∃ G : Subfield F, (Nat.card G:ℝ) ≤ 2*J*X.card ∧ ∀ x ∈ X, x/u ∈ G := by
  let B := X.image (fun x => x/u)
  have hb : B.card = X.card :=
    card_image_of_injective _ (fun _ _ e => (div_left_inj₀ hn).mp e)
  have hs : B*B - B*B ⊆ ((X*X)-(X*X)).image (fun z => z/(u*u)) := by
    intro z hz
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hs
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_mul.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨_,mem_sub.mpr ⟨_,mem_mul.mpr ⟨_,hp,_,hq,rfl⟩,_,
      mem_mul.mpr ⟨_,hr,_,hv,rfl⟩,rfl⟩,by rw [sub_div,div_mul_div_comm,div_mul_div_comm]⟩
  have hp : SmallProd B K := by
    refine ⟨mem_image.mpr ⟨u,hu,div_self hn⟩,hk,?_⟩
    rw [hb]
    exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans hr
  have hl' : 2*J < B.card := by rwa [hb]
  refine ⟨ratioField hp hj hl',?_,?_⟩
  · exact (ratioFieldSize hp hj hl').trans_eq (by rw [hb])
  intro x hx
  exact hp.inRatios hj hl' (mem_image.mpr ⟨x,hx,rfl⟩)

noncomputable def outside (A : Finset F) (G : Subfield F) (u y : F) : Finset F := by
  classical
  exact A.filter (fun x => (x-y)/u ∈ G ∧ x/u ∉ G)

theorem cosetInjective {u b b' a a' y : F} {G : Subfield F}
    (hu : u ≠ 0) (hb : b/u ∈ G) (hb' : b'/u ∈ G) (hn : b ≠ 0)
    (ha : (a-y)/u ∈ G) (ha' : (a'-y)/u ∈ G) (ho : a/u ∉ G)
    (he : a*b=a'*b') : a=a' ∧ b=b' := by
  by_cases hf : b=b'
  · subst b'
    exact ⟨mul_right_cancel₀ hn he,rfl⟩
  exfalso
  apply ho
  have hdiff : (a'-a)/u ∈ G := by
    rw [show (a'-a)/u = (a'-y)/u - (a-y)/u by ring]
    exact G.sub_mem ha' ha
  have hd : b/u-b'/u ≠ 0 := sub_ne_zero.mpr (fun e => hf ((div_left_inj₀ hu).mp e))
  have hw : (a'-a)/u * (b'/u) / (b/u-b'/u) = a/u := by
    rw [div_eq_iff hd]
    field_simp
    linear_combination -he
  rw [← hw]
  exact G.div_mem (G.mul_mem hdiff hb') (G.sub_mem hb hb')

theorem outsideCount {u y : F} {G : Subfield F} (hu : u ≠ 0) (hs : X ⊆ A)
    (hg : ∀ x ∈ X, x/u ∈ G) :
    (outside A G u y).card * (X.erase 0).card ≤ (A*A).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => p.1*p.2)
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_mul.mpr ⟨_,(mem_filter.mp h₁).1,_,hs (mem_of_mem_erase h₂),rfl⟩
  intro p hp q hq he
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨h₃,h₄⟩ := mem_product.mp hq
  obtain ⟨_,ha,ho⟩ := mem_filter.mp h₁
  obtain ⟨_,ha',_⟩ := mem_filter.mp h₃
  obtain ⟨he₁,he₂⟩ := cosetInjective hu (hg _ (mem_of_mem_erase h₂)) (hg _ (mem_of_mem_erase h₄))
    (mem_erase.mp h₂).1 ha ha' ho he
  exact Prod.ext he₁ he₂

-- Cover by translates of X-X. In each translate the points outside
-- uG have disjoint products with the nonzero elements of X.
theorem exceptionCount {G : Subfield F} {u : F} (hu : u ≠ 0) (hs : X ⊆ A)
    (hg : ∀ x ∈ X, x/u ∈ G) (hsize : (A.card:ℝ) ≤ 8*X.card) (hx : 2 ≤ X.card)
    (hk : 1 ≤ K) (h₁ : ((A+A).card:ℝ) ≤ K*A.card) (h₂ : ((A*A).card:ℝ) ≤ K*A.card) :
    ∃ E : Finset F, (E.card:ℝ) ≤ 128*K^2 ∧
      ∀ a ∈ A, (∃ g ∈ G, u*g=a) ∨ a ∈ E := by
  classical
  have hcover : ((A+X).card:ℝ) ≤ 8*K*X.card := by
    apply ((Nat.cast_le.mpr (card_le_card (add_subset_add (Subset.refl A) hs))).trans h₁).trans
    nlinarith
  obtain ⟨Y,_,hY,he⟩ := ruzsa_covering_add (card_pos.mp (by omega : 0 < X.card)) hcover
  have hX : X.card ≤ 2*(X.erase 0).card := by
    by_cases h : (0:F) ∈ X
    · have := card_erase_add_one h
      omega
    rw [erase_eq_of_notMem h]
    omega
  have hp : 0 < ((X.erase 0).card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (X.card:ℝ) ≤ 2*(X.erase 0).card := by exact_mod_cast hX
  have hrow (y : F) (_ : y ∈ Y) : ((outside A G u y).card:ℝ) ≤ 16*K := by
    have hc := (Nat.cast_le (α:=ℝ)).mpr (outsideCount (y:=y) hu hs hg)
    rw [Nat.cast_mul] at hc
    apply le_of_mul_le_mul_right _ hp
    apply (hc.trans h₂).trans
    have hd : (A.card:ℝ) ≤ 16*(X.erase 0).card := by linarith
    nlinarith
  refine ⟨Y.biUnion (outside A G u),?_,?_⟩
  · apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum hrow).trans
    rw [sum_const,nsmul_eq_mul]
    nlinarith
  intro a ha
  by_cases hw : a/u ∈ G
  · exact Or.inl ⟨a/u,hw,by field_simp⟩
  obtain ⟨y,hy,w,hw',e⟩ := mem_add.mp (he ha)
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hw'
  right
  refine mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨ha,?_,hw⟩⟩
  rw [show a-y=p-q by linear_combination -e,sub_div]
  exact G.sub_mem (hg _ hp) (hg _ hq)

theorem inSubfield [Fintype F] {M : ℝ} (hs : X ⊆ A)
    (hsize : (A.card:ℝ) ≤ 8*X.card) (hm : 1 ≤ M) (hj : (2*M)^119 ≤ J)
    (hj' : 1 ≤ J) (hl : 2*J < X.card) (hr : (((X*X)-(X*X)).card:ℝ) ≤ M*X.card)
    (hk : 1 ≤ K) (h₁ : ((A+A).card:ℝ) ≤ K*A.card) (h₂ : ((A*A).card:ℝ) ≤ K*A.card) :
    ∃ (G : Subfield F) (ξ : F) (E : Finset F), (Nat.card G:ℝ) ≤ 2*J*A.card ∧ ξ ≠ 0 ∧
      (E.card:ℝ) ≤ 128*K^2 ∧ ∀ a ∈ A, (∃ g ∈ G, ξ*g=a) ∨ a ∈ E := by
  have hx : 2 ≤ X.card := by exact_mod_cast (by linarith : (2:ℝ) ≤ X.card)
  have he : (X.erase 0).Nonempty := by
    apply card_pos.mp
    by_cases h : (0:F) ∈ X
    · have := card_erase_add_one h
      omega
    rw [erase_eq_of_notMem h]
    omega
  obtain ⟨u,hu⟩ := he
  obtain ⟨hn,hu⟩ := mem_erase.mp hu
  obtain ⟨G,hG,hg⟩ := normalized hu hn hm hr hj hl
  obtain ⟨E,hE,he⟩ := exceptionCount hn hs hg hsize hx hk h₁ h₂
  exact ⟨G,u,E,hG.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs))
    (by linarith)),hn,hE,he⟩

theorem growRate {x e : ℝ} (hk : 2 ≤ K) (hx : 0 ≤ x) (he : x ≤ K^e) (n : ℕ) :
    (2*x)^n ≤ K^((1+e)*(n:ℝ)) := by
  have hp : 0 < K := by linarith
  rw [Real.rpow_mul_natCast hp.le,Real.rpow_add hp,Real.rpow_one]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hk he hx hp.le) n

theorem parameters (hk : 2 ≤ K) :
    ∃ M J : ℝ, (2*K)^100 ≤ M ∧ (2*M)^119 ≤ J ∧ 1 ≤ M ∧ 1 ≤ J ∧
      16*J ≤ K^(24000:ℝ) ∧ 128*K^2 ≤ K^(24000:ℝ) := by
  have hp : 0 < K := by linarith
  have ho : 1 ≤ K := by linarith
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M = (2*K)^100 := ⟨_,rfl⟩
  obtain ⟨J,hJ⟩ : ∃ J : ℝ, J = (2*M)^119 := ⟨_,rfl⟩
  have hm : 1 ≤ M := by rw [hM];exact one_le_pow₀ (by linarith)
  have hj : 1 ≤ J := by rw [hJ];exact one_le_pow₀ (by linarith only [hm])
  have hm' : M ≤ K^(200:ℝ) := by
    have ht := growRate hk hp.le (e:=1) (by rw [Real.rpow_one]) 100
    rw [← hM,show ((1:ℝ)+1)*((100:ℕ):ℝ)=200 by norm_num] at ht
    exact ht
  have hj' : J ≤ K^(23919:ℝ) := by
    have ht := growRate hk (le_trans zero_le_one hm) hm' 119
    rw [← hJ,show ((1:ℝ)+200)*((119:ℕ):ℝ)=23919 by norm_num] at ht
    exact ht
  refine ⟨M,J,hM.ge,hJ.ge,hm,hj,?_,?_⟩
  · have he : (16:ℝ) ≤ K^(4:ℝ) := by
      rw [Real.rpow_ofNat]
      exact (by norm_num : (16:ℝ) = 2^4).trans_le (pow_le_pow_left₀ (by norm_num) hk _)
    apply (mul_le_mul he hj' (zero_le_one.trans hj) (by positivity)).trans
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le ho (by norm_num)
  have he : (128:ℝ) ≤ K^(7:ℝ) := by
    rw [Real.rpow_ofNat]
    exact (by norm_num : (128:ℝ) = 2^7).trans_le (pow_le_pow_left₀ (by norm_num) hk _)
  apply (mul_le_mul_of_nonneg_right he (sq_nonneg K)).trans
  rw [← Real.rpow_ofNat K 2,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ho (by norm_num)

theorem smallAmbient {δ q a x j : ℝ} (hd : 0 < δ) (hq : 0 ≤ q) (hk : 1 ≤ K)
    (ha : q^δ < a) (hs : a ≤ 8*x) (hb : x ≤ 2*j)
    (hj : 16*j ≤ K^(24000:ℝ)) : q ≤ K^((24000:ℝ)/δ) := by
  have hp : q^δ ≤ K^(24000:ℝ) := ha.le.trans (hs.trans (by linarith only [hb,hj]))
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hq _) hp
    (by positivity : (0:ℝ) ≤ 1/δ)
  rw [← Real.rpow_mul hq,← Real.rpow_mul (by linarith : 0 ≤ K),
    mul_one_div_cancel hd.ne',Real.rpow_one,mul_one_div] at ht
  exact ht

theorem prove_claim_11 : Audit.A3749.claim_11 := by
  intro δ hd hd'
  refine ⟨24000/δ,2,by positivity,by norm_num,?_⟩
  intro F _ _ _ A K hk hsize hsum hprod
  have hp : (1:ℝ) ≤ K := by linarith
  have hA : 0 < (A.card:ℝ) := lt_trans (by positivity) hsize
  have ha : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hA)
  change (((A ×ˢ A).image addPair).card:ℝ) ≤ _ at hsum
  change (((A ×ˢ A).image mulPair).card:ℝ) ≤ _ at hprod
  rw [addRange] at hsum
  rw [mulRange] at hprod
  obtain ⟨X,hX,hcard,hsmall⟩ := selectSubset ha hp hsum hprod
  obtain ⟨M,J,hm,hj,hm',hj',hu,hv⟩ := parameters hk
  have he : K^(24000:ℝ) ≤ K^((24000:ℝ)/δ) :=
    Real.rpow_le_rpow_of_exponent_le hp ((le_div_iff₀ hd).mpr (by linarith))
  rcases le_or_gt (X.card:ℝ) (2*J) with hx|hx
  · -- If the selected set is small, the density hypothesis bounds the whole field.
    have ht := smallAmbient hd (by positivity) hp hsize hcard hx hu
    refine ⟨⊤,1,∅,?_,one_ne_zero,?_,?_⟩
    · have hc : Nat.card (⊤ : Subfield F) = Fintype.card F := by
        change Nat.card (↥(Set.univ : Set F)) = Fintype.card F
        rw [Nat.card_coe_set_eq,Set.ncard_univ,Nat.card_eq_fintype_card]
      rw [hc]
      exact ht.trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ A.card from ha.card_pos)))
    · rw [card_empty,Nat.cast_zero]
      positivity
    exact fun a _ => Or.inl ⟨a,by simp,one_mul _⟩
  have hr := hsmall.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  obtain ⟨G,ξ,E,hG,hξ,hE,hs⟩ := inSubfield hX hcard hm' hj hj' hx hr hp hsum hprod
  have hj'' : 2*J ≤ K^((24000:ℝ)/δ) := (show 2*J ≤ 16*J by linarith only [hj']).trans (hu.trans he)
  exact ⟨G,ξ,E,hG.trans (mul_le_mul_of_nonneg_right hj'' (Nat.cast_nonneg _)),
    hξ,hE.trans (hv.trans he),hs⟩

end Sub.S8246
