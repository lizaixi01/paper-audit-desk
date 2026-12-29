import Mathlib.LinearAlgebra.Vandermonde
import Audit.A3370

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10943

open Audit.A3370 Finset
open scoped Classical

-- Randomly exposing rows without replacement. We measure how many
-- dimensions are still missing. First, sum over the slices of fixed size.

lemma slice_change {G : Type} [Fintype G] [DecidableEq G]
    (k : ℕ) (f : Finset G → ℝ) (x : G) :
    ∑ S ∈ univ.powersetCard (k+1) with x ∈ S, f S =
      ∑ R ∈ univ.powersetCard k with x ∉ R, f (insert x R) := by
  refine sum_bij' (fun S _ => S.erase x) (fun R _ => insert x R) ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨e,hx⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,notMem_erase _ _⟩
    rw [card_erase_of_mem hx,(mem_powersetCard.mp e).2]
    rfl
  · intro R h
    obtain ⟨e,hx⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem hx,(mem_powersetCard.mp e).2]
  · exact fun S h => insert_erase (mem_filter.mp h).2
  · exact fun R h => erase_insert (mem_filter.mp h).2
  · exact fun S h => congrArg f (insert_erase (mem_filter.mp h).2).symm

lemma slice_exchange {G : Type} [Fintype G] [DecidableEq G]
    (k : ℕ) (f : Finset G → ℝ) :
    ((k:ℝ)+1)*(∑ S ∈ univ.powersetCard (k+1), f S) =
      ∑ R ∈ univ.powersetCard k, ∑ x ∈ univ \ R, f (insert x R) := by
  calc
    _ = ∑ S ∈ univ.powersetCard (k+1), ∑ x : G, if x ∈ S then f S else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun S hs => ?_
      rw [← sum_filter,show univ.filter (fun x => x ∈ S)=S by ext;simp,
        sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2,Nat.cast_add,Nat.cast_one]
    _ = ∑ x : G, ∑ R ∈ univ.powersetCard k, if x ∉ R then f (insert x R) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, ← sum_filter, slice_change]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [← sum_filter, show univ.filter (fun x => x ∉ R) = univ \ R by ext;simp]

lemma slice_bound {G : Type} [Fintype G] [DecidableEq G]
    (f : Finset G → ℝ) {b q : ℝ} (hb : f ∅ ≤ b) (hq : 0 ≤ q)
    (step : ∀ S, ∑ x ∈ univ \ S, f (insert x S) ≤
      ((Fintype.card G:ℝ) - S.card)*q*f S) (k : ℕ) (hk : k ≤ Fintype.card G) :
    ∑ S ∈ univ.powersetCard k, f S ≤ (Fintype.card G).choose k * (b*q^k) := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    let N := Fintype.card G
    have kn : k ≤ N := by unfold N;omega
    have hr : (0:ℝ) ≤ (N:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast kn)
    have eq : (N.choose (k+1):ℝ)*((k:ℝ)+1)=(N.choose k:ℝ)*((N:ℝ)-k) := by
      rw [← Nat.cast_sub kn]
      exact_mod_cast Nat.choose_succ_right_eq N k
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<k+1)
    rw [slice_exchange]
    calc
      _ ≤ ∑ S ∈ univ.powersetCard k, (((N:ℝ)-k)*q)*f S := by
        apply sum_le_sum
        intro S hS
        have h := step S
        rw [(mem_powersetCard.mp hS).2] at h
        exact h
      _ ≤ (((N:ℝ)-k)*q)*(N.choose k * (b*q^k)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih kn) (mul_nonneg hr hq)
      _ = ((k:ℝ)+1)*(N.choose (k+1) * (b*q^(k+1))) := by
        rw [pow_succ]
        linear_combination -b*q^(k+1)*eq

noncomputable def bernWeight {G : Type} [Fintype G] (p : ℝ) (S : Finset G) : ℝ :=
  p^S.card * (1-p)^(Fintype.card G - S.card)

lemma weighted_slices {G : Type} [Fintype G] [DecidableEq G]
    (f : Finset G → ℝ) {b q : ℝ} (hb : f ∅ ≤ b) (hq : 0 ≤ q)
    (step : ∀ S, ∑ x ∈ univ \ S, f (insert x S) ≤
      ((Fintype.card G:ℝ)-S.card)*q*f S) {p : ℝ} (hp : 0≤p) (hu : p≤1) :
    ∑ S, bernWeight p S * f S ≤ b*(p*q+(1-p))^(Fintype.card G) := by
  let N := Fintype.card G
  have eq : (univ:Finset G).powerset = univ := by ext; simp
  rw [← eq, Finset.sum_powerset,card_univ,add_pow,mul_sum]
  apply sum_le_sum
  intro k hk
  have hn := Nat.le_of_lt_succ (mem_range.mp hk)
  calc
    _ = p^k*(1-p)^(N-k) * ∑ S ∈ univ.powersetCard k, f S := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S hs
      unfold bernWeight
      rw [(mem_powersetCard.mp hs).2]
    _ ≤ p^k*(1-p)^(N-k)*(N.choose k * (b*q^k)) :=
      mul_le_mul_of_nonneg_left (slice_bound f hb hq step k hn)
        (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _))
    _ = _ := by unfold N; ring

lemma weights_total {G : Type} [Fintype G] [DecidableEq G] (p : ℝ) :
    ∑ S : Finset G, bernWeight p S = 1 := by
  have h := Finset.prod_add (fun _ : G => p) (fun _ => 1-p) univ
  have eq : (univ:Finset G).powerset = univ := by ext; simp
  rw [eq,show (∏ _i : G, (p+(1-p)))=(1:ℝ) by simp] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const,prod_const,card_sdiff_of_subset (subset_univ _),card_univ]
  rfl

-- Each row outside the present span contributes at least one dimension.
-- Average this increment over a full family of translated bases.

variable {G ι : Type} [Fintype ι]

noncomputable def rowSpaceOf (v : G → ι → ℂ) (S : Finset G) :=
  Submodule.span ℂ (v '' (↑S : Set G))

noncomputable def rowGap (v : G → ι → ℂ) (S : Finset G) : ℝ :=
  Fintype.card ι - (Module.finrank ℂ (rowSpaceOf v S) : ℝ)

noncomputable def gain (v : G → ι → ℂ) (S : Finset G) (x : G) : ℝ :=
  if v x ∉ rowSpaceOf v S then 1 else 0

lemma gap_nonneg (v : G → ι → ℂ) (S : Finset G) : 0 ≤ rowGap v S := by
  have h := (rowSpaceOf v S).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at h
  exact sub_nonneg.mpr (by exact_mod_cast h)

lemma gap_empty (v : G → ι → ℂ) : rowGap v ∅ = Fintype.card ι := by
  unfold rowGap rowSpaceOf
  rw [Finset.coe_empty,Set.image_empty,Submodule.span_empty]
  simp

omit [Fintype ι] in
lemma row_mem_of_mem (v : G → ι → ℂ) {S : Finset G} {x : G} (hx : x ∈ S) :
    v x ∈ rowSpaceOf v S := Submodule.subset_span ⟨x,hx,rfl⟩

lemma gap_after_insert [DecidableEq G] (v : G → ι → ℂ) (S : Finset G) (x : G) :
    rowGap v (insert x S) + gain v S x ≤ rowGap v S := by
  have le : rowSpaceOf v S ≤ rowSpaceOf v (insert x S) :=
    Submodule.span_mono (Set.image_mono (show (↑S : Set G) ⊆ ↑(insert x S : Finset G)
      from fun _ h => mem_insert_of_mem h))
  unfold rowGap gain
  by_cases hx : v x ∉ rowSpaceOf v S
  · rw [ite_eq_left hx]
    have lt : rowSpaceOf v S < rowSpaceOf v (insert x S) :=
      lt_of_le_not_ge le (fun h => hx (h (row_mem_of_mem v (mem_insert_self _ _))))
    have z : (Module.finrank ℂ (rowSpaceOf v S):ℝ) + 1 ≤
        Module.finrank ℂ (rowSpaceOf v (insert x S)) := by
      exact_mod_cast Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt lt)
    linarith only [z]
  · rw [ite_eq_right hx,add_zero]
    exact sub_le_sub_left (by exact_mod_cast Submodule.finrank_mono le) _

lemma independent_count {J : Type} [Fintype J] (v : G → ι → ℂ) (S : Finset G)
    (u : J → G) (hu : LinearIndependent ℂ (v ∘ u)) (hj : Fintype.card J = Fintype.card ι) :
    rowGap v S ≤ ∑ j, gain v S (u j) := by
  let P := fun j => v (u j) ∈ rowSpaceOf v S
  let B := univ.filter P
  have lin := hu.comp (fun i : ↥B => i.val) Subtype.val_injective
  have le : Submodule.span ℂ (Set.range ((v ∘ u) ∘ (fun i : ↥B => i.val))) ≤
      rowSpaceOf v S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_filter.mp i.property).2
  have h := Submodule.finrank_mono le
  rw [finrank_span_eq_card lin,Fintype.card_coe] at h
  have q := card_filter_add_card_filter_not (s:=univ) P
  rw [card_univ,hj] at q
  unfold gain rowGap
  rw [sum_boole, sub_le_iff_le_add]
  norm_cast
  exact le_trans (le_of_eq q.symm) (by rw [add_comm];exact Nat.add_le_add_left h _)

variable [AddGroup G] [Fintype G]

lemma gain_total (v : G → ι → ℂ) (S : Finset G)
    (w : Fin (Fintype.card ι) → G)
    (h : ∀ x, LinearIndependent ℂ (fun j => v (x + w j))) :
    (Fintype.card G:ℝ)*rowGap v S ≤ (Fintype.card ι:ℝ)*∑ x, gain v S x := by
  calc
    _ = ∑ _x : G, rowGap v S := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ x : G, ∑ j, gain v S (x+w j) := sum_le_sum fun x _ =>
      independent_count v S (fun j => x+w j) (h x) (Fintype.card_fin _)
    _ = ∑ _j : Fin (Fintype.card ι), ∑ x, gain v S x := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      exact Fintype.sum_equiv (Equiv.addRight (w j)) _ _ (fun x => rfl)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma translated_step [DecidableEq G] (v : G → ι → ℂ)
    (w : Fin (Fintype.card ι) → G)
    (h : ∀ x, LinearIndependent ℂ (fun j => v (x + w j)))
    (ht : 0 < Fintype.card ι) (S : Finset G) :
    ∑ x ∈ univ \ S, rowGap v (insert x S) ≤
      ((Fintype.card G:ℝ)-S.card)*(1 - 1/(Fintype.card ι:ℝ))*rowGap v S := by
  have z : ∑ x ∈ S, gain v S x = 0 := by
    apply sum_eq_zero
    exact fun _ hx => ite_eq_right (not_not.mpr (row_mem_of_mem v hx))
  have eq := sum_sdiff (f:=gain v S) (subset_univ S)
  rw [z,add_zero] at eq
  have h1 := sum_le_sum (s:=univ \ S) (fun x _ => gap_after_insert v S x)
  rw [sum_add_distrib,eq,sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ S),
    card_univ,Nat.cast_sub (card_le_univ S)] at h1
  have tp : (0:ℝ) < Fintype.card ι := by exact_mod_cast ht
  have h2 := gain_total v S w h
  have h3 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (gap_nonneg v S)
  have a := mul_le_mul_of_nonneg_left h1 tp.le
  apply le_of_mul_le_mul_left _ tp
  rw [show (Fintype.card ι:ℝ) * (((Fintype.card G:ℝ)-S.card) *
       (1 - 1/(Fintype.card ι:ℝ)) * rowGap v S) =
      ((Fintype.card G:ℝ)-S.card) * ((Fintype.card ι:ℝ)-1) * rowGap v S by
      field_simp]
  linarith only [a,h2,h3]

lemma translated_bound [DecidableEq G] (v : G → ι → ℂ)
    (w : Fin (Fintype.card ι) → G)
    (h : ∀ x, LinearIndependent ℂ (fun j => v (x + w j)))
    (ht : 0 < Fintype.card ι) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∑ S : Finset G, bernWeight p S * rowGap v S ≤
      (Fintype.card ι:ℝ) * (1 - p/(Fintype.card ι:ℝ)) ^ Fintype.card G := by
  have t1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast ht
  have q := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) t1)
  rw [div_one] at q
  have z := weighted_slices _ (gap_empty v).le q (translated_step v w h ht) hp hu
  rwa [show p * (1 - 1/(Fintype.card ι:ℝ)) + (1-p) = 1 - p/(Fintype.card ι:ℝ) by ring] at z

-- Fourier rows restricted to T. Every consecutive block, even one
-- crossing zero, is a Vandermonde system after coordinate rescaling.

variable {N : ℕ} [NeZero N]

noncomputable def fourierRoot (N : ℕ) :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

noncomputable def freqRow (T : Finset (ZMod N)) (x : ZMod N) (i : T) :=
  (fourierRoot N ^ x.val) ^ i.val.val

lemma root_period (m : ℕ) : fourierRoot N ^ (m % N) = fourierRoot N ^ m := by
  have h : IsPrimitiveRoot (fourierRoot N) N := audit_fourier_primitive_neg
  simpa only [← h.eq_orderOf] using pow_mod_orderOf (fourierRoot N) m

lemma freq_translation (T : Finset (ZMod N)) (x : ZMod N) (m : ℕ) (i : T) :
    freqRow T (x + m) i =
      freqRow T x i * (fourierRoot N ^ i.val.val) ^ m := by
  unfold freqRow
  rw [ZMod.val_add, ZMod.val_natCast,root_period,pow_add,root_period,mul_pow,
    ← pow_mul (fourierRoot N) m, Nat.mul_comm m, pow_mul]

lemma freq_translation_basis (T : Finset (ZMod N)) (x : ZMod N) :
    LinearIndependent ℂ (fun j : Fin (Fintype.card T) => freqRow T (x + j.val)) := by
  let e := (Fintype.equivFin T).symm
  let a := fun j => fourierRoot N ^ (e j).val.val
  have ha : Function.Injective a := by
    intro i j he
    apply e.injective
    apply Subtype.ext
    apply ZMod.val_injective N
    exact (audit_fourier_primitive_neg (p:=N)).pow_inj
      (e i).val.val_lt (e j).val.val_lt he
  let scale : (T → ℂ) →ₗ[ℂ] (Fin (Fintype.card T) → ℂ) := {
    toFun := fun z i => z (e i) / freqRow T x (e i)
    map_add' := by intro z u;funext i;exact add_div _ _ _
    map_smul' := by
      intro c z
      funext i
      exact mul_div_assoc c (z (e i)) _ }
  have hz (i : T) : freqRow T x i ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _))
  have eq : (⇑scale ∘ (fun j : Fin (Fintype.card T) => freqRow T (x + j.val))) =
      (Matrix.vandermonde a).col := by
    funext j i
    rw [Matrix.col_apply, Matrix.vandermonde_apply]
    change freqRow T (x+j.val) (e i) / freqRow T x (e i) = _
    rw [freq_translation, mul_div_cancel_left₀ _ (hz _)]
  apply LinearIndependent.of_comp scale
  rw [eq, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,Matrix.det_vandermonde_ne_zero_iff]
  exact ha

lemma row_as_kernel (T S : Finset (ZMod N)) (w : S) :
    (sprint22_K N T S).row w = freqRow T w.val := by
  funext i
  change Complex.exp _ = (fourierRoot N ^ w.val.val) ^ i.val.val
  rw [← pow_mul]
  exact audit_exp_kernel _ N w.val i.val

lemma rank_freq (T S : Finset (ZMod N)) :
    (sprint22_K N T S).rank = Module.finrank ℂ (rowSpaceOf (freqRow T) S) := by
  have he : Set.range (sprint22_K N T S).row = freqRow T '' (↑S : Set (ZMod N)) := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,(row_as_kernel T S w).symm⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,row_as_kernel T S _⟩
  rw [Matrix.rank_eq_finrank_span_row,he]
  rfl

-- A full column rank sample with a nonempty support is nonempty.
-- Its Gram matrix is a nonzero scalar times the operator in the paper.

open scoped ComplexOrder

def rowSuccess (T S : Finset (ZMod N)) : Prop :=
  S.Nonempty ∧ ∃ B : Matrix T T ℂ,
    neumannMatrix N T S * B = 1 ∧ B * neumannMatrix N T S = 1

lemma gram_unit (T S : Finset (ZMod N)) (hs : S.Nonempty)
    (hr : (sprint22_K N T S).rank = Fintype.card T) : rowSuccess T S := by
  have h : IsUnit ((sprint22_K N T S).conjTranspose * sprint22_K N T S) := by
    rw [← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_conjTranspose_mul_self]
    exact hr
  have hn : (S.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  let c : ℂˣ := Units.mk0 (S.card:ℂ)⁻¹ (inv_ne_zero hn)
  rw [sprint22_gram_identity] at h
  have k := h.smul c
  change IsUnit ((S.card:ℂ)⁻¹ • ((S.card:ℂ) • (1 : Matrix T T ℂ) - H0_mat N T S)) at k
  rw [smul_sub,inv_smul_smul₀ hn] at k
  exact ⟨hs,isUnit_iff_exists.mp k⟩

lemma gap_if_failure (T S : Finset (ZMod N)) (ht : 0 < T.card)
    (hs : ¬rowSuccess T S) : 1 ≤ rowGap (freqRow T) S := by
  let K := sprint22_K N T S
  have lt : K.rank < Fintype.card T := by
    apply lt_of_le_of_ne K.rank_le_card_width
    intro he
    apply hs
    apply gram_unit T S _ he
    have h := K.rank_le_card_height
    rw [he,Fintype.card_coe,Fintype.card_coe] at h
    exact card_pos.mp (lt_of_lt_of_le ht h)
  unfold rowGap
  rw [← rank_freq,le_sub_iff_add_le,add_comm]
  exact_mod_cast Nat.succ_le_of_lt lt

lemma event_from_gap {H : Type} [Fintype H] [DecidableEq H]
    (E : Finset H → Prop) (f : Finset H → ℝ)
    (hf : ∀ S, 0 ≤ f S) (h : ∀ S, ¬ E S → 1 ≤ f S)
    {p b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hb : ∑ S, bernWeight p S * f S ≤ b) :
    1-b ≤ bernoulliProbabilityGeneric p E := by
  rw [sub_le_iff_le_add]
  apply le_trans _ (add_le_add_right hb _)
  unfold bernoulliProbabilityGeneric
  rw [← sum_add_distrib]
  conv_lhs => rw [← weights_total (G:=H) p]
  apply sum_le_sum
  intro S _
  have hw : 0 ≤ bernWeight p S :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)
  by_cases he : E S
  · rw [ite_eq_left he]
    exact le_add_of_nonneg_right (mul_nonneg hw (hf S))
  · rw [ite_eq_right he,zero_add]
    exact le_mul_of_one_le_right hw (h S he)

lemma sampled_nonzero (T : Finset (ZMod N)) (ht : 0 < T.card)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    1-(T.card:ℝ)*(1-p/T.card)^N ≤ bernoulliProbabilityGeneric p (rowSuccess T) := by
  refine event_from_gap _ (rowGap (freqRow T)) (gap_nonneg _)
    (fun S => gap_if_failure T S ht) hp hu ?_
  have h := translated_bound (freqRow T)
    (fun j : Fin (Fintype.card T) => (j.val : ZMod N))
    (freq_translation_basis T) (by rwa [Fintype.card_coe]) hp hu
  rwa [Fintype.card_coe,ZMod.card] at h

lemma sampled_zero (T : Finset (ZMod N)) (ht : T.card = 0)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    1-(1-p)^N ≤ bernoulliProbabilityGeneric p (rowSuccess T) := by
  have : IsEmpty T := Fintype.card_eq_zero_iff.mp (by rwa [Fintype.card_coe])
  refine event_from_gap _ (fun S => if S = ∅ then 1 else 0)
    (by intro S;split <;> norm_num) ?_ hp hu ?_
  · intro S hs
    have he : S = ∅ := by
      by_contra h
      exact hs ⟨nonempty_iff_ne_empty.mpr h,1,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    simp [he]
  · simp [bernWeight,ZMod.card]

lemma decay_power (a : ℝ) (ha : a ≤ 1) (n : ℕ) :
    (1-a)^n ≤ Real.exp (-(a*n)) := by
  rw [show -(a*n) = (n:ℝ) * (-a) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha)
    (by linarith only [Real.add_one_le_exp (-a)]) n

lemma exp_to_power {n : ℕ} (hn : 0 < (n:ℝ)) (M : ℝ) :
    (n:ℝ) * Real.exp (-((M+1)*Real.log (n:ℝ))) = (n:ℝ) ^ (-M) := by
  rw [Real.rpow_def_of_pos hn]
  conv_lhs => lhs; rw [← Real.exp_log hn]
  rw [← Real.exp_add]
  congr 1
  ring

-- A sufficient sampling condition with no integer parameter.
lemma sampling_full (T : Finset (ZMod N)) {p M : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hh : M*Real.log (N:ℝ) ≤ p*N)
    (h : (T.card:ℝ) * ((M+1)*Real.log (N:ℝ)) ≤ p*N) :
    1 - (N:ℝ)^(-M) ≤ bernoulliProbabilityGeneric p (rowSuccess T) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rcases Nat.eq_zero_or_pos T.card with ht | ht
  · apply le_trans _ (sampled_zero T ht hp hu)
    apply sub_le_sub_left
    apply le_trans (decay_power p hu N)
    rw [Real.rpow_def_of_pos hn, Real.exp_le_exp]
    linarith only [hh]
  apply le_trans _ (sampled_nonzero T ht hp hu)
  apply sub_le_sub_left
  have tn : (T.card:ℝ) ≤ N := by exact_mod_cast (card_le_univ T).trans_eq (ZMod.card N)
  have tp : (0:ℝ) < T.card := by exact_mod_cast ht
  have tu : (1:ℝ) ≤ T.card := by exact_mod_cast ht
  have a : p/T.card ≤ 1 := (div_le_one tp).mpr (hu.trans tu)
  have low : (M+1)*Real.log (N:ℝ) ≤ p/T.card*N := by
    rw [div_mul_eq_mul_div,le_div_iff₀ tp,mul_comm]
    exact h
  calc
    _ ≤ (T.card:ℝ) * Real.exp (-(p/T.card * N)) :=
      mul_le_mul_of_nonneg_left (decay_power _ a N) tp.le
    _ ≤ (N:ℝ) * Real.exp (-((M+1)*Real.log (N:ℝ))) :=
      mul_le_mul tn (Real.exp_le_exp.mpr (neg_le_neg low)) (Real.exp_pos _).le hn.le
    _ = _ := exp_to_power hn M

lemma gamma_bound {p : ℝ} (hp : 0 < p) (hu : p < 1) : 1 ≤ gamma_sq p := by
  have h : 1 ≤ Real.sqrt 5 := by norm_num [Real.le_sqrt]
  unfold gamma_sq
  rw [le_div_iff₀ (by linarith only [hu] : 0 < 1-p)]
  nlinarith only [h,hp]

lemma epsilon_bound {p M α : ℝ} (hp : 0 < p) (ha : 0 < α) (hb : α < 1)
    (hh : M*Real.log (N:ℝ) < p*N) :
    (α * (1 - epsilonM N p M)) ^ 2 ≤ 1 := by
  have z : 0 ≤ epsilonM N p M := Real.sqrt_nonneg _
  have top : epsilonM N p M ≤ 2 := by
    unfold epsilonM
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    have pp : 0 < p*N := mul_pos hp (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    rw [div_le_iff₀ pp]
    linarith only [hh,pp]
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (show α^2 ≤ 1 by nlinarith only [ha,hb])).trans
    (by nlinarith only [z,top])

-- [NOTE] Equation (3.5) is only used on the left. The argument
-- gives the stronger probability 1 - N^(-M), counts the empty
-- sample as a failure and works also for the empty support.
theorem prove_claim_19 : Audit.A3370.claim_19 := by
  intro n _ _ T p M a hp hu hm ha hb h4 hh hT _
  have up : p < 1 := by linarith only [hu]
  have g := gamma_bound hp up
  have gp : 0 < gamma_sq p := by linarith only [g]
  have r : (a * (1 - epsilonM n p M)) ^ 2 / gamma_sq p ≤ 1 :=
    (div_le_one gp).mpr ((epsilon_bound hp ha hb hh).trans g)
  have z : 0 < (M+1)*Real.log (n:ℝ) := by linarith only [h4]
  have t : (T.card:ℝ)*((M+1)*Real.log (n:ℝ)) ≤ p*n :=
    (le_div_iff₀ z).mp (hT.trans (mul_le_of_le_one_left (by positivity) r))
  apply le_trans _ (sampling_full T hp.le up.le hh.le t)
  apply sub_le_sub_left
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

end Sub.S10943
