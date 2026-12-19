import Mathlib
import Audit.A6795

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7485

open Audit.A6795

lemma F3_spec (n : Nat) : ∃ F : Finset (Finset (Fin n)), SunflowerFree3 F ∧ F.card = F3 n := by
  classical
  unfold F3
  have hne : ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
      (fun F => SunflowerFree3 F)).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    intro x hx
    simp at hx
  obtain ⟨F, hF, hFc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨F, (Finset.mem_filter.mp hF).2, hFc.symm⟩

lemma F3_le_of_sunflowerFree {n : Nat} {F : Finset (Finset (Fin n))}
    (h : SunflowerFree3 F) : F.card ≤ F3 n := by
  classical
  unfold F3
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h⟩)

lemma capsetNum_spec (n : Nat) : ∃ A : Finset (Fin n → ZMod 3), IsCapset A ∧ A.card = capsetNum n := by
  classical
  unfold capsetNum
  have hne : ((Finset.univ : Finset (Finset (Fin n → ZMod 3))).filter
      (fun A => IsCapset A)).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    intro x hx
    simp at hx
  obtain ⟨A, hA, hAc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨A, (Finset.mem_filter.mp hA).2, hAc.symm⟩

lemma capsetNum_le_of {n : Nat} {A : Finset (Fin n → ZMod 3)}
    (h : IsCapset A) : A.card ≤ capsetNum n := by
  classical
  unfold capsetNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)

lemma capsetNum_le_pow (n : Nat) : capsetNum n ≤ 3 ^ n := by
  classical
  unfold capsetNum
  apply Finset.sup_le
  intro A _
  have h := Finset.card_le_univ A
  simpa using h

lemma capsetNum_zero_le : capsetNum 0 ≤ 1 := by
  have h := capsetNum_le_pow 0
  simpa using h
lemma one_le_capsetNum_zero : 1 ≤ capsetNum 0 := by
  have h : ({fun _ => (0 : ZMod 3)} : Finset (Fin 0 → ZMod 3)).card ≤ capsetNum 0 := by
    apply capsetNum_le_of
    intro x hx y hy z hz _
    simp only [Finset.mem_singleton] at hx hy hz
    simp [hx, hy]
  simpa using h

lemma capsetNum_add (p q : Nat) : capsetNum p * capsetNum q ≤ capsetNum (p + q) := by
  classical
  obtain ⟨A, hA, hAc⟩ := capsetNum_spec p
  obtain ⟨B, hB, hBc⟩ := capsetNum_spec q
  set comb : (Fin p → ZMod 3) × (Fin q → ZMod 3) → (Fin (p + q) → ZMod 3) :=
    fun f => Fin.append f.1 f.2 with hcomb
  have hcomb_inj : Function.Injective comb := by
    intro f g h
    have h1 : f.1 = g.1 := by
      funext i
      have hi := congrFun h (Fin.castAdd q i)
      simpa [hcomb, Fin.append_left] using hi
    have h2 : f.2 = g.2 := by
      funext j
      have hj := congrFun h (Fin.natAdd p j)
      simpa [hcomb, Fin.append_right] using hj
    exact Prod.ext h1 h2
  have hPcap : IsCapset ((A ×ˢ B).image comb) := by
    intro x hx y hy z hz hxyz
    obtain ⟨fx, hfx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨fy, hfy, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨fz, hfz, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hfxA, hfxB⟩ := Finset.mem_product.mp hfx
    obtain ⟨hfyA, hfyB⟩ := Finset.mem_product.mp hfy
    obtain ⟨hfzA, hfzB⟩ := Finset.mem_product.mp hfz
    have h1 : fx.1 = fy.1 := hA fx.1 hfxA fy.1 hfyA fz.1 hfzA (by
      funext a
      have ha := congrFun hxyz (Fin.castAdd q a)
      simpa [hcomb, Fin.append_left] using ha)
    have h2 : fx.2 = fy.2 := hB fx.2 hfxB fy.2 hfyB fz.2 hfzB (by
      funext b
      have hb := congrFun hxyz (Fin.natAdd p b)
      simpa [hcomb, Fin.append_right] using hb)
    simp only [hcomb]
    rw [h1, h2]
  have hPcard : ((A ×ˢ B).image comb).card = A.card * B.card := by
    rw [Finset.card_image_of_injective _ hcomb_inj, Finset.card_product]
  calc capsetNum p * capsetNum q = A.card * B.card := by rw [hAc, hBc]
    _ = ((A ×ˢ B).image comb).card := by rw [hPcard]
    _ ≤ capsetNum (p + q) := capsetNum_le_of hPcap

lemma capsetNum_pow_le (m n : Nat) : (capsetNum n) ^ m ≤ capsetNum (m * n) := by
  induction m with
  | zero => simpa using one_le_capsetNum_zero
  | succ k ih =>
      calc (capsetNum n) ^ (k + 1) = (capsetNum n) ^ k * (capsetNum n) ^ 1 := by ring
        _ ≤ capsetNum (k * n) * capsetNum n := by simpa using Nat.mul_le_mul_right (capsetNum n) ih
        _ ≤ capsetNum (k * n + n) := capsetNum_add _ _
        _ = capsetNum ((k + 1) * n) := by rw [Nat.succ_mul]
lemma capsetAux_nonneg (n : Nat) : 0 ≤ ((capsetNum n : ℝ)) ^ ((n : ℝ)⁻¹) :=
  Real.rpow_nonneg (by positivity) _

lemma capsetAux_le_three :
    ∀ᶠ n in Filter.atTop, ((capsetNum n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ 3 := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have hcast : ((3 ^ n : Nat) : ℝ) = (3 : ℝ) ^ n := by push_cast; ring
  have hle : ((capsetNum n : ℝ)) ≤ ((3 ^ n : Nat) : ℝ) := by
    exact_mod_cast capsetNum_le_pow n
  calc ((capsetNum n : ℝ)) ^ ((n : ℝ)⁻¹)
      ≤ (((3 ^ n : Nat) : ℝ)) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = (3 : ℝ) ^ ((n : ℝ) * ((n : ℝ)⁻¹)) := by
        rw [hcast, ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
    _ = 3 := by
        rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]

lemma capsetCapacity_nonneg : 0 ≤ capsetCapacity := by
  unfold capsetCapacity
  apply Filter.le_limsup_of_le (u := fun n : Nat => ((capsetNum n : ℝ)) ^ ((n : ℝ)⁻¹))
    (hf := ⟨3, capsetAux_le_three⟩)
  intro b hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  exact le_trans (capsetAux_nonneg N) (hN N le_rfl)
lemma one_le_capsetNum_one : 1 ≤ capsetNum 1 := by
  have h : ({fun _ => (0 : ZMod 3)} : Finset (Fin 1 → ZMod 3)).card ≤ capsetNum 1 := by
    apply capsetNum_le_of
    intro x hx y hy z hz _
    simp only [Finset.mem_singleton] at hx hy hz
    simp [hx, hy]
  simpa using h

lemma capsetAux_le_capsetAux_mul (m k : Nat) (hk : 1 ≤ k) :
    ((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹) ≤ ((capsetNum (m * k) : ℝ)) ^ (((m * k : Nat) : ℝ)⁻¹) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hm0 : m ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hx : (0 : ℝ) ≤ (capsetNum m : ℝ) := by positivity
  have hpow : (capsetNum m : ℝ) ^ k ≤ (capsetNum (m * k) : ℝ) := by
    have h := capsetNum_pow_le k m
    rw [Nat.mul_comm k m] at h
    exact_mod_cast h
  calc ((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹)
      = (((capsetNum m : ℝ) ^ k) ^ (((m * k : Nat) : ℝ)⁻¹)) := by
        rw [← Real.rpow_natCast ((capsetNum m : ℝ)) k, ← Real.rpow_mul hx]
        congr 1
        push_cast
        field_simp
    _ ≤ ((capsetNum (m * k) : ℝ)) ^ (((m * k : Nat) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)

lemma capsetAux_le_capsetCapacity_of_pos (m : Nat) (hm : 1 ≤ m) :
    ((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹) ≤ capsetCapacity := by
  unfold capsetCapacity
  apply Filter.le_limsup_of_le
    (u := fun n : Nat => ((capsetNum n : ℝ)) ^ ((n : ℝ)⁻¹))
    (hf := ⟨3, capsetAux_le_three⟩)
  intro b hb
  have hbk : ∀ᶠ k in Filter.atTop,
      ((capsetNum (m * k) : ℝ)) ^ (((m * k : Nat) : ℝ)⁻¹) ≤ b := by
    apply (Filter.tendsto_atTop_atTop.mpr ?_).eventually hb
    intro N
    refine ⟨N, ?_⟩
    intro k hk
    exact le_trans hk (Nat.le_mul_of_pos_left k (by omega))
  have hkey : ∀ᶠ k in Filter.atTop,
      ((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹) ≤ ((capsetNum (m * k) : ℝ)) ^ (((m * k : Nat) : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact capsetAux_le_capsetAux_mul m k hk
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp hkey
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp hbk
  exact le_trans (hK1 (max K1 K2) (le_max_left _ _)) (hK2 (max K1 K2) (le_max_right _ _))

lemma one_le_capsetCapacity : 1 ≤ capsetCapacity := by
  have h := capsetAux_le_capsetCapacity_of_pos 1 le_rfl
  have h' : (capsetNum 1 : ℝ) ≤ capsetCapacity := by simpa using h
  have h2 : (1 : ℝ) ≤ (capsetNum 1 : ℝ) := by exact_mod_cast one_le_capsetNum_one
  exact le_trans h2 h'

lemma capsetNum_le_capsetCapacity_pow (m : Nat) :
    (capsetNum m : ℝ) ≤ capsetCapacity ^ m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h : (capsetNum 0 : ℝ) ≤ 1 := by exact_mod_cast capsetNum_zero_le
    simpa using h
  have hx : (0 : ℝ) ≤ (capsetNum m : ℝ) := by positivity
  have hC : ((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹) ≤ capsetCapacity :=
    capsetAux_le_capsetCapacity_of_pos m hm
  calc (capsetNum m : ℝ)
      = (((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹)) ^ (m : ℝ) := by
        rw [← Real.rpow_mul hx]
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)), Real.rpow_one]
    _ = (((capsetNum m : ℝ)) ^ ((m : ℝ)⁻¹)) ^ m := by rw [Real.rpow_natCast]
    _ ≤ capsetCapacity ^ m :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hC m
lemma insert_inter_insert {α : Type} [DecidableEq α] {a : α} {s t : Finset α}
    (hs : a ∉ s) (ht : a ∉ t) : insert a s ∩ insert a t = insert a (s ∩ t) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hxt⟩
    rcases hx with hx | hxs
    · exact Or.inl hx
    · rcases hxt with hxt | hxt
      · exact absurd (hxt ▸ hxs) hs
      · exact Or.inr ⟨hxs, hxt⟩
  · rintro (hx | ⟨hxs, hxt⟩)
    · exact ⟨Or.inl hx, Or.inl hx⟩
    · exact ⟨Or.inr hxs, Or.inr hxt⟩

lemma sunflowerFree3_image_insert {n : Nat} {F : Finset (Finset (Fin n))}
    (hF : SunflowerFree3 F) :
    SunflowerFree3 (F.image (fun A => insert (Fin.last n) (A.map Fin.castSuccEmb))) := by
  intro x hx y hy z hz hs
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
  have hxe : Fin.last n ∉ x0.map Fin.castSuccEmb := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last a ha
  have hye : Fin.last n ∉ y0.map Fin.castSuccEmb := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last a ha
  have hze : Fin.last n ∉ z0.map Fin.castSuccEmb := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last a ha
  have hxy0 : x0 ≠ y0 := by
    intro h
    exact hs.1 (by rw [h])
  have hxz0 : x0 ≠ z0 := by
    intro h
    exact hs.2.1 (by rw [h])
  have hyz0 : y0 ≠ z0 := by
    intro h
    exact hs.2.2.1 (by rw [h])
  have hint1 : x0 ∩ y0 = x0 ∩ z0 := by
    have h := hs.2.2.2.1
    rw [insert_inter_insert hxe hye, insert_inter_insert hxe hze] at h
    have hn1 : Fin.last n ∉ x0.map Fin.castSuccEmb ∩ y0.map Fin.castSuccEmb :=
      fun hh => hxe (Finset.mem_inter.mp hh).1
    have hn2 : Fin.last n ∉ x0.map Fin.castSuccEmb ∩ z0.map Fin.castSuccEmb :=
      fun hh => hxe (Finset.mem_inter.mp hh).1
    have h' := congrArg (fun S => S.erase (Fin.last n)) h
    rw [Finset.erase_insert hn1, Finset.erase_insert hn2] at h'
    have h'' : (x0 ∩ y0).map Fin.castSuccEmb = (x0 ∩ z0).map Fin.castSuccEmb := by
      rw [Finset.map_inter, Finset.map_inter]
      exact h'
    exact Finset.map_injective _ h''
  have hint2 : x0 ∩ z0 = y0 ∩ z0 := by
    have h := hs.2.2.2.2
    rw [insert_inter_insert hxe hze, insert_inter_insert hye hze] at h
    have hn1 : Fin.last n ∉ x0.map Fin.castSuccEmb ∩ z0.map Fin.castSuccEmb :=
      fun hh => hxe (Finset.mem_inter.mp hh).1
    have hn2 : Fin.last n ∉ y0.map Fin.castSuccEmb ∩ z0.map Fin.castSuccEmb :=
      fun hh => hye (Finset.mem_inter.mp hh).1
    have h' := congrArg (fun S => S.erase (Fin.last n)) h
    rw [Finset.erase_insert hn1, Finset.erase_insert hn2] at h'
    have h'' : (x0 ∩ z0).map Fin.castSuccEmb = (y0 ∩ z0).map Fin.castSuccEmb := by
      rw [Finset.map_inter, Finset.map_inter]
      exact h'
    exact Finset.map_injective _ h''
  exact hF x0 hx0 y0 hy0 z0 hz0 ⟨hxy0, hxz0, hyz0, hint1, hint2⟩

lemma F3_mono_succ (n : Nat) : F3 n ≤ F3 (n + 1) := by
  obtain ⟨F, hF, hFc⟩ := F3_spec n
  have hF' : SunflowerFree3 (F.image (fun A => insert (Fin.last n) (A.map Fin.castSuccEmb))) :=
    sunflowerFree3_image_insert hF
  have hcard : (F.image (fun A => insert (Fin.last n) (A.map Fin.castSuccEmb))).card = F.card := by
    rw [Finset.card_image_of_injective]
    intro A B h
    have hAe : Fin.last n ∉ A.map Fin.castSuccEmb := by
      intro hh
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hh
      exact Fin.castSucc_ne_last a ha
    have hBe : Fin.last n ∉ B.map Fin.castSuccEmb := by
      intro hh
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hh
      exact Fin.castSucc_ne_last a ha
    have h' : A.map Fin.castSuccEmb = B.map Fin.castSuccEmb := by
      have := congrArg (fun S => S.erase (Fin.last n)) h
      simpa [Finset.erase_insert, hAe, hBe] using this
    exact Finset.map_injective Fin.castSuccEmb h'
  calc F3 n = F.card := hFc.symm
    _ = (F.image (fun A => insert (Fin.last n) (A.map Fin.castSuccEmb))).card := hcard.symm
    _ ≤ F3 (n + 1) := F3_le_of_sunflowerFree hF'

lemma F3_mono : Monotone F3 := monotone_nat_of_le_succ F3_mono_succ
def bset {n : Nat} (A : Finset (Fin 2 × Fin n)) (i : Fin n) : Finset (Fin 2) :=
  Finset.univ.filter (fun b => (b, i) ∈ A)

def xOf {n : Nat} (A : Finset (Fin 2 × Fin n)) : Fin n → Bool :=
  fun i => decide (((0 : Fin 2), i) ∈ A) && decide (((1 : Fin 2), i) ∈ A)

def wOf {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i => x i = true)).card

def value {n : Nat} (A : Finset (Fin 2 × Fin n)) (i : Fin n) : ZMod 3 :=
  if ((0 : Fin 2), i) ∈ A then 1 else if ((1 : Fin 2), i) ∈ A then 2 else 0

def inFiber {n : Nat} (A : Finset (Fin 2 × Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ i, (x i = true ↔ (((0 : Fin 2), i) ∈ A ∧ ((1 : Fin 2), i) ∈ A))

noncomputable def fiber {n : Nat} (S : Finset (Finset (Fin 2 × Fin n))) (x : Fin n → Bool) :
    Finset (Finset (Fin 2 × Fin n)) := by
  classical
  exact S.filter (fun A => inFiber A x)

def psi {n : Nat} (x : Fin n → Bool) (A : Finset (Fin 2 × Fin n)) :
    {i : Fin n // x i = false} → ZMod 3 :=
  fun i => value A i.1

def pairOf (v : ZMod 3) : Finset (Fin 2) :=
  (Finset.univ : Finset (Fin 2)).filter (fun z => (z = 0 ∧ v = 1) ∨ (z = 1 ∧ v = 2))

lemma zmod3_cases (v : ZMod 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  have hlt := ZMod.val_lt (n := 3) v
  have hv : ((v.val : Nat) : ZMod 3) = v := by
    convert ZMod.natCast_val v using 1
    simp
  interval_cases h : v.val
  · left; rw [← hv]; norm_num
  · right; left; rw [← hv]; norm_num
  · right; right; rw [← hv]; norm_num

lemma mem_bset {n : Nat} {A : Finset (Fin 2 × Fin n)} {i : Fin n} {b : Fin 2} :
    b ∈ bset A i ↔ (b, i) ∈ A := by
  simp [bset]

lemma xOf_true_iff {n : Nat} {A : Finset (Fin 2 × Fin n)} {i : Fin n} :
    xOf A i = true ↔ (((0 : Fin 2), i) ∈ A ∧ ((1 : Fin 2), i) ∈ A) := by
  simp [xOf]

lemma inFiber_xOf {n : Nat} (A : Finset (Fin 2 × Fin n)) : inFiber A (xOf A) := by
  intro i
  rw [xOf_true_iff]

lemma inFiber_eq {n : Nat} {A : Finset (Fin 2 × Fin n)} {x y : Fin n → Bool}
    (hx : inFiber A x) (hy : inFiber A y) : x = y := by
  funext i
  have h1 := hx i
  have h2 := hy i
  cases hxi : x i <;> cases hyi : y i <;> simp_all

lemma mem_fiber {n : Nat} {S : Finset (Finset (Fin 2 × Fin n))} {x : Fin n → Bool}
    {A : Finset (Fin 2 × Fin n)} : A ∈ fiber S x ↔ A ∈ S ∧ inFiber A x := by
  classical
  simp [fiber]

lemma card_eq_sum_fiber {n : Nat} (S : Finset (Finset (Fin 2 × Fin n))) :
    S.card = ∑ x : Fin n → Bool, (fiber S x).card := by
  classical
  have H : Set.MapsTo (fun A => xOf (n := n) A) ↑S ↑(Finset.univ : Finset (Fin n → Bool)) := by
    intro A _
    simp
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fiber]
  constructor
  · rintro ⟨hAS, hxA⟩
    exact ⟨hAS, by rw [← hxA]; exact inFiber_xOf A⟩
  · rintro ⟨hAS, hxA⟩
    exact ⟨hAS, (inFiber_eq hxA (inFiber_xOf A)).symm⟩

lemma pairOf_inter (u v : ZMod 3) :
    pairOf u ∩ pairOf v = if u = v then pairOf u else ∅ := by
  rcases zmod3_cases u with rfl | rfl | rfl <;>
  rcases zmod3_cases v with rfl | rfl | rfl <;>
  decide

lemma pairOf_zero : pairOf 0 = ∅ := by decide
lemma pairOf_one : pairOf 1 = {0} := by decide
lemma pairOf_two : pairOf 2 = {1} := by decide

lemma pairOf_ap_inter (a b d : ZMod 3) :
    a + d = b + b →
      (pairOf a ∩ pairOf b = pairOf a ∩ pairOf d ∧
      pairOf a ∩ pairOf d = pairOf b ∩ pairOf d) := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
  rcases zmod3_cases b with rfl | rfl | rfl <;>
  rcases zmod3_cases d with rfl | rfl | rfl <;>
  decide

lemma value_eq_one_iff {n : Nat} (A : Finset (Fin 2 × Fin n)) (i : Fin n) :
    value A i = 1 ↔ ((0 : Fin 2), i) ∈ A := by
  by_cases h : ((0 : Fin 2), i) ∈ A
  · simp [value, h]
  · have h' : value A i = if ((1 : Fin 2), i) ∈ A then 2 else 0 := by simp [value, h]
    rw [h']
    simp [h]
    split <;> decide

lemma value_eq_two_iff {n : Nat} (A : Finset (Fin 2 × Fin n)) (i : Fin n)
    (h : ¬(((0 : Fin 2), i) ∈ A ∧ ((1 : Fin 2), i) ∈ A)) :
    value A i = 2 ↔ ((1 : Fin 2), i) ∈ A := by
  by_cases h0 : ((0 : Fin 2), i) ∈ A
  · have h1 : ((1 : Fin 2), i) ∉ A := fun h1 => h ⟨h0, h1⟩
    simp only [value, h0, ite_true, h1, ite_false] <;> decide
  · by_cases h1 : ((1 : Fin 2), i) ∈ A
    · simp only [value, h0, h1, ite_false, ite_true] <;> decide
    · simp only [value, h0, h1, ite_false] <;> decide

lemma mem_pairOf_zero (v : ZMod 3) : ((0 : Fin 2) ∈ pairOf v ↔ v = 1) := by
  rcases zmod3_cases v with rfl | rfl | rfl <;> decide

lemma mem_pairOf_one (v : ZMod 3) : ((1 : Fin 2) ∈ pairOf v ↔ v = 2) := by
  rcases zmod3_cases v with rfl | rfl | rfl <;> decide

lemma bset_eq_pairOf {n : Nat} {A : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hx : inFiber A x) {i : Fin n} (hi : x i = false) :
    bset A i = pairOf (value A i) := by
  have hnb : ¬(((0 : Fin 2), i) ∈ A ∧ ((1 : Fin 2), i) ∈ A) := by
    intro h
    have hx' := (hx i).mpr h
    rw [hi] at hx'
    exact Bool.noConfusion hx'
  ext z
  by_cases hz : z = 0
  · subst hz
    rw [mem_bset, mem_pairOf_zero, value_eq_one_iff]
  · have hz1 : z = 1 := Fin.eq_one_of_ne_zero z hz
    subst hz1
    rw [mem_bset, mem_pairOf_one, value_eq_two_iff A i hnb]

lemma bset_eq_univ_of_true {n : Nat} {A : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hx : inFiber A x) {i : Fin n} (hi : x i = true) :
    bset A i = Finset.univ := by
  have hboth := (hx i).mp hi
  ext z
  rw [mem_bset]
  exact ⟨fun _ => Finset.mem_univ _, fun _ => by
    fin_cases z
    · exact hboth.1
    · exact hboth.2⟩
lemma wOf_le {n : Nat} (x : Fin n → Bool) : wOf x ≤ n := by
  unfold wOf
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

lemma wOf_cons {n : Nat} (b : Bool) (y : Fin n → Bool) :
    wOf (Fin.cons b y) = wOf y + (if b then 1 else 0) := by
  have h1 : wOf y = ∑ i : Fin n, if y i = true then 1 else 0 := by
    unfold wOf
    rw [Finset.card_filter]
  rw [h1]
  unfold wOf
  rw [Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]
  ring

lemma card_subtype_false {n : Nat} (x : Fin n → Bool) :
    Fintype.card {i : Fin n // x i = false} = n - wOf x := by
  rw [Fintype.card_subtype]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = true)
  have hnot : (Finset.univ.filter (fun i => ¬ x i = true))
      = (Finset.univ.filter (fun i => x i = false)) := by
    apply Finset.filter_congr
    intro i _
    simp
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hsum
  unfold wOf
  omega

lemma sum_weight_pow (n : Nat) :
    (∑ x : Fin n → Bool, capsetCapacity ^ (n - wOf x)) = (1 + capsetCapacity) ^ n := by
  induction n with
  | zero =>
      simp [wOf]
  | succ n ih =>
      have hsum : (∑ x : Fin (n + 1) → Bool, capsetCapacity ^ (n + 1 - wOf x))
          = ∑ p : Bool × (Fin n → Bool),
              capsetCapacity ^ (n + 1 - wOf (Fin.cons p.1 p.2)) := by
        rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
          (fun p : Bool × (Fin n → Bool) =>
            capsetCapacity ^ (n + 1 - wOf (Fin.cons p.1 p.2)))
          (fun x : Fin (n + 1) → Bool => capsetCapacity ^ (n + 1 - wOf x))]
        intro p
        rw [Fin.consEquiv_apply]
      rw [hsum, Fintype.sum_prod_type]
      have hb : ∀ b : Bool,
          (∑ y : Fin n → Bool, capsetCapacity ^ (n + 1 - wOf (Fin.cons b y)))
            = (if b then 1 else capsetCapacity) * (1 + capsetCapacity) ^ n := by
        intro b
        have hterm : ∀ y : Fin n → Bool,
            capsetCapacity ^ (n + 1 - wOf (Fin.cons b y))
              = (if b then 1 else capsetCapacity) * capsetCapacity ^ (n - wOf y) := by
          intro y
          rw [wOf_cons]
          have hk := wOf_le y
          cases b
          · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
            have hexp : n + 1 - wOf y = (n - wOf y) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          · simp only [if_true]
            have hexp : n + 1 - (wOf y + 1) = n - wOf y := by omega
            rw [hexp, one_mul]
        calc (∑ y : Fin n → Bool, capsetCapacity ^ (n + 1 - wOf (Fin.cons b y)))
            = ∑ y : Fin n → Bool,
                (if b then 1 else capsetCapacity) * capsetCapacity ^ (n - wOf y) :=
              Finset.sum_congr rfl (fun y _ => hterm y)
          _ = (if b then 1 else capsetCapacity) *
                ∑ y : Fin n → Bool, capsetCapacity ^ (n - wOf y) :=
              (Finset.mul_sum _ _ _).symm
          _ = (if b then 1 else capsetCapacity) * (1 + capsetCapacity) ^ n := by rw [ih]
      calc (∑ b : Bool, ∑ y : Fin n → Bool,
              capsetCapacity ^ (n + 1 - wOf (Fin.cons b y)))
          = ∑ b : Bool, (if b then 1 else capsetCapacity) * (1 + capsetCapacity) ^ n :=
            Finset.sum_congr rfl (fun b _ => hb b)
        _ = (1 + capsetCapacity) * (1 + capsetCapacity) ^ n := by
            rw [Fintype.sum_bool]
            simp
            ring
        _ = (1 + capsetCapacity) ^ (n + 1) := by rw [mul_comm, pow_succ]
lemma not_both_of_inFiber_false {n : Nat} {A : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hx : inFiber A x) {i : Fin n} (hi : x i = false) :
    ¬(((0 : Fin 2), i) ∈ A ∧ ((1 : Fin 2), i) ∈ A) := by
  intro h
  have h' := (hx i).mpr h
  rw [hi] at h'
  exact Bool.noConfusion h'

lemma mem_of_inFiber_true {n : Nat} {E : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hE : inFiber E x) {i : Fin n} (hi : x i = true) (b : Fin 2) : (b, i) ∈ E := by
  have h := (hE i).mp hi
  by_cases hb : b = 0
  · subst hb; exact h.1
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst hb1; exact h.2

lemma psi_inj_on_fiber {n : Nat} {S : Finset (Finset (Fin 2 × Fin n))} {x : Fin n → Bool} :
    ∀ A ∈ fiber S x, ∀ B ∈ fiber S x, psi x A = psi x B → A = B := by
  intro A hA B hB h
  obtain ⟨-, hAx⟩ := mem_fiber.mp hA
  obtain ⟨-, hBx⟩ := mem_fiber.mp hB
  ext p
  obtain ⟨b, i⟩ := p
  by_cases hi : x i = true
  · have hA1 := mem_of_inFiber_true hAx hi b
    have hB1 := mem_of_inFiber_true hBx hi b
    simp [hA1, hB1]
  · have hi' : x i = false := by cases hx : x i <;> simp_all
    have hnbA := not_both_of_inFiber_false hAx hi'
    have hnbB := not_both_of_inFiber_false hBx hi'
    have hval : value A i = value B i := congrFun h ⟨i, hi'⟩
    by_cases hb : b = 0
    · subst hb
      calc ((0 : Fin 2), i) ∈ A ↔ value A i = 1 := (value_eq_one_iff A i).symm
        _ ↔ value B i = 1 := by rw [hval]
        _ ↔ ((0 : Fin 2), i) ∈ B := value_eq_one_iff B i
    · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
      subst hb1
      calc ((1 : Fin 2), i) ∈ A ↔ value A i = 2 := (value_eq_two_iff A i hnbA).symm
        _ ↔ value B i = 2 := by rw [hval]
        _ ↔ ((1 : Fin 2), i) ∈ B := value_eq_two_iff B i hnbB
lemma bset_inter_eq_of_ap {n : Nat} {A B D : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hA : inFiber A x) (hB : inFiber B x) (hD : inFiber D x) {i : Fin n} (hi : x i = false)
    (h : value A i + value D i = value B i + value B i) :
    bset A i ∩ bset B i = bset A i ∩ bset D i ∧
      bset A i ∩ bset D i = bset B i ∩ bset D i := by
  have h1 := pairOf_ap_inter (value A i) (value B i) (value D i) h
  constructor
  · rw [bset_eq_pairOf hA hi, bset_eq_pairOf hB hi, bset_eq_pairOf hD hi]
    exact h1.1
  · rw [bset_eq_pairOf hA hi, bset_eq_pairOf hB hi, bset_eq_pairOf hD hi]
    exact h1.2

lemma eq_of_two_smul {a b : ZMod 3} (h : a + a = b + b) : a = b := by
  have h2 : (2 : ZMod 3) * a = 2 * b := by rw [two_mul, two_mul]; exact h
  exact mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) h2

lemma inter_eq_of_bset_eq {n : Nat} {A B D : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hA : inFiber A x) (hB : inFiber B x) (hD : inFiber D x)
    (h : ∀ i, x i = false → bset A i ∩ bset B i = bset A i ∩ bset D i) :
    A ∩ B = A ∩ D := by
  ext p
  obtain ⟨b, i⟩ := p
  by_cases hi : x i = true
  · have h1 := mem_of_inFiber_true hA hi b
    have h2 := mem_of_inFiber_true hB hi b
    have h3 := mem_of_inFiber_true hD hi b
    simp [Finset.mem_inter, h1, h2, h3]
  · have hi' : x i = false := by cases hx : x i <;> simp_all
    have hbi := h i hi'
    have e1 : ((b, i) ∈ A ∩ B) ↔ (b ∈ bset A i ∩ bset B i) :=
      by simp only [Finset.mem_inter, mem_bset]
    have e2 : ((b, i) ∈ A ∩ D) ↔ (b ∈ bset A i ∩ bset D i) :=
      by simp only [Finset.mem_inter, mem_bset]
    rw [e1, e2, hbi]

lemma inter_eq_of_bset_eq' {n : Nat} {A B D : Finset (Fin 2 × Fin n)} {x : Fin n → Bool}
    (hA : inFiber A x) (hB : inFiber B x) (hD : inFiber D x)
    (h : ∀ i, x i = false → bset A i ∩ bset D i = bset B i ∩ bset D i) :
    A ∩ D = B ∩ D := by
  ext p
  obtain ⟨b, i⟩ := p
  by_cases hi : x i = true
  · have h1 := mem_of_inFiber_true hA hi b
    have h2 := mem_of_inFiber_true hB hi b
    have h3 := mem_of_inFiber_true hD hi b
    simp [Finset.mem_inter, h1, h2, h3]
  · have hi' : x i = false := by cases hx : x i <;> simp_all
    have hbi := h i hi'
    have e1 : ((b, i) ∈ A ∩ D) ↔ (b ∈ bset A i ∩ bset D i) :=
      by simp only [Finset.mem_inter, mem_bset]
    have e2 : ((b, i) ∈ B ∩ D) ↔ (b ∈ bset B i ∩ bset D i) :=
      by simp only [Finset.mem_inter, mem_bset]
    rw [e1, e2, hbi]
noncomputable def psiFin {n m : Nat} (x : Fin n → Bool)
    (e : {i : Fin n // x i = false} ≃ Fin m) (A : Finset (Fin 2 × Fin n)) : Fin m → ZMod 3 :=
  fun j => psi x A (e.symm j)

lemma isCapset_image_psi_fin {n m : Nat} {S : Finset (Finset (Fin 2 × Fin n))}
    (hS : SunflowerFree3 S) (x : Fin n → Bool)
    (e : {i : Fin n // x i = false} ≃ Fin m) :
    IsCapset ((fiber S x).image (psiFin x e)) := by
  intro a ha b hb c hc habc
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hAS, hAx⟩ := mem_fiber.mp hA
  obtain ⟨hBS, hBx⟩ := mem_fiber.mp hB
  obtain ⟨hDS, hDx⟩ := mem_fiber.mp hD
  by_contra hne
  have hAB : A ≠ B := by
    intro h
    exact hne (by rw [h])
  have hAD : A ≠ D := by
    intro h
    apply hne
    have hAD' : psiFin x e A = psiFin x e D := by rw [h]
    funext i
    have hi := congrFun habc i
    simp only [Pi.add_apply] at hi
    have hADi := congrFun hAD' i
    rw [hADi] at hi ⊢
    exact eq_of_two_smul hi
  have hBD : B ≠ D := by
    intro h
    apply hne
    have hBD' : psiFin x e D = psiFin x e B := by rw [h]
    funext i
    have hi := congrFun habc i
    simp only [Pi.add_apply] at hi
    have hBDi := congrFun hBD' i
    rw [hBDi] at hi
    exact add_right_cancel hi
  have hcoord : ∀ i : {i : Fin n // x i = false},
      value A i.1 + value D i.1 = value B i.1 + value B i.1 := by
    intro i
    have hi := congrFun habc (e i)
    simpa [psiFin, psi, Pi.add_apply] using hi
  have hsun : IsSunflower3 A B D := by
    refine ⟨hAB, hAD, hBD, ?_, ?_⟩
    · exact inter_eq_of_bset_eq hAx hBx hDx
        (fun i hi => (bset_inter_eq_of_ap hAx hBx hDx hi (hcoord ⟨i, hi⟩)).1)
    · exact inter_eq_of_bset_eq' hAx hBx hDx
        (fun i hi => (bset_inter_eq_of_ap hAx hBx hDx hi (hcoord ⟨i, hi⟩)).2)
  exact hS A hAS B hBS D hDS hsun
lemma card_fiber_le {n : Nat} (S : Finset (Finset (Fin 2 × Fin n)))
    (hS : SunflowerFree3 S) (x : Fin n → Bool) :
    (fiber S x).card ≤ capsetNum (n - wOf x) := by
  let m := Fintype.card {i : Fin n // x i = false}
  let e : {i : Fin n // x i = false} ≃ Fin m := Fintype.equivFin _
  have hm : m = n - wOf x := card_subtype_false x
  have hcap : IsCapset ((fiber S x).image (psiFin x e)) := isCapset_image_psi_fin hS x e
  have hcard : ((fiber S x).image (psiFin x e)).card = (fiber S x).card := by
    apply Finset.card_image_of_injOn
    intro A hA B hB h
    apply psi_inj_on_fiber A hA B hB
    funext i
    have hi := congrFun h (e i)
    simpa [psiFin] using hi
  have hle := capsetNum_le_of hcap
  rwa [hcard, hm] at hle

lemma card_le_of_sunflowerFree {n : Nat} {S : Finset (Finset (Fin 2 × Fin n))}
    (hS : SunflowerFree3 S) : (S.card : ℝ) ≤ (1 + capsetCapacity) ^ n := by
  have h1 : (S.card : ℝ) = ∑ x : Fin n → Bool, ((fiber S x).card : ℝ) := by
    rw [card_eq_sum_fiber, Nat.cast_sum]
  have h2 : ∀ x : Fin n → Bool,
      ((fiber S x).card : ℝ) ≤ capsetCapacity ^ (n - wOf x) := by
    intro x
    have hle : (fiber S x).card ≤ capsetNum (n - wOf x) := card_fiber_le S hS x
    have hcast : ((fiber S x).card : ℝ) ≤ (capsetNum (n - wOf x) : ℝ) := by
      exact_mod_cast hle
    exact le_trans hcast (capsetNum_le_capsetCapacity_pow _)
  calc (S.card : ℝ) = ∑ x : Fin n → Bool, ((fiber S x).card : ℝ) := h1
    _ ≤ ∑ x : Fin n → Bool, capsetCapacity ^ (n - wOf x) :=
        Finset.sum_le_sum (fun x _ => h2 x)
    _ = (1 + capsetCapacity) ^ n := sum_weight_pow n
lemma F3_two_mul_le (n : Nat) : (F3 (2 * n) : ℝ) ≤ (1 + capsetCapacity) ^ n := by
  obtain ⟨F, hF, hFc⟩ := F3_spec (2 * n)
  let e : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
  let G : Finset (Finset (Fin 2 × Fin n)) := F.image (fun A => A.map e.symm.toEmbedding)
  have hGcard : G.card = F.card := by
    apply Finset.card_image_of_injective
    intro A B h
    exact Finset.map_injective _ h
  have hG : SunflowerFree3 G := by
    intro A hA B hB D hD hs
    obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨D0, hD0, rfl⟩ := Finset.mem_image.mp hD
    have h1 : A0 ≠ B0 := fun h => hs.1 (by rw [h])
    have h2 : A0 ≠ D0 := fun h => hs.2.1 (by rw [h])
    have h3 : B0 ≠ D0 := fun h => hs.2.2.1 (by rw [h])
    have h4 : A0 ∩ B0 = A0 ∩ D0 := by
      have hh := hs.2.2.2.1
      rw [← Finset.map_inter, ← Finset.map_inter] at hh
      exact Finset.map_injective _ hh
    have h5 : A0 ∩ D0 = B0 ∩ D0 := by
      have hh := hs.2.2.2.2
      rw [← Finset.map_inter, ← Finset.map_inter] at hh
      exact Finset.map_injective _ hh
    exact hF A0 hA0 B0 hB0 D0 hD0 ⟨h1, h2, h3, h4, h5⟩
  calc (F3 (2 * n) : ℝ) = (F.card : ℝ) := by rw [← hFc]
    _ = (G.card : ℝ) := by rw [hGcard]
    _ ≤ (1 + capsetCapacity) ^ n := card_le_of_sunflowerFree hG

lemma aux_limsup_le {u : Nat → ℝ} {b : ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, u n ≤ b + ε) :
    Filter.limsup u Filter.atTop ≤ b := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hn⟩ := ha.exists
    have hn0 := hu n
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact Filter.limsup_le_of_le hcob (h ε hε)
lemma mu3S_le_sqrt : mu3S ≤ Real.sqrt (1 + capsetCapacity) := by
  have hC : (0:ℝ) ≤ capsetCapacity := capsetCapacity_nonneg
  have hmonoM : Monotone F3 := F3_mono
  have hC1pos : (0:ℝ) < 1 + capsetCapacity := by linarith
  have hratio : Filter.Tendsto (fun n : Nat => (((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have htop : Filter.Tendsto (fun n : Nat => (1 / 2 : ℝ) + ((n : ℝ)⁻¹)) Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun n : Nat => ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hconst : Filter.Tendsto (fun _ : Nat => (1 / 2 : ℝ)) Filter.atTop (nhds (1 / 2)) :=
        tendsto_const_nhds
      simpa using hconst.add h1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn)
      rw [le_div_iff₀ hnR]
      have hnat : n ≤ 2 * (n / 2 + 1) := by omega
      have hcast : (n : ℝ) ≤ 2 * (((n / 2 + 1 : Nat)) : ℝ) := by exact_mod_cast hnat
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn)
      have hnR0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
      rw [div_le_iff₀ hnR]
      have hcast1 : (((n / 2 + 1 : Nat)) : ℝ) = ((n / 2 : Nat) : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
        have hnat2 : 2 * (n / 2) ≤ n := by omega
        have hcast3 : ((2 * (n / 2) : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat2
        push_cast at hcast3
        linarith
      have hgoal : (((n / 2 : Nat) : ℝ) + 1) ≤ (1 / 2 + ((n : ℝ)⁻¹)) * (n : ℝ) := by
        have heq : (1 / 2 + ((n : ℝ)⁻¹)) * (n : ℝ) = (n : ℝ) / 2 + 1 := by
          field_simp
        rw [heq]
        linarith [hcast2]
      rw [hcast1]
      exact hgoal
  have hpowtend : Filter.Tendsto (fun n : Nat =>
      (1 + capsetCapacity) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt (1 + capsetCapacity))) := by
    have heq : (fun n : Nat => (1 + capsetCapacity) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ))) =
        (fun n : Nat => Real.exp (Real.log (1 + capsetCapacity) * ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)))) := by
      funext n
      rw [Real.rpow_def_of_pos hC1pos]
    rw [heq]
    have ht := (Real.continuous_exp.tendsto (Real.log (1 + capsetCapacity) * (1 / 2))).comp
      (tendsto_const_nhds.mul hratio)
    have hsqrt : Real.exp (Real.log (1 + capsetCapacity) * (1 / 2)) = Real.sqrt (1 + capsetCapacity) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hC1pos]
    rw [hsqrt] at ht
    exact ht
  unfold mu3S
  apply aux_limsup_le
  · intro n
    exact Real.rpow_nonneg (by positivity) _
  · intro ε hε
    have hevlt : ∀ᶠ n in Filter.atTop,
        (1 + capsetCapacity) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)) < Real.sqrt (1 + capsetCapacity) + ε :=
      hpowtend.eventually (Iio_mem_nhds (by linarith : Real.sqrt (1 + capsetCapacity) < Real.sqrt (1 + capsetCapacity) + ε))
    filter_upwards [hevlt, Filter.eventually_ge_atTop 1] with n hlt hn1
    have hFle : (F3 n : ℝ) ≤ (1 + capsetCapacity) ^ (n / 2 + 1) := by
      have hle1 : F3 n ≤ F3 (2 * (n / 2 + 1)) := hmonoM (by omega)
      have hle1R : (F3 n : ℝ) ≤ (F3 (2 * (n / 2 + 1)) : ℝ) := by exact_mod_cast hle1
      exact le_trans hle1R (F3_two_mul_le (n / 2 + 1))
    calc ((F3 n : ℝ)) ^ ((n : ℝ)⁻¹)
        ≤ ((1 + capsetCapacity) ^ (n / 2 + 1)) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hFle (by positivity)
      _ = (1 + capsetCapacity) ^ ((((n / 2 + 1 : Nat)) : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast (1 + capsetCapacity) (n / 2 + 1), ← Real.rpow_mul (by linarith : (0:ℝ) ≤ 1 + capsetCapacity)]
          congr 1
      _ ≤ Real.sqrt (1 + capsetCapacity) + ε := le_of_lt hlt
theorem prove_claim_14 : claim_14 := mu3S_le_sqrt

end Sub.S7485
