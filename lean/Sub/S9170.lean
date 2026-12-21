import Mathlib
import Audit.A2741

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9170

open Audit.A2741

open scoped BigOperators Classical
open scoped Matrix

lemma w481_linear_of_weak {F : Type} [Field F] [Fintype F] {N k d : ℕ}
    {C : Code F N} (hk0 : 0 < k) (hkN : k ≤ N)
    (hdim : Module.finrank F C = k) (hd : 0 < d)
    (hw : ∀ v ∈ C, v ≠ 0 → d ≤ wt v) :
    ∃ d', linear C k d' ∧ d ≤ d' := by
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hne : ∃ r, ∃ x ∈ C, x ≠ 0 ∧ wt x = r := ⟨_, v, hv, hv0, rfl⟩
  refine ⟨Nat.find hne, ⟨⟨hk0, hkN, hdim⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, hx0, hxx⟩ := Nat.find_spec hne
    rw [← hxx]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · constructor
    · exact Nat.find_spec hne
    · intro r hr
      exact Nat.find_min' hne hr
  · obtain ⟨x, hx, hx0, hxx⟩ := Nat.find_spec hne
    rw [← hxx]
    exact hw x hx hx0

lemma w481_ev_span {F : Type} [Field F] [Fintype F] {n : ℕ}
    (C : Code F n) :
    Submodule.span F (Set.range fun j : Fin n =>
      (LinearMap.proj j).comp (C.subtype : C →ₗ[F] (Fin n → F))) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  have h0 : ∀ j : Fin n, φ ((LinearMap.proj j).comp (C.subtype : C →ₗ[F] (Fin n → F))) = 0 :=
    fun j => ((Submodule.mem_dualAnnihilator φ).mp hφ) _ (Submodule.subset_span ⟨j, rfl⟩)
  let c₀ := (Module.evalEquiv F C).symm φ
  have hc₀ : ∀ j : Fin n, (c₀ : Fin n → F) j = 0 := by
    intro j
    have h := Module.apply_evalEquiv_symm_apply F C
      ((LinearMap.proj j).comp (C.subtype : C →ₗ[F] (Fin n → F))) φ
    rw [h0 j] at h
    exact h
  have : c₀ = 0 := by
    ext j
    exact hc₀ j
  rw [show φ = Module.evalEquiv F C c₀ from
    (Module.evalEquiv F C).apply_symm_apply φ |>.symm]
  rw [this]
  simp

lemma w481_infoSet {F : Type} [Field F] [Fintype F] {n k : ℕ}
    {C : Code F n} {d : ℕ} (hC : linear C k d) :
    ∃ S : Finset (Fin n), S.card = k ∧
      Function.Bijective (fun c : C => fun i : S => (c : Fin n → F) i.val) := by
  classical
  let ev : Fin n → (C →ₗ[F] F) :=
    fun j => (LinearMap.proj j).comp (C.subtype : C →ₗ[F] (Fin n → F))
  have hspan : Submodule.span F (Set.range ev) = ⊤ := w481_ev_span C
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' F ev
  haveI : Finite κ := Finite.of_injective a ha_inj
  letI : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ F (C →ₗ[F] F) := Module.Basis.mk ha_li (by rw [ha_span, hspan])
  have hb : ∀ t, b t = ev (a t) := fun t => Module.Basis.mk_apply ha_li _ t
  have hcard : Fintype.card κ = k := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Subspace.dual_finrank_eq, hC.1.2.2] at h1
    exact h1.symm
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ]
    exact hcard
  · let T : C →ₗ[F] (Finset.univ.image a → F) :=
      LinearMap.pi fun i : Finset.univ.image a =>
        (LinearMap.proj i.val).comp (C.subtype : C →ₗ[F] (Fin n → F))
    have hfin : Module.finrank F C =
        Module.finrank F (Finset.univ.image a → F) := by
      rw [hC.1.2.2, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
        Finset.card_image_of_injective _ ha_inj, Finset.card_univ, hcard]
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot]
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hcS : ∀ s : Finset.univ.image a, (c : Fin n → F) s.val = 0 := by
        intro s
        have h := congrFun hc s
        simpa [T] using h
      have hvan : ∀ f : C →ₗ[F] F, f c = 0 := by
        intro f
        have hf := b.sum_repr f
        calc f c = (∑ t, b.repr f t • b t) c := by rw [hf]
          _ = ∑ t, b.repr f t * ((ev (a t)) c) := by
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb]
          _ = 0 := by
              apply Finset.sum_eq_zero
              intro t _
              have hz : (ev (a t)) c = 0 := by
                have h := hcS ⟨a t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
                simpa [ev] using h
              rw [hz, mul_zero]
      exact (Module.finBasis F C).forall_coord_eq_zero_iff.mp (fun i => hvan _)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

lemma w481_charTwo {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hcard : Fintype.card F = q) (hev : Even q) : CharP F 2 := by
  obtain ⟨p, m, hp, hm, rfl⟩ := hq
  have hpp : Nat.Prime p := Nat.prime_iff.mpr hp
  have hp2 : p = 2 := by
    have h2dvd : (2 : ℕ) ∣ p ^ m := by
      obtain ⟨t, ht⟩ := hev
      exact ⟨t, by rw [ht]; ring⟩
    have hpdvd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hpdvd).symm
  subst hp2
  have hchar : ringChar F = 2 := by
    obtain ⟨t, htprime, htcard⟩ := FiniteField.card F (ringChar F)
    have ht0 : (t : ℕ) ≠ 0 := by
      intro h
      rw [h, pow_zero] at htcard
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      omega
    have h1 : ringChar F ∣ 2 := by
      apply htprime.dvd_of_dvd_pow
      have hdvd : ringChar F ∣ (ringChar F) ^ (t : ℕ) := dvd_pow_self _ ht0
      rw [← htcard] at hdvd
      rw [hcard] at hdvd
      exact hdvd
    exact (Nat.prime_dvd_prime_iff_eq htprime Nat.prime_two).mp h1
  exact hchar ▸ ringChar.charP F

lemma w481_sq_neg_one {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) (hmod : q % 4 = 1) : ∃ α : F, α ^ 2 = -1 := by
  have h : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff, hcard]
    omega
  obtain ⟨α, hα⟩ := h
  exact ⟨α, by rw [pow_two]; exact hα.symm⟩

lemma w481_sum_two_sq {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) (hodd : Odd q) : ∃ α β : F, α ^ 2 + β ^ 2 = -1 := by
  classical
  obtain ⟨t, ht⟩ := hodd
  let A : Finset F := Finset.univ.image (fun x : F => x ^ 2)
  let B : Finset F := Finset.univ.image (fun y : F => -1 - y ^ 2)
  have hB : B = A.image (fun a : F => -1 - a) := by
    ext s
    simp only [B, A, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ^ 2, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hcardB : B.card = A.card := by
    rw [hB, Finset.card_image_of_injective _
      (fun a b h => by have h2 := congrArg (fun x => -1 - x) h; simpa using h2)]
  have hfiber : ∀ b ∈ A, (Finset.univ.filter (fun a : F => a ^ 2 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hb
    have hsub : Finset.univ.filter (fun a : F => a ^ 2 = a₀ ^ 2) ⊆ {a₀, -a₀} := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp ha
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le a₀ {-a₀}).trans (by simp))
  have hA : q + 1 ≤ 2 * A.card := by
    have hle := Finset.card_le_mul_card_image Finset.univ 2 hfiber
    rw [Finset.card_univ, hcard] at hle
    have hle' : q ≤ 2 * A.card := hle
    omega
  have hAB : (A ∩ B).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr h
    have h1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have h2 : (A ∪ B).card ≤ q := by
      simpa [hcard] using Finset.card_le_univ (A ∪ B)
    omega
  obtain ⟨s, hs⟩ := hAB
  obtain ⟨hsA, hsB⟩ := Finset.mem_inter.mp hs
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hsA
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hsB
  exact ⟨x, y, by rw [hx, ← hy]; ring⟩

lemma w481_rate {k n s : ℕ} (hkn : k ≤ n) (hk : 0 < k) (hs : 0 < s)
    (hrate : (k : ℝ) / n > (s : ℝ) / ((s : ℝ) + 1)) :
    ((k : ℝ) - (s * (n - k) : ℕ)) / ((k + s * (n - k) : ℕ) : ℝ) > 0 ∧
      (k : ℝ) / ((k + s * (n - k) : ℕ) : ℝ) > 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [Nat.cast_zero, div_zero] at hrate
      have hnn : (0 : ℝ) ≤ (s : ℝ) / ((s : ℝ) + 1) :=
        div_nonneg (Nat.cast_nonneg s) (by positivity)
      linarith
    · exact_mod_cast h
  have hkc : (s : ℝ) * ((n : ℝ) - k) < k := by
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have h1 : (s : ℝ) / ((s : ℝ) + 1) * n < k := (lt_div_iff₀ hn0).mp hrate
    have h2 : (s : ℝ) * n < k * ((s : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hs1] at h1
      exact h1
    nlinarith [h2]
  have hc_cast : ((s * (n - k) : ℕ) : ℝ) = (s : ℝ) * ((n : ℝ) - k) := by
    rw [Nat.cast_mul, Nat.cast_sub hkn]
  have hN_cast : ((k + s * (n - k) : ℕ) : ℝ) = (k : ℝ) + (s : ℝ) * ((n : ℝ) - k) := by
    rw [Nat.cast_add, hc_cast]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs' : (0 : ℝ) ≤ (s : ℝ) * ((n : ℝ) - k) := by
    apply mul_nonneg (by positivity)
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  rw [hc_cast, hN_cast]
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [gt_iff_lt, lt_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + (s : ℝ) * ((n : ℝ) - k))]
    linarith

lemma w481_finrank_dual_add {F : Type} [Field F] {n : ℕ} (C : Code F n) :
    Module.finrank F (dual 1 C) + Module.finrank F C = n := by
  classical
  let Φ := (Pi.basisFun F (Fin n)).toDualEquiv
  let Ψ : (Fin n → F) →ₗ[F] Module.Dual F C :=
    (LinearMap.dualMap C.subtype).comp Φ.toLinearMap
  have hΦ : ∀ x y : Fin n → F, Φ x y = ∑ i, x i * y i := by
    intro x y
    simp [Φ, Module.Basis.toDualEquiv, Module.Basis.toDual]
  have hker : LinearMap.ker Ψ = dual 1 C := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx y hy
      have h1 : Ψ x ⟨y, hy⟩ = 0 := by rw [hx]; rfl
      simp only [Ψ, LinearMap.comp_apply, LinearMap.dualMap_apply,
        Submodule.coe_subtype] at h1
      have h1' : Φ x y = 0 := h1
      rw [hΦ] at h1'
      simpa using h1'
    · intro hx
      ext ⟨y, hy⟩
      simp only [Ψ, LinearMap.comp_apply, LinearMap.dualMap_apply,
        Submodule.coe_subtype, LinearMap.zero_apply]
      change Φ x y = 0
      rw [hΦ]
      simpa using hx y hy
  have hsurj : Function.Surjective Ψ := by
    intro z
    obtain ⟨φ, hφ⟩ :=
      LinearMap.dualMap_surjective_of_injective C.injective_subtype z
    obtain ⟨x, hx⟩ := Φ.surjective φ
    refine ⟨x, ?_⟩
    show Ψ x = z
    simp only [Ψ, LinearMap.comp_apply]
    have hx' : Φ.toLinearMap x = φ := hx
    rw [hx', hφ]
  have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hsurj, hker] at hrank
  have htop : Module.finrank F (⊤ : Submodule F (Module.Dual F C)) =
      Module.finrank F (Module.Dual F C) :=
    (LinearEquiv.ofTop _ rfl).finrank_eq
  have hdual : Module.finrank F (Module.Dual F C) = Module.finrank F C :=
    (Module.Basis.toDualEquiv (Module.Basis.ofVectorSpace F C)).finrank_eq.symm
  rw [htop, hdual, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  omega

lemma w481_doubleDual {F : Type} [Field F] [Fintype F] {n : ℕ} (C : Code F n) :
    dual 1 (dual 1 C) = C := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx y hy
    have h := hy x hx
    simp only [pow_one] at h ⊢
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have h1 := w481_finrank_dual_add C
    have h2 := w481_finrank_dual_add (dual 1 C)
    omega

lemma w481_sum_comp_surjective {F V W : Type} [Field F] [AddCommGroup V]
    [Module F V] [Fintype V] [AddCommGroup W] [Module F W] [Fintype W]
    (R : V →ₗ[F] W) (hR : Function.Surjective R) (g : W → ℂ) :
    (∑ v, g (R v)) = (Fintype.card (LinearMap.ker R) : ℂ) * ∑ w, g w := by
  classical
  have hfiber : ∀ w : W, (Finset.univ.filter (fun v => R v = w)).card =
      Fintype.card (LinearMap.ker R) := by
    intro w
    obtain ⟨v₀, hv₀⟩ := hR w
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun v hv => (⟨v - v₀, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hv).2, hv₀,
        sub_self]⟩ : LinearMap.ker R)) ?_ ?_ ?_
    · intro v _
      exact Finset.mem_univ _
    · intro a _ b _ hab
      have h := congrArg Subtype.val hab
      simp only at h
      exact sub_left_injective h
    · intro ⟨u, hu⟩ _
      refine ⟨u + v₀, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, LinearMap.mem_ker.mp hu, zero_add, hv₀]
      · apply Subtype.ext
        simp
  calc (∑ v, g (R v))
      = ∑ w, ∑ v ∈ Finset.univ.filter (fun v => R v = w), g (R v) :=
        (Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (R v))
          (fun v => g (R v))).symm
    _ = ∑ w, (Fintype.card (LinearMap.ker R) : ℂ) * g w := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_congr rfl (g := fun _ => g w) (fun v hv => by
          rw [(Finset.mem_filter.mp hv).2])]
        rw [Finset.sum_const, hfiber w, nsmul_eq_mul]
    _ = (Fintype.card (LinearMap.ker R) : ℂ) * ∑ w, g w := by
        rw [Finset.mul_sum]

lemma w481_dual_repr {F S : Type} [Field F] [Fintype S] [DecidableEq S]
    (φ' : (S → F) →ₗ[F] F) (u : S → F) :
    φ' u = ∑ s, φ' (Pi.single s 1) * u s := by
  have hu : u = ∑ s, u s • Pi.single s (1 : F) := by
    funext t
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · simp
  conv_lhs => rw [hu]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, smul_eq_mul, mul_comm]

lemma w481_EA_of_LCD {F : Type} [Field F] [Fintype F] {q N k d' : ℕ}
    (halpha : alphabet F q) (hN : 0 < N) {C : Code F N}
    (hlin : linear C k d') (hLCD : LCD C) : EA q N k d' (N - k) := by
  classical
  obtain ⟨hk0, hkN, hdim⟩ := hlin.1
  have hd0 : 0 < d' := hlin.2.1
  set c := N - k with hc
  have hdualrank : Module.finrank F (dual 1 C) = c := by
    have h := w481_finrank_dual_add C
    omega
  let bC : Module.Basis (Fin k) F C :=
    (Module.finBasis F C).reindex (finCongr hdim)
  let bD : Module.Basis (Fin c) F (dual 1 C) :=
    (Module.finBasis F (dual 1 C)).reindex (finCongr hdualrank)
  let φ : (Fin k → F) → (Fin N → F) := fun u =>
    ((bC.repr.symm ((Finsupp.linearEquivFunOnFinite F F (Fin k)).symm u) : C) :
      Fin N → F)
  let ψ : (Fin c → F) → (Fin N → F) := fun v =>
    ((bD.repr.symm ((Finsupp.linearEquivFunOnFinite F F (Fin c)).symm v) :
      dual 1 C) : Fin N → F)
  have hφmem : ∀ u, φ u ∈ C := fun u => (bC.repr.symm _).property
  have hψmem : ∀ v, ψ v ∈ dual 1 C := fun v => (bD.repr.symm _).property
  have hφinj : Function.Injective φ := by
    intro u u' h
    exact (Finsupp.linearEquivFunOnFinite F F (Fin k)).symm.injective
      (bC.repr.symm.injective (Subtype.ext h))
  have hψsurj : ∀ y ∈ dual 1 C, ∃ v, ψ v = y := by
    intro y hy
    obtain ⟨v, hv⟩ := bD.repr.symm.surjective ⟨y, hy⟩
    exact ⟨Finsupp.linearEquivFunOnFinite F F (Fin c) v, by
      simpa [ψ] using congrArg Subtype.val hv⟩
  have hψadd : ∀ v v', ψ (v + v') = ψ v + ψ v' := by
    intro v v'
    simp [ψ, map_add]
  have hψsmul : ∀ (a : F) v, ψ (a • v) = a • ψ v := by
    intro a v
    simp [ψ, map_smul]
  have hsum_inj : ∀ u v u' v', φ u + ψ v = φ u' + ψ v' → u = u' ∧ v = v' := by
    intro u v u' v' h
    have hmem : φ u - φ u' ∈ C ⊓ dual 1 C := by
      refine ⟨C.sub_mem (hφmem u) (hφmem u'), ?_⟩
      have heq : φ u - φ u' = ψ v' - ψ v := by
        calc φ u - φ u' = (φ u + ψ v) - (φ u' + ψ v) := by abel
          _ = (φ u' + ψ v') - (φ u' + ψ v) := by rw [h]
          _ = ψ v' - ψ v := by abel
      rw [heq]
      exact (dual 1 C).sub_mem (hψmem v') (hψmem v)
    rw [hLCD] at hmem
    have hφeq : φ u = φ u' :=
      sub_eq_zero.mp ((Submodule.mem_bot F).mp hmem)
    refine ⟨hφinj hφeq, ?_⟩
    have hψeq : ψ v = ψ v' := by
      rw [hφeq] at h
      exact add_left_cancel h
    exact (Finsupp.linearEquivFunOnFinite F F (Fin c)).symm.injective
      (bD.repr.symm.injective (Subtype.ext hψeq))

  have hwt_le : ∀ (S : Finset (Fin N)) (w : Fin N → F),
      (∀ t ∉ S, w t = 0) → wt w ≤ S.card := by
    intro S w hw
    unfold wt
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_filter] at ht
    by_contra htS
    exact ht.2 (hw t htS)
  have hd'le : d' ≤ N + 1 := by
    obtain ⟨x, -, -, hxw⟩ := hlin.2.2.1
    have hle : wt x ≤ N := by
      unfold wt
      calc (Finset.univ.filter (fun i => x i ≠ 0)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = N := Fintype.card_fin N
    omega
  let eF : F ≃ Fin q := Fintype.equivFinOfCardEq halpha.2

  let U : Enc q N k c := fun x b i =>
    if (fun j => eF.symm (x j)) =
        φ (fun j => eF.symm (i j)) + ψ (fun j => eF.symm (b j)) then 1 else 0
  refine ⟨k, c, rfl, by rw [hc, Nat.cast_sub hkN], U,
    ⟨halpha.1, hN, hd0, hd'le, ?_, ?_⟩⟩
  ·
    intro b b' i j
    set A := φ (fun j => eF.symm (i j)) + ψ (fun j => eF.symm (b j)) with hA
    set B := φ (fun t => eF.symm (j t)) + ψ (fun j => eF.symm (b' j)) with hB
    have hsum : (∑ x, star (U x b i) * U x b' j) = if A = B then 1 else 0 := by
      have hterm : ∀ x : Fin N → Fin q, star (U x b i) * U x b' j =
          (if (fun t => eF.symm (x t)) = A then (1 : ℂ) else 0) *
            (if (fun t => eF.symm (x t)) = B then (1 : ℂ) else 0) := by
        intro x
        show star (if _ = A then (1 : ℂ) else 0) * (if _ = B then (1 : ℂ) else 0) = _
        split_ifs <;> simp
      calc (∑ x, star (U x b i) * U x b' j)
          = ∑ x, (if (fun t => eF.symm (x t)) = A then (1 : ℂ) else 0) *
              (if (fun t => eF.symm (x t)) = B then (1 : ℂ) else 0) :=
            Finset.sum_congr rfl (fun x _ => hterm x)
        _ = if A = B then 1 else 0 := by
            by_cases hAB : A = B
            · rw [if_pos hAB]
              rw [hAB]
              rw [Finset.sum_eq_single (fun t => eF (B t))]
              · rw [if_pos (by funext t; simp [eF]), mul_one]
              · intro x _ hx
                rw [if_neg, mul_zero]
                intro hcon
                apply hx
                funext t
                have h := congrFun hcon t
                rw [← h]
                exact (eF.apply_symm_apply (x t)).symm
              · exact fun h => absurd (Finset.mem_univ _) h
            · rw [if_neg hAB]
              apply Finset.sum_eq_zero
              intro x _
              split_ifs with h1 h2
              · exact absurd (h1.symm.trans h2) hAB
              · simp
              · simp
              · simp
    rw [hsum]
    by_cases hAB : A = B
    · rw [if_pos hAB]
      obtain ⟨hi, hb⟩ := hsum_inj _ _ _ _ hAB
      have hij : i = j := by
        funext t
        exact eF.symm.injective (congrFun hi t)
      have hbb : b = b' := by
        funext t
        exact eF.symm.injective (congrFun hb t)
      rw [if_pos ⟨hbb, hij⟩]
    · rw [if_neg hAB, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hAB rfl
  ·
    intro S hS E hE
    obtain ⟨B, hB⟩ := hE

    let R : (Fin c → F) →ₗ[F] (S → F) :=
      { toFun := fun v s => (ψ v) s.val
        map_add' := by
          intro v v'
          funext s
          simp [hψadd]
        map_smul' := by
          intro a v
          funext s
          simp [hψsmul] }
    have hRsurj : Function.Surjective R := by
      rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff,
        Submodule.eq_bot_iff]
      intro φ' hφ'
      have hφ'R : ∀ v, φ' (R v) = 0 := fun v =>
        (Submodule.mem_dualAnnihilator φ').mp hφ' _ ⟨v, rfl⟩
      set t : S → F := fun s => φ' (Pi.single s 1) with ht

      let w : Fin N → F := fun j => if h : j ∈ S then t ⟨j, h⟩ else 0
      have hwC : w ∈ C := by
        have hwdual : w ∈ dual 1 (dual 1 C) := by
          intro y hy
          obtain ⟨v, hv⟩ := hψsurj y hy
          have hsum : (∑ j, w j * y j ^ 1) = ∑ s : S, t s * y s.val := by
            rw [← Finset.sum_subset (Finset.subset_univ S)
              (fun j _ hjS => by simp [w, hjS])]
            rw [← Finset.sum_attach S (fun j => w j * y j ^ 1),
              Finset.attach_eq_univ]
            apply Finset.sum_congr rfl
            intro s _
            simp [w, s.property]
          rw [hsum]
          calc (∑ s : S, t s * y s.val)
              = ∑ s : S, φ' (Pi.single s 1) * (R v) s := by
                apply Finset.sum_congr rfl
                intro s _
                show t s * y s.val = φ' (Pi.single s 1) * (R v) s
                rw [ht]
                congr 1
                show y s.val = (ψ v) s.val
                rw [hv]
            _ = φ' (R v) := (w481_dual_repr φ' (R v)).symm
            _ = 0 := hφ'R v
        rwa [w481_doubleDual] at hwdual
      have hwtw : wt w ≤ S.card := hwt_le S w (fun j hj => by simp [w, hj])
      have hw0 : w = 0 := by
        by_contra hw0
        have hge : d' ≤ wt w := hlin.2.2.2 ⟨w, hwC, hw0, rfl⟩
        omega
      have ht0 : t = 0 := by
        funext s
        have h := congrFun hw0 s.val
        simpa [w, s.property] using h
      refine LinearMap.ext fun u => ?_
      simp only [LinearMap.zero_apply]
      rw [w481_dual_repr φ' u]
      apply Finset.sum_eq_zero
      intro s _
      have : φ' (Pi.single s 1) = 0 := by
        have h := congrFun ht0 s
        simpa [ht] using h
      rw [this, zero_mul]

    let f : (S → F) → ℂ := fun t => B (fun s => eF (t s)) (fun s => eF (t s))
    have hq0 : (q : ℂ) ≠ 0 := by
      have hpos : 0 < q := halpha.1.pos
      exact_mod_cast hpos.ne'
    refine ⟨((Fintype.card (LinearMap.ker R) : ℂ) * ∑ t, f t) / (q : ℂ) ^ c,
      fun hk0 => absurd hk0 (by omega), ?_⟩
    intro i j

    have hcollapse : ∀ (b : Fin c → Fin q),
        (∑ x, ∑ y, star (U x b i) * E x y * U y b j) =
          E (fun t => eF ((φ (fun j => eF.symm (i j)) +
              ψ (fun j => eF.symm (b j))) t))
            (fun t => eF ((φ (fun t => eF.symm (j t)) +
              ψ (fun j => eF.symm (b j))) t)) := by
      intro b
      set A := φ (fun j => eF.symm (i j)) + ψ (fun j => eF.symm (b j)) with hA
      set Bv := φ (fun t => eF.symm (j t)) + ψ (fun j => eF.symm (b j)) with hBv
      have hdelta : ∀ (g : (Fin N → Fin q) → ℂ) (a : Fin N → F),
          (∑ x, (if (fun t => eF.symm (x t)) = a then (1 : ℂ) else 0) * g x) =
            g (fun t => eF (a t)) := by
        intro g a
        rw [Finset.sum_eq_single (fun t => eF (a t))]
        · rw [if_pos (by funext t; simp [eF]), one_mul]
        · intro x _ hx
          rw [if_neg, zero_mul]
          intro hcon
          apply hx
          funext t
          have h := congrFun hcon t
          rw [← h]
          exact (eF.apply_symm_apply (x t)).symm
        · exact fun h => absurd (Finset.mem_univ _) h
      have hterm : ∀ x y : Fin N → Fin q, star (U x b i) * E x y * U y b j =
          (if (fun t => eF.symm (x t)) = A then (1 : ℂ) else 0) *
            ((if (fun t => eF.symm (y t)) = Bv then (1 : ℂ) else 0) * E x y) := by
        intro x y
        show star (if _ = A then (1 : ℂ) else 0) * E x y *
            (if _ = Bv then (1 : ℂ) else 0) = _
        split_ifs <;> simp <;> ring
      have hinner : ∀ x : Fin N → Fin q,
          (∑ y, (if (fun t => eF.symm (y t)) = Bv then (1 : ℂ) else 0) * E x y) =
            E x (fun t => eF (Bv t)) :=
        fun x => hdelta (fun y => E x y) Bv
      calc (∑ x, ∑ y, star (U x b i) * E x y * U y b j)
          = ∑ x, (if (fun t => eF.symm (x t)) = A then (1 : ℂ) else 0) *
              E x (fun t => eF (Bv t)) := by
            apply Finset.sum_congr rfl
            intro x _
            calc (∑ y, star (U x b i) * E x y * U y b j)
                = ∑ y, (if (fun t => eF.symm (x t)) = A then (1 : ℂ) else 0) *
                    ((if (fun t => eF.symm (y t)) = Bv then (1 : ℂ) else 0) *
                      E x y) :=
                  Finset.sum_congr rfl (fun y _ => hterm x y)
              _ = (if (fun t => eF.symm (x t)) = A then (1 : ℂ) else 0) *
                    E x (fun t => eF (Bv t)) := by
                  rw [← Finset.mul_sum, hinner x]
        _ = E (fun t => eF (A t)) (fun t => eF (Bv t)) :=
            hdelta (fun x => E x (fun t => eF (Bv t))) A
    calc (∑ b, ∑ x, ∑ y, star (U x b i) * E x y * U y b j)
        = ∑ v : Fin c → F,
            E (fun t => eF ((φ (fun j => eF.symm (i j)) + ψ v) t))
              (fun t => eF ((φ (fun t => eF.symm (j t)) + ψ v) t)) := by
          rw [Finset.sum_congr rfl (fun b _ => hcollapse b)]
          exact Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin c => eF.symm))
            (fun v : Fin c → F =>
              E (fun t => eF ((φ (fun j => eF.symm (i j)) + ψ v) t))
                (fun t => eF ((φ (fun t => eF.symm (j t)) + ψ v) t)))
      _ = if i = j then (q : ℂ) ^ c *
            (((Fintype.card (LinearMap.ker R) : ℂ) * ∑ t, f t) / (q : ℂ) ^ c)
          else 0 := by
        by_cases hij : i = j
        · rw [hij, if_pos rfl]
          have hterm : ∀ v : Fin c → F,
              E (fun t => eF ((φ (fun t => eF.symm (j t)) + ψ v) t))
                  (fun t => eF ((φ (fun t => eF.symm (j t)) + ψ v) t)) =
                f ((fun s : S => (φ (fun t => eF.symm (j t))) s.val) + R v) := by
            intro v
            rw [hB]
            rw [if_pos (fun t _ => rfl)]
            rfl
          rw [Finset.sum_congr rfl (fun v _ => hterm v)]
          have hcount := w481_sum_comp_surjective R hRsurj
            (fun t => f ((fun s : S => (φ (fun t => eF.symm (j t))) s.val) + t))
          rw [hcount]
          have htrans : (∑ t, f ((fun s : S => (φ (fun t => eF.symm (j t))) s.val) + t)) =
              ∑ t, f t :=
            Equiv.sum_comp (Equiv.addLeft _) f
          rw [htrans, mul_div_cancel₀ _ (pow_ne_zero c hq0)]
        · rw [if_neg hij]
          apply Finset.sum_eq_zero
          intro v _
          rw [hB]
          rw [if_neg]
          intro hagree

          set w := φ (fun j => eF.symm (i j)) - φ (fun t => eF.symm (j t)) with hw
          have hwC : w ∈ C := C.sub_mem (hφmem _) (hφmem _)
          have hw0 : w ≠ 0 := by
            intro hw0
            have hφeq : φ (fun j => eF.symm (i j)) = φ (fun t => eF.symm (j t)) :=
              sub_eq_zero.mp hw0
            have hfun : (fun j => eF.symm (i j)) = (fun t => eF.symm (j t)) :=
              hφinj hφeq
            apply hij
            funext t
            exact eF.symm.injective (congrFun hfun t)
          have hsupp : ∀ t ∉ S, w t = 0 := by
            intro t ht
            have h := hagree t ht
            have h2 : (φ (fun j => eF.symm (i j)) + ψ v) t =
                (φ (fun t => eF.symm (j t)) + ψ v) t :=
              eF.injective h
            simp only [Pi.add_apply] at h2
            have h3 : (φ (fun j => eF.symm (i j))) t =
                (φ (fun t => eF.symm (j t))) t := add_right_cancel h2
            simp [hw, h3]
          have hge : d' ≤ wt w := hlin.2.2.2 ⟨w, hwC, hw0, rfl⟩
          have hle : wt w ≤ S.card := hwt_le S w hsupp
          omega

lemma w481_master {F : Type} [Field F] [Fintype F] {q n k d s : ℕ}
    (halpha : alphabet F q) (hq : IsPrimePow q)
    (hC : ∃ C₀ : Code F n, linear C₀ k d)
    (hk : 0 < k) (hkn : k ≤ n) (hd : 0 < d)
    (γ : Fin s → F) (hγsq : ∑ j, (γ j) ^ 2 = 0) (hγne : ∃ j, γ j ≠ 0)
    (hs : 2 ≤ s) (hrate : (k : ℝ) / n > (s : ℝ) / ((s : ℝ) + 1)) :
    scaledLCD F q k d s (k + s * (n - k)) (s * (n - k)) := by
  classical
  obtain ⟨C₀, hlin₀⟩ := hC
  obtain ⟨S, hScard, hSbij⟩ := w481_infoSet hlin₀
  have hScardC : (Sᶜ).card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hScard]

  let e₁ : Fin k ≃ S := ((Finset.equivFin S).trans (finCongr hScard)).symm
  let e₂ : Fin (n - k) ≃ ↥(Sᶜ) := ((Finset.equivFin Sᶜ).trans (finCongr hScardC)).symm
  let msg : Fin k → Fin n := fun i => (e₁ i).val
  let par : Fin (n - k) → Fin n := fun u => (e₂ u).val
  let eN : Fin (k + s * (n - k)) ≃ Fin k ⊕ (Fin s × Fin (n - k)) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

  let Φ : (Fin n → F) →ₗ[F] (Fin (k + s * (n - k)) → F) :=
    { toFun := fun v j => Sum.elim (fun i => v (msg i)) (fun p => γ p.1 * v (par p.2)) (eN j)
      map_add' := by
        intro v w
        funext j
        cases h : eN j <;> simp [h, Pi.add_apply, mul_add]
      map_smul' := by
        intro a v
        funext j
        cases h : eN j <;> simp [h, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hΦapply : ∀ v j, Φ v j =
      Sum.elim (fun i => v (msg i)) (fun p => γ p.1 * v (par p.2)) (eN j) :=
    fun v j => rfl

  have hΦinj : Function.Injective Φ := by
    intro v w hvw
    funext t
    by_cases ht : t ∈ S
    · obtain ⟨i, hi⟩ := e₁.surjective ⟨t, ht⟩
      have hti : msg i = t := congrArg Subtype.val hi
      have h := congrFun hvw (eN.symm (Sum.inl i))
      rw [hΦapply, hΦapply, eN.apply_symm_apply] at h
      change v (msg i) = w (msg i) at h
      rw [hti] at h
      exact h
    · obtain ⟨u, hu⟩ := e₂.surjective ⟨t, Finset.mem_compl.mpr ht⟩
      have htu : par u = t := congrArg Subtype.val hu
      obtain ⟨j0, hj0⟩ := hγne
      have h := congrFun hvw (eN.symm (Sum.inr (j0, u)))
      rw [hΦapply, hΦapply, eN.apply_symm_apply] at h
      change γ j0 * v (par u) = γ j0 * w (par u) at h
      rw [htu] at h
      exact mul_left_cancel₀ hj0 h
  let C' : Code F (k + s * (n - k)) := Submodule.map Φ C₀
  have hdimC' : Module.finrank F C' = k := by
    have h1 : Module.finrank F C' = Module.finrank F C₀ :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hΦinj C₀).symm
    rw [h1, hlin₀.1.2.2]

  have hwt : ∀ v : Fin n → F, wt (Φ v) =
      (∑ i : S, if v i.val ≠ 0 then 1 else 0) +
        ∑ t : Fin s, ∑ u : Fin (n - k), if γ t * v (par u) ≠ 0 then 1 else 0 := by
    intro v
    have h1 : wt (Φ v) = ∑ j, if (Φ v) j ≠ 0 then 1 else 0 := by
      rw [wt, Finset.card_filter]
    rw [h1, ← Equiv.sum_comp eN.symm (fun j => if (Φ v) j ≠ 0 then 1 else 0),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · rw [← Equiv.sum_comp e₁ (fun y : S => if v y.val ≠ 0 then 1 else 0)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hΦapply, eN.apply_symm_apply]
      rfl
    · apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro u _
      rw [hΦapply, eN.apply_symm_apply]
      rfl

  have hwtv : ∀ v : Fin n → F, wt v =
      (∑ i : S, if v i.val ≠ 0 then 1 else 0) +
        (∑ u : ↥(Sᶜ), if v u.val ≠ 0 then 1 else 0) := by
    intro v
    rw [wt, Finset.card_filter,
      ← Finset.sum_add_sum_compl S (fun j => if v j ≠ 0 then 1 else 0),
      ← Finset.sum_attach S (fun j => if v j ≠ 0 then 1 else 0),
      ← Finset.sum_attach Sᶜ (fun j => if v j ≠ 0 then 1 else 0),
      Finset.attach_eq_univ, Finset.attach_eq_univ]

  obtain ⟨j0, hj0⟩ := hγne
  have hlow : ∀ v ∈ C₀, v ≠ 0 → d ≤ wt (Φ v) := by
    intro v hv hv0
    have hd0 : d ≤ wt v := hlin₀.2.2.2 ⟨v, hv, hv0, rfl⟩
    have hB : (∑ u : ↥(Sᶜ), if v u.val ≠ 0 then 1 else 0) ≤
        ∑ t : Fin s, ∑ u : Fin (n - k), if γ t * v (par u) ≠ 0 then 1 else 0 := by
      have h1 : (∑ u : ↥(Sᶜ), if v u.val ≠ 0 then 1 else 0) =
          ∑ u : Fin (n - k), if γ j0 * v (par u) ≠ 0 then 1 else 0 := by
        rw [← Equiv.sum_comp e₂ (fun y : ↥(Sᶜ) => if v y.val ≠ 0 then 1 else 0)]
        apply Finset.sum_congr rfl
        intro u _
        change (if v (par u) ≠ 0 then 1 else 0) =
          (if γ j0 * v (par u) ≠ 0 then 1 else 0)
        by_cases hu : v (par u) = 0
        · simp [hu]
        · rw [if_pos hu, if_pos (mul_ne_zero hj0 hu)]
      rw [h1]
      exact Finset.single_le_sum (f := fun t => ∑ u, if γ t * v (par u) ≠ 0 then 1 else 0)
          (fun t _ => Finset.sum_nonneg (fun u _ => Nat.zero_le _))
        (Finset.mem_univ j0)
    rw [hwt v]
    exact le_trans (hwtv v ▸ hd0) (Nat.add_le_add_left hB _)

  obtain ⟨w₀, hw₀, hw₀0, hww₀⟩ := hlin₀.2.2.1
  have hw₀Φ : wt (Φ w₀) ≤ s * d - 1 := by
    rw [hwt w₀]

    have hAB : (∑ i : S, if w₀ i.val ≠ 0 then 1 else 0) +
        (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) = d := by
      rw [← hww₀]
      exact (hwtv w₀).symm
    have hA1 : 1 ≤ ∑ i : S, if w₀ i.val ≠ 0 then 1 else 0 := by
      by_contra h
      push_neg at h
      have h0 : (∑ i : S, if w₀ i.val ≠ 0 then 1 else 0) = 0 := by omega
      have hzero : ∀ i : S, w₀ i.val = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Nat.zero_le _)).mp h0 i (Finset.mem_univ i)
        by_contra hi
        rw [if_pos hi] at this
        exact one_ne_zero this
      have : (fun c : C₀ => fun i : S => (c : Fin n → F) i.val) ⟨w₀, hw₀⟩ =
          (fun c : C₀ => fun i : S => (c : Fin n → F) i.val) 0 := by
        funext i
        simp [hzero i]
      exact hw₀0 (by simpa using congrArg Subtype.val (hSbij.1 this))
    have hB1 : (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) ≤ d - 1 := by omega
    have hblock : ∀ t : Fin s,
        (∑ u : Fin (n - k), if γ t * w₀ (par u) ≠ 0 then 1 else 0) ≤
          ∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0 := by
      intro t
      rw [← Equiv.sum_comp e₂ (fun y : ↥(Sᶜ) => if w₀ y.val ≠ 0 then 1 else 0)]
      apply Finset.sum_le_sum
      intro u _
      change (if γ t * w₀ (par u) ≠ 0 then 1 else 0) ≤
        (if w₀ (par u) ≠ 0 then 1 else 0)
      by_cases hu : w₀ (par u) = 0
      · simp [hu]
      · rw [if_pos hu]
        split_ifs <;> simp
    have hsum : (∑ t : Fin s, ∑ u : Fin (n - k), if γ t * w₀ (par u) ≠ 0 then 1 else 0) ≤
        s * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) := by
      calc (∑ t : Fin s, ∑ u : Fin (n - k), if γ t * w₀ (par u) ≠ 0 then 1 else 0)
          ≤ ∑ _t : Fin s, (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) :=
            Finset.sum_le_sum (fun t _ => hblock t)
        _ = s * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) := by
            simp [Finset.sum_const]
    have hstep : (s - 1) * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) ≤ (s - 1) * d - 1 := by
      have e : (s - 1) * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) ≤ (s - 1) * (d - 1) :=
        Nat.mul_le_mul_left _ hB1
      have e2 : (s - 1) * (d - 1) = (s - 1) * d - (s - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hs1 : 1 ≤ s := by omega
    have hsB : s * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) =
        (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) + (s - 1) *
          (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs1]
      rw [Nat.add_mul, one_mul, add_comm]
    have hsd : s * d = d + (s - 1) * d := by
      conv_lhs => rw [← Nat.sub_add_cancel hs1]
      rw [Nat.add_mul, one_mul, add_comm]
    calc (∑ i : S, if w₀ i.val ≠ 0 then 1 else 0) +
          (∑ t : Fin s, ∑ u : Fin (n - k), if γ t * w₀ (par u) ≠ 0 then 1 else 0)
        ≤ (∑ i : S, if w₀ i.val ≠ 0 then 1 else 0) +
          s * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) :=
          Nat.add_le_add_left hsum _
      _ = ((∑ i : S, if w₀ i.val ≠ 0 then 1 else 0) +
          (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0)) +
          (s - 1) * (∑ u : ↥(Sᶜ), if w₀ u.val ≠ 0 then 1 else 0) := by
          rw [hsB]; ring
      _ ≤ d + ((s - 1) * d - 1) := Nat.add_le_add (le_of_eq hAB) hstep
      _ = s * d - 1 := by
          have hpos : 1 ≤ (s - 1) * d :=
            Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
          omega

  obtain ⟨d', hlin', hdle'⟩ := w481_linear_of_weak hk
    (by omega : k ≤ k + s * (n - k)) hdimC' hd (fun v hv hv0 => by
      obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hv
      exact hlow v₀ hv₀ (fun h => hv0 (by rw [h]; exact map_zero Φ)))
  have hd'le : d' ≤ s * d - 1 := by
    have hmem : wt (Φ w₀) ∈
        {r : ℕ | ∃ x ∈ C', x ≠ 0 ∧ wt x = r} :=
      ⟨Φ w₀, Submodule.mem_map_of_mem hw₀, (by
        intro h
        apply hw₀0
        exact hΦinj (by rw [h, map_zero])), rfl⟩
    exact (hlin'.2.2.2 hmem).trans hw₀Φ

  have hgram : ∀ c c' : Fin n → F,
      (∑ j, (Φ c) j * (Φ c') j) =
        (∑ i : S, c i.val * c' i.val) +
          (∑ t, (γ t) ^ 2) * (∑ u : ↥(Sᶜ), c u.val * c' u.val) := by
    intro c c'
    rw [← Equiv.sum_comp eN.symm (fun j => (Φ c) j * (Φ c') j),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp e₁ (fun y : S => c y.val * c' y.val),
      ← Equiv.sum_comp e₂ (fun y : ↥(Sᶜ) => c y.val * c' y.val)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [hΦapply, hΦapply, eN.apply_symm_apply]
      rfl
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [hΦapply, hΦapply, eN.apply_symm_apply]
      change γ t * c (par u) * (γ t * c' (par u)) =
        (γ t) ^ 2 * (c (e₂ u).val * c' (e₂ u).val)
      ring

  have hLCD : LCD C' := by
    rw [LCD, Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hvC', hvdual⟩ := Submodule.mem_inf.mp hv
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hvC'
    have horth : ∀ c' ∈ C₀, (∑ i : S, c i.val * c' i.val) = 0 := by
      intro c' hc'
      have h0 := hvdual (Φ c') (Submodule.mem_map_of_mem hc')
      simp only [pow_one] at h0
      rw [hgram c c', hγsq, zero_mul, add_zero] at h0
      exact h0
    have hcS : ∀ i : S, c i.val = 0 := by
      intro i
      obtain ⟨x, hcr⟩ := hSbij.2 (Pi.single i 1)
      obtain ⟨c', hc'⟩ := x
      have h0 := horth c' hc'
      have h0' : (∑ j : S, c j.val * (Pi.single i 1 : S → F) j) = 0 := by
        rw [← h0]
        apply Finset.sum_congr rfl
        intro j _
        rw [← congrFun hcr j]
      have hsum : (∑ j : S, c j.val * (Pi.single i 1 : S → F) j) = c i.val := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have hb0 : (Pi.single i (1 : F) : S → F) b = 0 := by simp [Pi.single_apply, hb]
          rw [hb0, mul_zero]
        · simp
      rw [hsum] at h0'
      exact h0'
    have hres : (fun c₀ : C₀ => fun i : S => (c₀ : Fin n → F) i.val) ⟨c, hc⟩ =
        (fun c₀ : C₀ => fun i : S => (c₀ : Fin n → F) i.val) 0 := by
      funext i
      simp [hcS i]
    have hc0 : c = 0 := by simpa using congrArg Subtype.val (hSbij.1 hres)
    rw [hc0]
    exact map_zero Φ

  have hdualrank : Module.finrank F (dual 1 C') = s * (n - k) := by
    have h1 := w481_finrank_dual_add C'
    rw [hdimC'] at h1
    omega
  let b : Module.Basis (Fin ((k + s * (n - k)) - k)) F (dual 1 C') :=
    (Module.finBasis F (dual 1 C')).reindex
      (finCongr (hdualrank.trans (by omega)))
  let H : Mat F ((k + s * (n - k)) - k) (k + s * (n - k)) :=
    Matrix.of (fun i j => (b i : Fin (k + s * (n - k)) → F) j)
  have hHrow : ∀ i, H i = (b i : Fin (k + s * (n - k)) → F) := fun i => rfl
  have hLIrows : LinearIndependent F (fun i => H i) := by
    have h := b.linearIndependent
    have h2 : (fun i => H i) = (dual 1 C').subtype ∘ b := by
      funext i
      rfl
    rw [h2]
    exact h.map (f := (dual 1 C').subtype) (by rw [Submodule.ker_subtype]; exact disjoint_bot_right)
  have hspan : Submodule.span F (Set.range fun i => H i) = dual 1 C' := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      show H i ∈ dual 1 C'
      rw [hHrow]
      exact (b i).property
    · intro y hy
      have hy' := b.sum_repr ⟨y, hy⟩
      have hyeq : y = ∑ i, (b.repr ⟨y, hy⟩ i) • H i := by
        have h2 := congrArg ((dual 1 C').subtype) hy'
        simp only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] at h2
        exact h2.symm
      rw [hyeq]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hcheck : checkM H C' := ⟨hLIrows, hspan⟩

  have hrank : (H * H.transpose).rank = s * (n - k) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun F _) (Pi.basisFun F _),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    have hker : LinearMap.ker (H * H.transpose).mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro y hy
      rw [Matrix.mulVecLin_apply] at hy
      set z := H.transpose *ᵥ y with hz
      have hHz : H *ᵥ z = 0 := by rw [hz, Matrix.mulVec_mulVec]; exact hy
      have hzeq : z = ∑ i, y i • H i := by
        funext j
        rw [hz]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      have hzdual : z ∈ dual 1 C' := by
        rw [hzeq]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
          (hspan ▸ Submodule.subset_span ⟨i, rfl⟩))
      have hzC : z ∈ C' := by
        have h1 : z ∈ dual 1 (dual 1 C') := by
          intro w hw
          have hw_eq : w = ∑ i, (b.repr ⟨w, hw⟩ i) • H i := by
            have hy' := b.sum_repr ⟨w, hw⟩
            have h2 := congrArg ((dual 1 C').subtype) hy'
            simp only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] at h2
            exact h2.symm
          have hrow0 : ∀ i, (∑ j, z j * H i j) = 0 := by
            intro i
            have h := congrFun hHz i
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
            rw [← h]
            apply Finset.sum_congr rfl
            intro j _
            rw [mul_comm]
          rw [hw_eq]
          simp only [pow_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro i _
          have he : (∑ j, z j * ((b.repr ⟨w, hw⟩ i) * H i j)) =
              (b.repr ⟨w, hw⟩ i) * (∑ j, z j * H i j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [he, hrow0 i, mul_zero]
        rwa [w481_doubleDual] at h1
      have hz0 : z = 0 := by
        have hmem : z ∈ C' ⊓ dual 1 C' := ⟨hzC, hzdual⟩
        exact (Submodule.mem_bot F).mp (hLCD ▸ hmem)
      have hy0 : ∀ i, y i = 0 := by
        intro i
        have hsum : ∑ i, y i • H i = 0 := by rw [← hzeq]; exact hz0
        exact (linearIndependent_iff'.mp hLIrows Finset.univ y
          (by simpa using hsum)) i (Finset.mem_univ i)
      funext i
      exact hy0 i
    have hsurj : Function.Surjective (H * H.transpose).mulVecLin := by
      have hfin : Module.finrank F (Fin ((k + s * (n - k)) - k) → F) =
          Module.finrank F (Fin ((k + s * (n - k)) - k) → F) := rfl
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
        (LinearMap.ker_eq_bot.mp hker)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hNpos : 0 < k + s * (n - k) := by omega
  have hEA : EA q (k + s * (n - k)) (k : ℤ) d' ((s * (n - k) : ℕ) : ℤ) := by
    have h := w481_EA_of_LCD halpha hNpos hlin' hLCD
    have h2 : ((k + s * (n - k) : ℕ) : ℤ) - (k : ℤ) = ((s * (n - k) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn]
      push_cast
      ring
    rwa [h2] at h
  exact ⟨d', C', H, hdle', hd'le, hlin', hLCD, hcheck, hrank, hEA,
    (w481_rate hkn hk (by omega) hrate).1, (w481_rate hkn hk (by omega) hrate).2⟩

theorem w481_claim26 : claim_26 := by
  intro q n k d F _ _ halpha hC
  obtain ⟨C₀, hlin₀⟩ := hC
  have hk : 0 < k := hlin₀.1.1
  have hkn : k ≤ n := hlin₀.1.2.1
  have hd : 0 < d := hlin₀.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro hev hrate
    haveI : CharP F 2 := w481_charTwo halpha.1 halpha.2 hev
    have hγsq : ∑ j, (![1, 1] j : F) ^ 2 = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow]
      have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
      linear_combination h2
    have hγne : ∃ j, (![1, 1] j : F) ≠ 0 := ⟨0, by simp⟩
    rw [show 2 * n - k = k + 2 * (n - k) by omega,
      show 2 * n - 2 * k = 2 * (n - k) by omega]
    refine w481_master halpha halpha.1 ⟨C₀, hlin₀⟩ hk hkn hd ![1, 1] hγsq hγne
      (by norm_num) ?_
    have h : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
    rw [h]
    exact hrate
  · intro hmod hrate
    obtain ⟨α, hα⟩ := w481_sq_neg_one halpha.2 hmod
    have hγsq : ∑ j, (![1, α, 0] j : F) ^ 2 = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, one_pow, zero_pow (two_ne_zero), add_zero]
      rw [hα]
      exact add_neg_cancel 1
    have hγne : ∃ j, (![1, α, 0] j : F) ≠ 0 := ⟨0, by simp⟩
    rw [show 3 * n - 2 * k = k + 3 * (n - k) by omega,
      show 3 * n - 3 * k = 3 * (n - k) by omega]
    refine w481_master halpha halpha.1 ⟨C₀, hlin₀⟩ hk hkn hd ![1, α, 0] hγsq hγne
      (by norm_num) ?_
    have h : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = 3 / 4 := by norm_num
    rw [h]
    exact hrate
  · intro hmod hrate
    obtain ⟨α, β, hαβ⟩ := w481_sum_two_sq halpha.2 ⟨q / 2, by omega⟩
    have hγsq : ∑ j, (![1, α, β, 0] j : F) ^ 2 = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, one_pow,
        zero_pow (two_ne_zero), add_zero]
      linear_combination hαβ
    have hγne : ∃ j, (![1, α, β, 0] j : F) ≠ 0 := ⟨0, by simp⟩
    rw [show 4 * n - 3 * k = k + 4 * (n - k) by omega,
      show 4 * n - 4 * k = 4 * (n - k) by omega]
    refine w481_master halpha halpha.1 ⟨C₀, hlin₀⟩ hk hkn hd ![1, α, β, 0] hγsq hγne
      (by norm_num) ?_
    have h : ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1) = 4 / 5 := by norm_num
    rw [h]
    exact hrate

theorem prove_claim_26 :
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F], alphabet F q →
    (∃ C : Code F n, linear C k d) →
      (Even q → (k : ℝ)/n > 2/3 → scaledLCD F q k d 2 (2*n-k) (2*n-2*k)) ∧
      (q%4 = 1 → (k : ℝ)/n > 3/4 → scaledLCD F q k d 3 (3*n-2*k) (3*n-3*k)) ∧
      (q%4 = 3 → (k : ℝ)/n > 4/5 → scaledLCD F q k d 4 (4*n-3*k) (4*n-4*k))
 :=
  w481_claim26

end Sub.S9170
