import Audit.A2706
import Audit.A2706s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4859

theorem first_of_second (h : Audit.A2706s13.claim_1) : Audit.A2706.claim_13 := by
  intro p n _ α hα x hx
  have hn : n ≠ 0 := Audit.A2706.primElem_ne_zero_n hα
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hm : 0 < p ^ n - 1 := Audit.A2706.primElem_card_pos hα
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  haveI : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = p ^ n := Audit.A2706.gf_fintype_card hn
  have hαm : α ^ (p ^ n - 1) = 1 := Audit.A2706.primElem_pow_eq_one hα
  have hord : orderOf α = p ^ n - 1 := by
    have h1 : orderOf α = orderOf (Units.mk0 α hα.1) := orderOf_units (y := Units.mk0 α hα.1)
    rw [h1]
    exact Audit.A2706.primElem_orderOf hα
  have hfin : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (GaloisField p n)) = n := by
    rw [finrank_top]
    exact GaloisField.finrank p hn
  have hrep : ∀ y : GaloisField p n, y ∈ (⊤ : Submodule (ZMod p) (GaloisField p n)) ↔
      y = 0 ∨ ∃ e ∈ (Finset.univ : Finset (ZMod (p ^ n - 1))), y = α ^ e.val := by
    intro y
    constructor
    · intro _
      rcases eq_or_ne y 0 with h0 | h0
      · exact Or.inl h0
      · right
        obtain ⟨i, hi, hiy⟩ := hα.2 y h0
        exact ⟨(i : ZMod (p ^ n - 1)), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]; exact hiy.symm⟩
    · intro _
      exact Submodule.mem_top
  have hxs : (Finset.univ : Finset (ZMod (p ^ n - 1))).card = p ^ n - 1 := by
    rw [Finset.card_univ, ZMod.card]
  have key := h p n n (GaloisField p n) (Fact.out) hnpos hcard α hα.1 hord ⊤ hfin Finset.univ hxs hrep
  have hxlog : x = α ^ (Audit.A2706.elogZ α x).val := (Audit.A2706.expZ_elogZ hα x hx).symm
  have hne : α * x ≠ 0 := mul_ne_zero hα.1 hx
  have hmem : α * x ∈ Submodule.map ((LinearMap.mul (ZMod p) (GaloisField p n)) α) ⊤ :=
    Submodule.mem_map.mpr ⟨x, Submodule.mem_top, rfl⟩
  have hconcl := (key (α * x)).mp hmem
  obtain ⟨e, -, he⟩ := hconcl.resolve_left hne
  have hstep : α ^ (e + 1).val = α ^ e.val * α := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [Audit.A2706.pow_mod_of_pow_eq_one hαm, pow_succ]
  have eeq : e = Audit.A2706.elogZ α x := by
    apply Audit.A2706.expZ_injective hα
    have h2 : α ^ e.val * α = α ^ (Audit.A2706.elogZ α x).val * α := by
      calc α ^ e.val * α = α ^ (e + 1).val := hstep.symm
        _ = α * x := he.symm
        _ = α * α ^ (Audit.A2706.elogZ α x).val := congrArg (fun z => α * z) hxlog
        _ = α ^ (Audit.A2706.elogZ α x).val * α := mul_comm _ _
    exact mul_right_cancel₀ hα.1 h2
  have h1 : Audit.A2706.elogZ α (α * x) = e + 1 := by
    rw [he]
    exact Audit.A2706.elogZ_expZ hα (e + 1)
  rw [h1, eeq]
theorem second_of_first (h : Audit.A2706.claim_13) : Audit.A2706s13.claim_1 := by
  classical
  intro q n k K _ _ _ hq hn hcard α hα0 hord X hXk xs hxs hX y
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  have hm : 0 < q ^ n - 1 := by
    have h2 : 2 ≤ q ^ n := by
      have h1 : q ≤ q ^ n := Nat.le_self_pow (by omega) q
      have hq2 : 2 ≤ q := hq.two_le
      omega
    exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le h2)
  haveI : NeZero (q ^ n - 1) := ⟨by omega⟩
  haveI : Fintype (GaloisField q n) := Fintype.ofFinite _
  have hcardGF : Fintype.card (GaloisField q n) = q ^ n := Audit.A2706.gf_fintype_card (by omega)
  let φ : K ≃ₐ[ZMod q] GaloisField q n := GaloisField.algEquivGaloisFieldOfFintype q n hcard
  have hα'0 : φ α ≠ 0 := by
    intro h0
    exact hα0 (φ.injective (by rw [h0, map_zero]))
  have hord' : orderOf (φ α) = q ^ n - 1 := by
    have h1 : orderOf (φ α) ∣ q ^ n - 1 := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]
    have h2 : q ^ n - 1 ∣ orderOf (φ α) := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one]
      apply φ.injective
      rw [map_pow, map_one]
      exact pow_orderOf_eq_one (φ α)
    exact Nat.dvd_antisymm h1 h2
  have hα' : Audit.A2706.isPrimElem (φ α) := by
    refine ⟨hα'0, ?_⟩
    intro β hβ
    have hordU : orderOf (Units.mk0 (φ α) hα'0) = q ^ n - 1 := by
      rw [← orderOf_units]
      exact hord'
    have hinj : Function.Injective (fun i : ZMod (q ^ n - 1) => (φ α) ^ i.val) := by
      intro a b hab
      have h1 : (Units.mk0 (φ α) hα'0) ^ a.val = (Units.mk0 (φ α) hα'0) ^ b.val := by
        apply Units.ext
        simpa using hab
      have h2 := (pow_eq_pow_iff_modEq).mp h1
      rw [hordU] at h2
      have h3 : a.val % (q ^ n - 1) = b.val % (q ^ n - 1) := h2
      rw [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h3
      exact ZMod.val_injective _ h3
    have himg : (Finset.univ.image (fun i : ZMod (q ^ n - 1) => (φ α) ^ i.val)).card = q ^ n - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    have hsub : (Finset.univ.image (fun i : ZMod (q ^ n - 1) => (φ α) ^ i.val)) ⊆
        Finset.univ.filter (fun z : GaloisField q n => z ≠ 0) := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact pow_ne_zero _ hα'0
    have hnz : (Finset.univ.filter (fun z : GaloisField q n => z ≠ 0)).card = q ^ n - 1 := by
      have h1 : Finset.univ.filter (fun z : GaloisField q n => z ≠ 0) = Finset.univ.erase 0 := by
        ext z
        simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardGF]
    have heq : Finset.univ.image (fun i : ZMod (q ^ n - 1) => (φ α) ^ i.val) =
        Finset.univ.filter (fun z : GaloisField q n => z ≠ 0) :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (himg.trans hnz.symm).symm)
    have hβ' : β ∈ Finset.univ.image (fun i : ZMod (q ^ n - 1) => (φ α) ^ i.val) := by
      rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hβ
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hβ'
    obtain ⟨i, hi⟩ := hβ'
    exact ⟨i.val, ZMod.val_lt i, hi⟩
  have keyGF : ∀ e : ZMod (q ^ n - 1), (φ α) ^ (e + 1).val = (φ α) * (φ α) ^ e.val := by
    intro e
    have hx0 : (φ α) ^ e.val ≠ 0 := pow_ne_zero _ hα'0
    have hp := h q n (φ α) hα' ((φ α) ^ e.val) hx0
    have h1 : Audit.A2706.elogZ (φ α) ((φ α) ^ e.val) = e := Audit.A2706.elogZ_expZ hα' e
    rw [h1] at hp
    have h2 := Audit.A2706.expZ_elogZ hα' ((φ α) * (φ α) ^ e.val) (mul_ne_zero hα'0 hx0)
    rw [hp] at h2
    exact h2
  have keyK : ∀ e : ZMod (q ^ n - 1), α ^ (e + 1).val = α * α ^ e.val := by
    intro e
    apply φ.injective
    rw [map_mul, map_pow, map_pow]
    exact keyGF e
  constructor
  · intro hy
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rcases (hX x).mp hx with hx0 | ⟨e, he, hxe⟩
    · left
      rw [← hyx, hx0]
      simp
    · right
      exact ⟨e, he, by rw [← hyx, hxe]; exact (keyK e).symm⟩
  · intro hy
    rcases hy with hy0 | ⟨e, he, hye⟩
    · rw [hy0, Submodule.mem_map]
      exact ⟨0, X.zero_mem, by simp⟩
    · rw [hye, Submodule.mem_map]
      refine ⟨α ^ e.val, ?_, ?_⟩
      · rw [hX]; right; exact ⟨e, he, rfl⟩
      · exact (keyK e).symm

theorem solution : Audit.A2706.claim_13 ↔ Audit.A2706s13.claim_1 :=
  ⟨second_of_first, first_of_second⟩

end Sub.S4859
