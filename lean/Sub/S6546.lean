import Audit.A6050
import Audit.A6050s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6546

private lemma list_map_ofMul_sum {G : Type} [CommGroup G] (L : List G) :
    (L.map Additive.ofMul).sum = Additive.ofMul L.prod := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih, ofMul_mul]

private lemma list_map_ofAdd_prod {G : Type} [AddCommGroup G] (w : List G) :
    (w.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd w.sum := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ofAdd_add]

theorem solution : Audit.A6050.claim_1 ↔ Audit.A6050s1.claim_1 := by
  constructor
  · intro h n G instG _ hcyc hcard g hgen
    letI : CommGroup G := { instG with mul_comm := @mul_comm G IsCyclic.commGroup.toCommMagma }
    have hcard' : Nat.card (Additive G) = 2 * n + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Additive.toMul]
      exact hcard
    have hforall : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => by
      rw [hgen]
      trivial
    have hgen' : ∀ x : Additive G, ∃ k : ℤ, k • Additive.ofMul g = x := by
      intro x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hforall (Additive.toMul x))
      refine ⟨k, ?_⟩
      change Additive.ofMul (g ^ k) = x
      rw [hk]
      rfl
    have hord' : addOrderOf (Additive.ofMul g) = 2 * n + 1 := by
      have heq_ord : addOrderOf (Additive.ofMul g) = orderOf g := by
        apply Nat.dvd_antisymm
        · apply addOrderOf_dvd_of_nsmul_eq_zero
          change Additive.ofMul (g ^ orderOf g) = Additive.ofMul 1
          rw [pow_orderOf_eq_one]
        · apply orderOf_dvd_of_pow_eq_one
          exact congrArg Additive.toMul (addOrderOf_nsmul_eq_zero (Additive.ofMul g))
      rw [heq_ord, orderOf_eq_card_of_forall_mem_zpowers hforall,
        Nat.card_eq_fintype_card, hcard]
    rintro ⟨L, hlen, hmem, hprod⟩
    let w : List (Additive G) := L.map Additive.ofMul
    have hw : ∀ x ∈ w, x = Additive.ofMul g ∨ x = -Additive.ofMul g := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rcases hmem a ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum : w.sum = n • Additive.ofMul g := by
      rw [list_map_ofMul_sum, hprod]
      rfl
    have hge := h (Additive G) n (Additive.ofMul g) hcard' hgen' hord' w hw hsum
    have hlen_w : w.length = L.length := List.length_map _
    omega
  · intro h G _ _ n g hcard hgen _ w hw hsum
    letI : Fintype G := Fintype.ofFinite G
    have hcard' : Fintype.card (Multiplicative G) = 2 * n + 1 := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard
    have hgen' : Subgroup.zpowers (Multiplicative.ofAdd g) = ⊤ := by
      ext x
      simp only [Subgroup.mem_top, iff_true, Subgroup.mem_zpowers_iff]
      obtain ⟨k, hk⟩ := hgen (Multiplicative.toAdd x)
      refine ⟨k, ?_⟩
      change Multiplicative.ofAdd (k • g) = x
      rw [hk]
      rfl
    have hcyc : IsCyclic (Multiplicative G) := by
      refine ⟨Multiplicative.ofAdd g, fun x => ?_⟩
      rw [← Subgroup.mem_zpowers_iff, hgen']
      trivial
    by_contra hlt
    have hlen : w.length < n := by omega
    let L : List (Multiplicative G) := w.map Multiplicative.ofAdd
    have hLlen : L.length < n := by
      rw [List.length_map]
      exact hlen
    have hLmem : ∀ x ∈ L, x = Multiplicative.ofAdd g ∨ x = (Multiplicative.ofAdd g)⁻¹ := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rcases hw a ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hLprod : L.prod = (Multiplicative.ofAdd g) ^ n := by
      rw [list_map_ofAdd_prod, hsum]
      rfl
    exact h n (Multiplicative G) hcyc hcard' (Multiplicative.ofAdd g) hgen' ⟨L, hLlen, hLmem, hLprod⟩

end Sub.S6546
