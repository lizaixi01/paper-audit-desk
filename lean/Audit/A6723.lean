import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6723

noncomputable def evConstSubring : Subring (ℕ → ZMod 2) where
  carrier := {x | ∃ a : ZMod 2, ∀ᶠ n in Filter.atTop, x n = a}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, ?_⟩
    filter_upwards [ha, hb] with n hn1 hn2
    simp [Pi.mul_apply, hn1, hn2]
  one_mem' := by
    refine ⟨1, ?_⟩
    filter_upwards with n
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with n hn1 hn2
    simp [Pi.add_apply, hn1, hn2]
  zero_mem' := by
    refine ⟨0, ?_⟩
    filter_upwards with n
    simp
  neg_mem' := by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    filter_upwards [ha] with n hn
    simp [Pi.neg_apply, hn]

theorem evConst_idem (x : evConstSubring) : x * x = x := by
  apply Subtype.ext
  funext n
  have hz : ∀ z : ZMod 2, z * z = z := by
    intro z
    fin_cases z
    · rfl
    · rfl
  simpa [Pi.mul_apply] using hz (x.1 n)

noncomputable def coordIdem (n : ℕ) : evConstSubring :=
  ⟨Pi.single n 1, by
    refine ⟨0, ?_⟩
    filter_upwards [Filter.eventually_ne_atTop n] with m hm
    exact Pi.single_eq_of_ne hm 1⟩

theorem coordIdem_val (n : ℕ) : (↑(coordIdem n) : ℕ → ZMod 2) = Pi.single n 1 := rfl

theorem coordIdem_smul_apply (n m : ℕ) (y : ℕ → ZMod 2) :
    (coordIdem n • y) m = if m = n then y m else 0 := by
  rw [Subring.smul_def, smul_eq_mul, coordIdem_val, Pi.mul_apply, Pi.single_apply]
  by_cases hm : m = n <;> simp [hm]

theorem coordIdem_smul (n : ℕ) (x : ℕ → ZMod 2) : coordIdem n • x = Pi.single n (x n) := by
  funext m
  rw [coordIdem_smul_apply, Pi.single_apply]
  by_cases hm : m = n <;> simp [hm]

noncomputable def constSub (a : ZMod 2) : evConstSubring := ⟨fun _ => a, ⟨a, Filter.Eventually.of_forall fun _ => rfl⟩⟩

theorem constSub_val (a : ZMod 2) : (↑(constSub a) : ℕ → ZMod 2) = fun _ => a := rfl

theorem constSub_smul (a : ZMod 2) (x : ℕ → ZMod 2) : constSub a • x = fun m => a * x m := by
  rw [Subring.smul_def, smul_eq_mul, constSub_val]
  rfl

def claim_20 : Prop := ∀ a : evConstSubring, ∃ b : evConstSubring, a * b * a = a

theorem prove_claim_20 : claim_20 := by
  intro a
  exact ⟨a, by rw [mul_assoc, evConst_idem, evConst_idem]⟩

def claim_23 : Prop :=
  ∀ φ : (ℕ → ZMod 2) ≃ₗ[evConstSubring] (ℕ → ZMod 2), φ = LinearEquiv.refl evConstSubring (ℕ → ZMod 2)

theorem aut_one (φ : (ℕ → ZMod 2) ≃ₗ[evConstSubring] (ℕ → ZMod 2)) : φ 1 = 1 := by
  funext n
  have h1 : φ (↑(coordIdem n)) = coordIdem n • (φ 1) := by
    conv_rhs => rw [← φ.map_smul]
    congr 1
    rw [Subring.smul_def, smul_eq_mul, mul_one]
  have h2 : φ (↑(coordIdem n)) ≠ 0 := by
    intro h
    have h0 : (↑(coordIdem n) : ℕ → ZMod 2) = 0 := φ.injective (by rw [h, map_zero])
    have h3 := congrFun h0 n
    rw [coordIdem_val, Pi.single_eq_same] at h3
    exact one_ne_zero h3
  have h4 : (φ 1) n ≠ 0 := by
    intro h
    apply h2
    rw [h1]
    funext m
    rw [coordIdem_smul_apply]
    by_cases hm : m = n
    · subst hm
      simp [h]
    · simp [hm]
  have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by
    intro z hz
    fin_cases z
    · exact absurd rfl hz
    · rfl
  exact hz _ h4

theorem aut_coordIdem (φ : (ℕ → ZMod 2) ≃ₗ[evConstSubring] (ℕ → ZMod 2)) (n : ℕ) :
    φ (↑(coordIdem n)) = ↑(coordIdem n) := by
  have h1 : φ (↑(coordIdem n)) = coordIdem n • (φ 1) := by
    conv_rhs => rw [← φ.map_smul]
    congr 1
    rw [Subring.smul_def, smul_eq_mul, mul_one]
  rw [h1, aut_one φ]
  rw [Subring.smul_def, smul_eq_mul, mul_one]

theorem aut_single (φ : (ℕ → ZMod 2) ≃ₗ[evConstSubring] (ℕ → ZMod 2)) (n : ℕ) (a : ZMod 2) :
    φ (Pi.single n a) = Pi.single n a := by
  have h : Pi.single n a = constSub a • (↑(coordIdem n) : ℕ → ZMod 2) := by
    rw [constSub_smul]
    funext m
    rw [Pi.single_apply, coordIdem_val, Pi.single_apply]
    by_cases hm : m = n <;> simp [hm]
  rw [h, φ.map_smul, aut_coordIdem φ n]

theorem prove_claim_23 : claim_23 := by
  intro φ
  apply LinearEquiv.ext
  intro x
  funext n
  have h1 : (φ x) n = (coordIdem n • (φ x)) n := by
    rw [coordIdem_smul_apply]
    simp
  rw [h1, ← φ.map_smul, coordIdem_smul, aut_single, Pi.single_eq_same]
  rfl

noncomputable def incl : evConstSubring →ₗ[evConstSubring] (ℕ → ZMod 2) where
  toFun := fun x => ↑x
  map_add' := fun x y => rfl
  map_smul' := fun r x => by
    show (↑(r * x) : ℕ → ZMod 2) = r • (↑x : ℕ → ZMod 2)
    rw [Subring.smul_def, Subring.coe_mul, smul_eq_mul]

theorem mem_range_incl (x : ℕ → ZMod 2) :
    x ∈ LinearMap.range incl ↔ ∃ a : ZMod 2, ∀ᶠ n in Filter.atTop, x n = a := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · rintro ⟨a, ha⟩
    exact ⟨⟨x, ⟨a, ha⟩⟩, rfl⟩

theorem not_eventually_const_natCast : ¬ ∃ a : ZMod 2, ∀ᶠ n in Filter.atTop, ((n : ℕ) : ZMod 2) = a := by
  rintro ⟨a, ha⟩
  rw [Filter.eventually_atTop] at ha
  obtain ⟨N, hN⟩ := ha
  have h1 : ((N : ℕ) : ZMod 2) = ((N + 1 : ℕ) : ZMod 2) := by
    rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)]
  have h2 : ((N + 1 : ℕ) : ZMod 2) = ((N : ℕ) : ZMod 2) + 1 := by
    push_cast
    ring
  rw [h2] at h1
  have h3 : (1 : ZMod 2) = 0 := by
    have h4 : ((N : ℕ) : ZMod 2) + 1 = ((N : ℕ) : ZMod 2) + 0 := by
      rw [add_zero]
      exact h1.symm
    exact add_left_cancel h4
  exact one_ne_zero h3

def claim_22 : Prop := ¬ Module.Injective evConstSubring evConstSubring

theorem evConst_essential (K : Submodule evConstSubring (ℕ → ZMod 2)) (hK : K ≠ ⊥) :
    K ⊓ LinearMap.range incl ≠ ⊥ := by
  intro hbot
  apply hK
  rw [Submodule.eq_bot_iff]
  intro x hxK
  by_contra hx0
  obtain ⟨n, hn⟩ := (Function.ne_iff.mp hx0 : ∃ n, x n ≠ 0)
  have hz : coordIdem n • x ≠ 0 := by
    intro h0
    have h1 := congrFun h0 n
    rw [coordIdem_smul_apply] at h1
    simp at h1
    exact hn h1
  have hzK : coordIdem n • x ∈ K := K.smul_mem (coordIdem n) hxK
  have hzR : coordIdem n • x ∈ LinearMap.range incl := by
    rw [mem_range_incl]
    refine ⟨0, ?_⟩
    rw [coordIdem_smul]
    filter_upwards [Filter.eventually_ne_atTop n] with m hm
    exact Pi.single_eq_of_ne (M := fun _ : ℕ => ZMod 2) hm (x n)
  have hz0 : coordIdem n • x = 0 := (Submodule.eq_bot_iff (K ⊓ LinearMap.range incl)).mp hbot _ ⟨hzK, hzR⟩
  exact hz hz0

theorem prove_claim_22 : claim_22 := by
  intro h
  have hinj : Function.Injective incl := by
    intro x y hxy
    exact Subtype.ext hxy
  obtain ⟨g, hg⟩ := h.out incl hinj (LinearMap.id : evConstSubring →ₗ[evConstSubring] evConstSubring)
  have hdisj : LinearMap.ker g ⊓ LinearMap.range incl = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    have hz1' : g z = 0 := hz1
    obtain ⟨y, rfl⟩ := hz2
    rw [hg] at hz1'
    have hy : y = 0 := by simpa using hz1'
    rw [hy]
    simp
  have hker : LinearMap.ker g = ⊥ := by
    by_contra hne
    have h1 := evConst_essential (LinearMap.ker g) hne
    rw [hdisj] at h1
    exact h1 rfl
  have htop : LinearMap.range incl = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have hy : y - incl (g y) ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, hg]
      simp
    have h0 : y - incl (g y) = 0 := (Submodule.eq_bot_iff (LinearMap.ker g)).mp hker _ hy
    rw [sub_eq_zero] at h0
    rw [h0]
    exact LinearMap.mem_range_self incl (g y)
  have hx : (fun n : ℕ => ((n : ℕ) : ZMod 2)) ∈ LinearMap.range incl := by
    rw [htop]
    exact Submodule.mem_top
  rw [mem_range_incl] at hx
  exact not_eventually_const_natCast hx

end Audit.A6723
