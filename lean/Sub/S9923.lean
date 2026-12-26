import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9923

def aux676Dot {m : ℕ} (u x : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i, u i * x i

theorem aux676_dot_zero_right {m : ℕ} (u : Fin m → ZMod 2) :
    aux676Dot u 0 = 0 := by
  simp [aux676Dot]

theorem aux676_dot_add_right {m : ℕ} (u x y : Fin m → ZMod 2) :
    aux676Dot u (x + y) = aux676Dot u x + aux676Dot u y := by
  simp [aux676Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem aux676_dot_smul_right {m : ℕ} (c : ZMod 2)
    (u x : Fin m → ZMod 2) :
    aux676Dot u (c • x) = c * aux676Dot u x := by
  unfold aux676Dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul]
  ring

theorem aux676_dot_single_right {m : ℕ} (u : Fin m → ZMod 2)
    (i : Fin m) :
    aux676Dot u (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) = u i := by
  unfold aux676Dot
  simp [Pi.single_apply]

theorem aux676_zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  decide +revert

theorem aux676_hyperplane_injective {m : ℕ}
    {u u' : Fin m → ZMod 2} {c c' : ZMod 2}
    (h : ∀ x : Fin m → ZMod 2, aux676Dot u x = c ↔ aux676Dot u' x = c') :
    u = u' ∧ c = c' := by
  have hc : c = c' := by
    have h0 := h 0
    rw [aux676_dot_zero_right, aux676_dot_zero_right] at h0
    rcases aux676_zmod2_cases c with rfl | rfl <;>
      rcases aux676_zmod2_cases c' with rfl | rfl
    · rfl
    · simp at h0
    · simp at h0
    · rfl
  refine ⟨?_, hc⟩
  funext i
  have hi := h (Pi.single i (1 : ZMod 2))
  rw [aux676_dot_single_right, aux676_dot_single_right, ← hc] at hi
  rcases aux676_zmod2_cases (u i) with h1 | h1 <;>
    rcases aux676_zmod2_cases (u' i) with h2 | h2 <;>
    rw [h1, h2] at hi ⊢
  · rcases aux676_zmod2_cases c with rfl | rfl <;> simp at hi
  · rcases aux676_zmod2_cases c with rfl | rfl <;> simp at hi

theorem aux676_affine_div {k a : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ k)
    (u : ι → (Fin (k + a) → ZMod 2)) (c : ι → ZMod 2) :
    2 ^ a ∣ (Finset.univ.filter
      (fun x : Fin (k + a) → ZMod 2 => ∀ i, aux676Dot (u i) x = c i)).card := by
  classical
  let L : (Fin (k + a) → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun x i => aux676Dot (u i) x
      map_add' := fun x y => funext fun i => aux676_dot_add_right (u i) x y
      map_smul' := fun c x => funext fun i => by
        simp [Pi.smul_apply, smul_eq_mul, aux676_dot_smul_right] }
  have hfilter : Finset.univ.filter
        (fun x : Fin (k + a) → ZMod 2 => ∀ i, aux676Dot (u i) x = c i)
      = Finset.univ.filter (fun x => L x = c) := by
    refine Finset.filter_congr fun x _ => ?_
    constructor
    · intro h
      funext i
      exact h i
    · intro h i
      have hi := congrFun h i
      exact hi
  rw [hfilter]
  by_cases hempty : (Finset.univ.filter (fun x => L x = c)).Nonempty
  · obtain ⟨x0, hx0⟩ := hempty
    rw [Finset.mem_filter] at hx0
    have hcard : (Finset.univ.filter (fun x => L x = c)).card
        = Fintype.card L.ker := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x hx => ⟨x - x0, ?_⟩) ?_ ?_ ?_
      · rw [Finset.mem_filter] at hx
        rw [LinearMap.mem_ker, map_sub, hx.2, hx0.2, sub_self]
      · intro x _
        exact Finset.mem_univ _
      · intro x _ y _ hxy
        have h := congrArg Subtype.val hxy
        simp only at h
        exact sub_left_injective h
      · intro y _
        refine ⟨y.1 + x0, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hy : L y.1 = 0 := y.2
          rw [map_add, hy, hx0.2, zero_add]
        · apply Subtype.ext
          simp
    rw [hcard, Module.card_eq_pow_finrank (K := ZMod 2) (V := L.ker)]
    have hfinrank_ker : a ≤ Module.finrank (ZMod 2) L.ker := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      have h2 : Module.finrank (ZMod 2) L.range
          ≤ Module.finrank (ZMod 2) (ι → ZMod 2) :=
        Submodule.finrank_le _
      rw [Module.finrank_fintype_fun_eq_card] at h1 h2
      simp only [Fintype.card_fin] at h1
      omega
    have hcardZ : Fintype.card (ZMod 2) = 2 := by decide
    rw [hcardZ]
    exact pow_dvd_pow 2 hfinrank_ker
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty]
    simp

theorem prove_claim_15 : Audit.A8662.claim_15 := by
  intro k a n
  classical
  set m : ℕ := 2 ^ k * 2 ^ a with hm
  set t : ℕ := n / m with ht
  have hmpos : 0 < m := by
    rw [hm]; positivity
  have htm : t * m ≤ n := Nat.div_mul_le_self n m
  have hcardfun : Fintype.card (Fin (k + a) → ZMod 2) = m := by
    rw [hm, Fintype.card_pi]
    simp [pow_add]
  set eVec : Fin m ≃ (Fin (k + a) → ZMod 2) :=
    (Fintype.equivFinOfCardEq hcardfun).symm with heVec
  set Idx : Type := Fin t → ((Fin (k + a) → ZMod 2) × ZMod 2) with hIdx
  set emb : Fin t × Fin m → Fin n :=
    fun p => Fin.castLE htm (finProdFinEquiv p) with hemb
  have hemb_inj : Function.Injective emb :=
    (Fin.castLE_injective htm).comp finProdFinEquiv.injective
  set member : Idx → Finset (Fin n) := fun f =>
    (Finset.univ.filter (fun p : Fin t × Fin m =>
      aux676Dot (f p.1).1 (eVec p.2) = (f p.1).2)).image emb with hmember
  have hmem_member : ∀ (f : Idx) (p : Fin t × Fin m),
      emb p ∈ member f ↔ aux676Dot (f p.1).1 (eVec p.2) = (f p.1).2 := by
    intro f p
    simp only [hmember, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨p', hp', hpp'⟩
      have : p' = p := hemb_inj hpp'
      rw [this] at hp'
      exact hp'
    · intro hp
      exact ⟨p, hp, rfl⟩
  have hmember_inj : Function.Injective member := by
    intro f g hfg
    funext b
    have hhyp : ∀ x : Fin (k + a) → ZMod 2,
        aux676Dot (f b).1 x = (f b).2 ↔ aux676Dot (g b).1 x = (g b).2 := by
      intro x
      have h1 := hmem_member f (b, eVec.symm x)
      have h2 := hmem_member g (b, eVec.symm x)
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [hfg] at h1
      exact h1.symm.trans h2
    obtain ⟨hu, hc⟩ := aux676_hyperplane_injective hhyp
    exact Prod.ext hu hc
  refine ⟨Finset.univ.image member, ?_, ?_⟩
  · -- strong k-wise mod 2^a
    intro j hj1 hjk S hSA hScard
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hScard]
      omega
    have hchoice : ∀ M : Finset (Fin n), ∃ f : Idx, M ∈ S → member f = M := by
      intro M
      by_cases hM : M ∈ S
      · have hMA := hSA hM
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hMA
        obtain ⟨f, hf⟩ := hMA
        exact ⟨f, fun _ => hf⟩
      · exact ⟨fun _ => (0, 0), fun h => absurd h hM⟩
    choose F hF using hchoice
    set IdxS : Finset Idx := S.image F with hIdxS
    have hIdxScard : IdxS.card ≤ k := by
      calc IdxS.card ≤ S.card := Finset.card_image_le
        _ = j := hScard
        _ ≤ k := hjk
    have hinter : Audit.A8662.interSet S
        = (Finset.univ.filter (fun p : Fin t × Fin m =>
            ∀ f ∈ IdxS, aux676Dot (f p.1).1 (eVec p.2) = (f p.1).2)).image emb := by
      ext y
      simp only [Audit.A8662.interSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · intro hy
        obtain ⟨B0, hB0⟩ := hSne
        have hyB0 : y ∈ B0 := hy B0 hB0
        rw [← hF B0 hB0] at hyB0
        simp only [hmember, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hyB0
        obtain ⟨p, hp, hpy⟩ := hyB0
        refine ⟨p, ?_, hpy⟩
        intro f hf
        simp only [hIdxS, Finset.mem_image] at hf
        obtain ⟨M, hM, hFM⟩ := hf
        have hyM : y ∈ M := hy M hM
        rw [← hF M hM, hFM, ← hpy] at hyM
        exact (hmem_member f p).mp hyM
      · rintro ⟨p, hp, rfl⟩ B hB
        rw [← hF B hB]
        refine (hmem_member (F B) p).mpr ?_
        exact hp (F B) (by
          simp only [hIdxS, Finset.mem_image]
          exact ⟨B, hB, rfl⟩)
    have hcard_inter : (Audit.A8662.interSet S).card
        = ∑ b : Fin t, (Finset.univ.filter (fun y : Fin m =>
            ∀ f ∈ IdxS, aux676Dot (f b).1 (eVec y) = (f b).2)).card := by
      rw [hinter, Finset.card_image_of_injective _ hemb_inj]
      rw [Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (t := Finset.univ)
        (fun p _ => Finset.mem_univ p.1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨hpcond, hpb⟩ := hp
        rw [← hpb]
        exact hpcond
      · intro p hp q hq hpq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(b, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hy, trivial⟩
    rw [hcard_inter]
    rw [← Nat.dvd_iff_mod_eq_zero]
    refine Finset.dvd_sum fun b _ => ?_
    have hblock : (Finset.univ.filter (fun y : Fin m =>
          ∀ f ∈ IdxS, aux676Dot (f b).1 (eVec y) = (f b).2)).card
        = (Finset.univ.filter (fun x : Fin (k + a) → ZMod 2 =>
            ∀ f : IdxS, aux676Dot (f.1 b).1 x = (f.1 b).2)).card := by
      refine Finset.card_bij (fun y _ => eVec y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        intro f
        exact hy f.1 f.2
      · intro y _ z _ hyz
        exact eVec.injective hyz
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨eVec.symm x, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro f hf
        rw [Equiv.apply_symm_apply]
        exact hx ⟨f, hf⟩
    rw [hblock]
    exact aux676_affine_div (ι := IdxS)
      (by rw [Fintype.card_coe]; exact hIdxScard)
      (fun f => (f.1 b).1) (fun f => (f.1 b).2)
  · -- cardinality
    rw [Finset.card_image_of_injective _ hmember_inj, Finset.card_univ]
    have hcardIdx : Fintype.card Idx = (2 ^ (k + 1) * 2 ^ a) ^ t := by
      show Fintype.card (Fin t → ((Fin (k + a) → ZMod 2) × ZMod 2)) = _
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ]
      congr 1
      have h1 : Fintype.card (ZMod 2) = 2 := by decide
      rw [h1]
      simp [pow_add, pow_succ]
      ring
    rw [hcardIdx]

end Sub.S9923
