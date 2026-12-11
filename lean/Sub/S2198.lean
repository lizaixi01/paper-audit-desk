import Mathlib
import Audit.A1674

set_option autoImplicit false

namespace Sub.S2198

open scoped BigOperators

private lemma perm_symm {W : Type*} [Fintype W] (σ : Equiv.Perm W) {x y : W}
    (h : ∃ m : ℕ, (σ ^ m) x = y) : ∃ k : ℕ, (σ ^ k) y = x := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => σ ^ k)
  have hpow : ∃ d : ℕ, 0 < d ∧ σ ^ d = 1 := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hi : σ ^ i * σ ^ (j - i) = σ ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, hEq, mul_one]
      exact mul_left_cancel hi
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      have hj : σ ^ j * σ ^ (i - j) = σ ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, hEq.symm, mul_one]
      exact mul_left_cancel hj
  obtain ⟨d, hdpos, hd⟩ := hpow
  refine ⟨d * m - m, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hdpos),
    pow_mul, hd, one_pow, Equiv.Perm.one_apply]

private lemma perm_trans {W : Type*} (σ : Equiv.Perm W) {x y z : W}
    (h1 : ∃ m : ℕ, (σ ^ m) x = y) (h2 : ∃ k : ℕ, (σ ^ k) y = z) :
    ∃ n : ℕ, (σ ^ n) x = z := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k + m, by rw [pow_add, Equiv.Perm.mul_apply]⟩

private lemma two_mul_sum_range (D : ℕ) : 2 * ∑ i ∈ Finset.range (D + 1), i = D * (D + 1) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma pair_face_sum {D : ℕ} {W B : Type} [Fintype W] [DecidableEq W]
    (G : Audit.A1674.ColoredGraph D W B) (c₁ c₂ : Fin (D + 1)) :
    ∑ p ∈ Finset.Icc 1 (Fintype.card W), p * Audit.A1674.faceCountLenPair G c₁ c₂ p =
      Fintype.card W := by
  letI := Classical.propDecidable
  let σ : Equiv.Perm W := (G.edge c₁).trans (G.edge c₂).symm
  let orb : W → Finset W := fun w => Finset.univ.filter (fun x => ∃ m : ℕ, (σ ^ m) w = x)
  have horb_mem : ∀ w, w ∈ orb w := fun w => Finset.mem_filter.mpr ⟨Finset.mem_univ w, 0, rfl⟩
  have horb_eq : ∀ {u w}, u ∈ orb w → orb u = orb w := by
    intro u w hu
    rw [Finset.mem_filter] at hu
    ext x
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => perm_trans σ hu.2 hx, fun hx => perm_trans σ (perm_symm σ hu.2) hx⟩
  let faces : Finset (Finset W) := Finset.univ.image orb
  have hdisj : (faces : Set (Finset W)).PairwiseDisjoint id := by
    intro S₁ h₁ S₂ h₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp h₁ with ⟨w₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨w₂, _, rfl⟩
    exact hne ((horb_eq hx₁).symm.trans (horb_eq hx₂))
  have hbi : faces.biUnion id = Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orb w, Finset.mem_image_of_mem _ (Finset.mem_univ w), horb_mem w⟩
  have hcardW : Fintype.card W = ∑ S ∈ faces, S.card := by
    rw [← Finset.card_univ, ← hbi, Finset.card_biUnion hdisj]
    rfl
  have hface_iff : ∀ S : Finset W, S ∈ faces ↔
      ∃ p ∈ Finset.Icc 1 (Fintype.card W), Audit.A1674.isBicoloredFace G c₁ c₂ p S := by
    intro S
    constructor
    · intro hS
      rcases Finset.mem_image.mp hS with ⟨w, _, rfl⟩
      refine ⟨(orb w).card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨w, horb_mem w⟩,
        Finset.card_le_univ _⟩, ⟨w, horb_mem w⟩, rfl, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        obtain ⟨m, rfl⟩ := hu.2
        exact ⟨Finset.mem_univ _, m + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      · intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        exact perm_trans σ (perm_symm σ hu.2) hv.2
    · rintro ⟨p, _, hne, _, hclosed, htrans⟩
      obtain ⟨w, hw⟩ := hne
      have hm_mem : ∀ m : ℕ, (σ ^ m) w ∈ S := by
        intro m
        induction m with
        | zero => exact hw
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hclosed _ ih
      have hSw : S = orb w := by
        ext x
        rw [Finset.mem_filter]
        refine ⟨fun hx => ⟨Finset.mem_univ x, htrans w hw x hx⟩, ?_⟩
        rintro ⟨_, m, rfl⟩
        exact hm_mem m
      rw [hSw]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
  have hsum_faces : ∑ S ∈ faces, S.card =
      ∑ p ∈ Finset.Icc 1 (Fintype.card W),
        ∑ S ∈ faces with S.card = p, S.card := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro S hS
    obtain ⟨p, hp, hbf⟩ := (hface_iff S).mp hS
    rcases hbf with ⟨_, rfl, _, _⟩
    exact hp
  have hsum_eq : ∑ S ∈ faces, S.card =
      ∑ p ∈ Finset.Icc 1 (Fintype.card W), p * Audit.A1674.faceCountLenPair G c₁ c₂ p := by
    rw [hsum_faces]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcongr : ∑ S ∈ faces with S.card = p, S.card =
        ∑ S ∈ faces with S.card = p, p :=
      Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    unfold Audit.A1674.faceCountLenPair
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hS, hcard⟩
      obtain ⟨p', _, hne, _, hcl, htr⟩ := (hface_iff S).mp hS
      exact ⟨hne, hcard, hcl, htr⟩
    · intro hbf
      exact ⟨(hface_iff S).mpr ⟨p, hp, hbf⟩, hbf.2.1⟩
  exact (hcardW.trans hsum_eq).symm

theorem solution : Audit.A1674.claim_3 := by
  intro D hD W B _ _ _ _ _ G
  have hpair_sum :
      ∑ p ∈ Finset.Icc 1 (Fintype.card W), p * Audit.A1674.faceCountLen G p =
        (∑ c₁ : Fin (D + 1), (Finset.univ.filter (fun c₂ : Fin (D + 1) => c₁ < c₂)).card) *
          Fintype.card W := by
    simp only [Audit.A1674.faceCountLen, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ c₁ : Fin (D + 1),
        ∑ p ∈ Finset.Icc 1 (Fintype.card W),
          ∑ c₂ ∈ Finset.univ.filter (fun c => c₁ < c),
            p * Audit.A1674.faceCountLenPair G c₁ c₂ p =
        (Finset.univ.filter (fun c₂ : Fin (D + 1) => c₁ < c₂)).card * Fintype.card W := by
      intro c₁
      rw [Finset.sum_comm]
      simp_rw [pair_face_sum G c₁]
      rw [Finset.sum_const, smul_eq_mul]
    simp_rw [h1, Finset.sum_mul]
  have hchoose : 2 * ∑ c₁ : Fin (D + 1),
      (Finset.univ.filter (fun c₂ : Fin (D + 1) => c₁ < c₂)).card = D * (D + 1) := by
    have hcard : ∀ c₁ : Fin (D + 1),
        (Finset.univ.filter (fun c₂ : Fin (D + 1) => c₁ < c₂)).card = D - c₁.val := by
      intro c₁
      have hbi : Finset.univ.filter (fun c₂ : Fin (D + 1) => c₁ < c₂) =
          (Finset.Icc (c₁.val + 1) D).attach.map
            ⟨fun x => ⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩,
             fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext c₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hc
          exact ⟨c₂.val, ⟨hc, Nat.lt_succ_iff.mp c₂.isLt⟩, Fin.ext rfl⟩
        · rintro ⟨x, hx, _, rfl⟩
          exact hx.1
      rw [hbi, Finset.card_map, Finset.card_attach, Nat.card_Icc]
      omega
    simp_rw [hcard]
    rw [Fin.sum_univ_eq_sum_range (fun i => D - i)]
    have href : ∑ i ∈ Finset.range (D + 1), (D - i) = ∑ i ∈ Finset.range (D + 1), i := by
      simpa [Nat.add_sub_cancel_right] using Finset.sum_range_reflect (fun i => i) (D + 1)
    rw [href]
    exact two_mul_sum_range D
  have hpart1 : D * (D + 1) * Fintype.card W =
      2 * ∑ p ∈ Finset.Icc 1 (Fintype.card W), p * Audit.A1674.faceCountLen G p := by
    rw [hpair_sum, ← mul_assoc, hchoose]
  have hd_sub : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := Nat.cast_sub (by omega)
  have hpart2 : (D : ℤ) * ((D : ℤ) - 1) * (Fintype.card W : ℤ) =
      2 * (Audit.A1674.faceCountTotal G : ℤ) + 2 * Audit.A1674.cgDelta G - 2 * (D : ℤ) := by
    unfold Audit.A1674.cgDelta
    have hdvd : 2 ∣ D * (D - 1) := by
      rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have hmul : 2 * (D * (D - 1) / 2) = D * (D - 1) := Nat.mul_div_cancel' hdvd
    have hmulz : (2 : ℤ) * ((D * (D - 1) / 2 : ℕ) : ℤ) = (D : ℤ) * ((D : ℤ) - 1) := by
      have h : ((2 * (D * (D - 1) / 2) : ℕ) : ℤ) = ((D * (D - 1) : ℕ) : ℤ) :=
        congrArg (Nat.cast (R := ℤ)) hmul
      rw [Nat.cast_mul, Nat.cast_mul, hd_sub] at h
      simpa using h
    have h2 : 2 * (((D * (D - 1) / 2 : ℕ) : ℤ) * (Fintype.card W : ℤ) +
        (D : ℤ) - (Audit.A1674.faceCountTotal G : ℤ)) =
        (2 : ℤ) * ((D * (D - 1) / 2 : ℕ) : ℤ) * (Fintype.card W : ℤ) +
        2 * (D : ℤ) - 2 * (Audit.A1674.faceCountTotal G : ℤ) := by ring
    rw [h2, hmulz]
    ring
  refine ⟨hpart1, hpart2, ?_⟩
  have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hsplit : ∀ f : ℕ → ℤ,
      ∑ p ∈ Finset.Icc 1 (Fintype.card W), f p =
        f 1 + ∑ p ∈ Finset.Icc 2 (Fintype.card W), f p := by
    intro f
    have hIcc : Finset.Icc 1 (Fintype.card W) = insert 1 (Finset.Icc 2 (Fintype.card W)) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
  have hp1z : (D : ℤ) * ((D : ℤ) + 1) * (Fintype.card W : ℤ) =
      2 * (Audit.A1674.faceCountLen G 1 : ℤ) +
        2 * ∑ p ∈ Finset.Icc 2 (Fintype.card W), (p : ℤ) * (Audit.A1674.faceCountLen G p : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hpart1
    push_cast at h
    rw [hsplit (fun p => (p : ℤ) * (Audit.A1674.faceCountLen G p : ℤ))] at h
    simp only [Nat.cast_one, one_mul] at h
    linarith [h]
  have htot : (Audit.A1674.faceCountTotal G : ℤ) =
      (Audit.A1674.faceCountLen G 1 : ℤ) +
        ∑ p ∈ Finset.Icc 2 (Fintype.card W), (Audit.A1674.faceCountLen G p : ℤ) := by
    unfold Audit.A1674.faceCountTotal
    push_cast
    exact hsplit (fun p => (Audit.A1674.faceCountLen G p : ℤ))
  have hp2' : (D : ℤ) * ((D : ℤ) - 1) * (Fintype.card W : ℤ) =
      2 * ((Audit.A1674.faceCountLen G 1 : ℤ) +
        ∑ p ∈ Finset.Icc 2 (Fintype.card W), (Audit.A1674.faceCountLen G p : ℤ)) +
        2 * Audit.A1674.cgDelta G - 2 * (D : ℤ) := by
    rw [← htot, hpart2]
  have hcomb :
      ((D : ℤ) + 1) * (2 * ((Audit.A1674.faceCountLen G 1 : ℤ) +
        ∑ p ∈ Finset.Icc 2 (Fintype.card W), (Audit.A1674.faceCountLen G p : ℤ)) +
        2 * Audit.A1674.cgDelta G - 2 * (D : ℤ)) =
      ((D : ℤ) - 1) * (2 * (Audit.A1674.faceCountLen G 1 : ℤ) +
        2 * ∑ p ∈ Finset.Icc 2 (Fintype.card W), (p : ℤ) * (Audit.A1674.faceCountLen G p : ℤ)) := by
    rw [← hp2', ← hp1z]
    ring
  have hsum_comb :
      ((D : ℤ) - 1) * ∑ p ∈ Finset.Icc 2 (Fintype.card W), (p : ℤ) * (Audit.A1674.faceCountLen G p : ℤ) -
      ((D : ℤ) + 1) * ∑ p ∈ Finset.Icc 2 (Fintype.card W), (Audit.A1674.faceCountLen G p : ℤ) =
      ∑ p ∈ Finset.Icc 2 (Fintype.card W),
        (((D : ℤ) - 1) * (p : ℤ) - (D : ℤ) - 1) * (Audit.A1674.faceCountLen G p : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hDD : ((D * (D + 1) : ℕ) : ℤ) = (D : ℤ) * ((D : ℤ) + 1) := by push_cast; ring
  rw [hDD]
  linarith [hcomb, congrArg (2 * ·) hsum_comb]

end Sub.S2198
