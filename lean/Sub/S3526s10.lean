import Mathlib
import Audit.A3526
import Audit.A3526s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s10

theorem solution : Audit.A3526.claim_10 ↔ Audit.A3526s10.claim_1 := by
  classical
  let toN : ∀ m : ℕ, Fin m ↪ ℕ :=
    fun m => ⟨fun x => x.val + 1, fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
  let dropSet : ∀ m : ℕ, Finset ℕ → Finset (Fin m) :=
    fun m A => Finset.univ.filter (fun x : Fin m => x.val + 1 ∈ A)
  have hlift_sub : ∀ (m : ℕ) (A : Finset (Fin m)), A.map (toN m) ⊆ Finset.Icc 1 m := by
    intro m A y hy
    simp only [Finset.mem_map, toN, Function.Embedding.coeFn_mk] at hy
    rcases hy with ⟨x, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos x.val, x.isLt⟩
  have hlift_drop : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 m →
      (dropSet m A).map (toN m) = A := by
    intro m A hA
    ext y
    simp only [Finset.mem_map, dropSet, Finset.mem_filter, Finset.mem_univ, true_and,
      toN, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hyI := Finset.mem_Icc.mp (hA hy)
      refine ⟨⟨y - 1, Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hyI.1)) hyI.2⟩, ?_,
        Nat.sub_add_cancel hyI.1⟩
      change y - 1 + 1 ∈ A
      rw [Nat.sub_add_cancel hyI.1]
      exact hy
  have hdrop_lift : ∀ (m : ℕ) (A : Finset (Fin m)), dropSet m (A.map (toN m)) = A := by
    intro m A
    ext x
    simp only [dropSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      toN, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h : y = x := Fin.ext (Nat.succ.inj hyx)
      rwa [← h]
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hlift_inj : ∀ (m : ℕ), Function.Injective (fun A : Finset (Fin m) => A.map (toN m)) := by
    intro m A B h
    exact (hdrop_lift m A).symm.trans ((congrArg (dropSet m) h).trans (hdrop_lift m B))
  have hlift_disj : ∀ (m : ℕ) (A B : Finset (Fin m)),
      Disjoint (A.map (toN m)) (B.map (toN m)) ↔ Disjoint A B := by
    intro m A B
    simp only [Finset.disjoint_left, Finset.mem_map, toN, Function.Embedding.coeFn_mk]
    constructor
    · intro h x hxA hxB
      exact h ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
    · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : a = b := Fin.ext (Nat.succ.inj hba.symm)
      subst hab
      exact h ha hb
  let liftSetEmb : ∀ m : ℕ, Finset (Fin m) ↪ Finset ℕ :=
    fun m => ⟨fun A => A.map (toN m), hlift_inj m⟩
  let dropFam : ∀ m : ℕ, Finset (Finset ℕ) → Finset (Finset (Fin m)) :=
    fun m F => Finset.univ.filter (fun A : Finset (Fin m) => A.map (toN m) ∈ F)
  have hlift_dropFam : ∀ (m : ℕ) (F : Finset (Finset ℕ)),
      (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → (dropFam m F).map (liftSetEmb m) = F := by
    intro m F hF
    ext A
    simp only [Finset.mem_map, dropFam, Finset.mem_filter, Finset.mem_univ, true_and,
      liftSetEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hB
    · intro hA
      refine ⟨dropSet m A, ?_, hlift_drop m A (hF A hA)⟩
      rw [hlift_drop m A (hF A hA)]
      exact hA
  have hG_sub : ∀ (m k : ℕ) (G' : Finset (Finset (Fin m))),
      (∀ A ∈ G', A.card = k) → G'.map (liftSetEmb m) ⊆ Audit.A3526.kSubsets m k := by
    intro m k G' hG' A hA
    simp only [Finset.mem_map, liftSetEmb, Function.Embedding.coeFn_mk] at hA
    rcases hA with ⟨B, hBG', rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨hlift_sub m B, by rw [Finset.card_map]; exact hG' B hBG'⟩
  let liftTupleEmb : ∀ m t : ℕ, (Fin t → Finset (Fin m)) ↪ (Fin t → Finset ℕ) :=
    fun m t => ⟨fun B i => (B i).map (toN m),
      fun _ _ h => funext fun i => hlift_inj m (congrFun h i)⟩
  have hmapM : ∀ (m l t : ℕ),
      (Audit.A3526s10.kMatchings m l t).map (liftTupleEmb m t) =
        Audit.A3526.tMatchingSpace m l t := by
    intro m l t
    ext C
    simp only [Finset.mem_map, liftTupleEmb, Function.Embedding.coeFn_mk,
      Audit.A3526s10.kMatchings, Audit.A3526.tMatchingSpace,
      Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Audit.A3526.kSubsets, Finset.mem_powersetCard]
    constructor
    · rintro ⟨B, ⟨hcard, hdisj⟩, rfl⟩
      refine ⟨fun i => ⟨hlift_sub m (B i), ?_⟩,
        fun i j hij => (hlift_disj m (B i) (B j)).mpr (hdisj i j hij)⟩
      exact (Finset.card_map (toN m)).trans (hcard i)
    · rintro ⟨hmem, hdisj⟩
      let B : Fin t → Finset (Fin m) := fun i => dropSet m (C i)
      have hBC : ∀ i : Fin t, (B i).map (toN m) = C i :=
        fun i => hlift_drop m (C i) (hmem i).1
      refine ⟨B, ⟨?_, ?_⟩, funext hBC⟩
      · intro i
        rw [← Finset.card_map (toN m), hBC i]
        exact (hmem i).2
      · intro i j hij
        rw [← hlift_disj m (B i) (B j), hBC i, hBC j]
        exact hdisj i j hij
  have heta : ∀ (m l t : ℕ), 1 ≤ l →
      ∀ (G : Finset (Finset (Fin m))) (B : Fin t → Finset (Fin m)),
        B ∈ Audit.A3526s10.kMatchings m l t →
        Audit.A3526.etaRV (G.map (liftSetEmb m)) (liftTupleEmb m t B) =
          (Audit.A3526s10.intersectionSize G B : ℝ) := by
    intro m l t hl G B hB
    have hB' := (Finset.mem_filter.mp hB).2
    have hinj : Function.Injective (fun i : Fin t => (B i).map (toN m)) := by
      intro i j hij
      by_contra hne
      have hd : Disjoint (B i) (B j) := hB'.2 i j hne
      have heq : B i = B j := hlift_inj m hij
      rw [heq] at hd
      have hne_set : (B j).Nonempty := Finset.card_pos.mp (by rw [hB'.1 j]; exact hl)
      rcases hne_set with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hd hx hx
    have hset : G.map (liftSetEmb m) ∩ Finset.univ.image (fun i : Fin t => (B i).map (toN m)) =
        (Finset.univ.filter fun i : Fin t => B i ∈ G).image (fun i : Fin t => (B i).map (toN m)) := by
      ext A
      simp only [Finset.mem_inter, Finset.mem_map, liftSetEmb, Function.Embedding.coeFn_mk,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨D, hD, hDA⟩, ⟨i, hi⟩⟩
        refine ⟨i, ?_, hi⟩
        have heq : D = B i := hlift_inj m (hDA.trans hi.symm)
        rwa [← heq]
      · rintro ⟨i, hiG, hi⟩
        exact ⟨⟨B i, hiG, hi⟩, ⟨i, hi⟩⟩
    unfold Audit.A3526.etaRV Audit.A3526s10.intersectionSize
    apply congrArg (fun n : ℕ => (n : ℝ))
    change (G.map (liftSetEmb m) ∩ Finset.univ.image (fun i : Fin t => (B i).map (toN m))).card = _
    rw [hset, Finset.card_image_of_injective _ hinj]
  have hexp : ∀ (m l t : ℕ), 1 ≤ l →
      ∀ (G : Finset (Finset (Fin m))),
        Audit.A3526.unifExp (Audit.A3526.tMatchingSpace m l t)
            (Audit.A3526.etaRV (G.map (liftSetEmb m))) =
          ((Audit.A3526s10.kMatchings m l t).sum fun B =>
              (Audit.A3526s10.intersectionSize G B : ℝ)) /
            ((Audit.A3526s10.kMatchings m l t).card : ℝ) := by
    intro m l t hl G
    unfold Audit.A3526.unifExp
    rw [← hmapM m l t, Finset.sum_map, Finset.card_map]
    exact congrArg (fun x : ℝ => x / ((Audit.A3526s10.kMatchings m l t).card : ℝ))
      (Finset.sum_congr rfl fun B hB => heta m l t hl G B hB)
  have hprob : ∀ (m l t : ℕ), 1 ≤ l →
      ∀ (G : Finset (Finset (Fin m))) (β : ℝ),
        Audit.A3526.unifProb (Audit.A3526.tMatchingSpace m l t)
            (fun B => β * (t : ℝ) ≤
              |Audit.A3526.etaRV (G.map (liftSetEmb m)) B -
                ((G.map (liftSetEmb m)).card : ℝ) / ((Nat.choose m l : ℕ) : ℝ) * (t : ℝ)|) =
          (((Audit.A3526s10.kMatchings m l t).filter fun B =>
              β * (t : ℝ) ≤
                abs ((Audit.A3526s10.intersectionSize G B : ℝ) -
                  (G.card : ℝ) / (Nat.choose m l : ℝ) * (t : ℝ))).card : ℝ) /
            ((Audit.A3526s10.kMatchings m l t).card : ℝ) := by
    intro m l t hl G β
    unfold Audit.A3526.unifProb
    have hcardM : (Audit.A3526.tMatchingSpace m l t).card =
        (Audit.A3526s10.kMatchings m l t).card := by
      rw [← hmapM m l t, Finset.card_map]
    have hα : ((G.map (liftSetEmb m)).card : ℝ) / ((Nat.choose m l : ℕ) : ℝ) =
        (G.card : ℝ) / (Nat.choose m l : ℝ) := by
      rw [Finset.card_map]
    rw [hcardM]
    apply congrArg (fun n : ℕ => (n : ℝ) / ((Audit.A3526s10.kMatchings m l t).card : ℝ))
    rw [← Finset.card_map (liftTupleEmb m t)]
    apply congrArg Finset.card
    rw [← hmapM m l t]
    ext C
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨B, hBM, rfl⟩, hP⟩
      refine ⟨B, ⟨hBM, ?_⟩, rfl⟩
      rw [← heta m l t hl G B hBM, ← hα]
      exact hP
    · rintro ⟨B, ⟨hBM, hP⟩, rfl⟩
      refine ⟨⟨B, hBM, rfl⟩, ?_⟩
      rw [heta m l t hl G B hBM, hα]
      exact hP
  constructor
  · intro h10 m l t hl ht htl G hG
    have h := h10 m l t hl ht htl (G.map (liftSetEmb m)) (hG_sub m l G hG)
    have hα : ((G.map (liftSetEmb m)).card : ℝ) / ((Nat.choose m l : ℕ) : ℝ) =
        (G.card : ℝ) / (Nat.choose m l : ℝ) := by
      rw [Finset.card_map]
    dsimp only at h ⊢
    refine ⟨?_, fun β hβ => ?_⟩
    · have he := h.1
      rw [hexp m l t hl G, hα] at he
      exact he
    · have hp := h.2 β hβ
      rw [hprob m l t hl G β, hα] at hp
      exact hp
  · intro h1 m l t hl ht htl G hG
    let G' := dropFam m G
    have hGsubIcc : ∀ A ∈ G, A ⊆ Finset.Icc 1 m :=
      fun A hA => (Finset.mem_powersetCard.mp (hG hA)).1
    have hGeq : G'.map (liftSetEmb m) = G := hlift_dropFam m G hGsubIcc
    have hG'card : ∀ A ∈ G', A.card = l := by
      intro A hA
      rw [← Finset.card_map (toN m)]
      exact (Finset.mem_powersetCard.mp (hG (Finset.mem_filter.mp hA).2)).2
    have h := h1 m l t hl ht htl G' hG'card
    have hα : ((G'.map (liftSetEmb m)).card : ℝ) / ((Nat.choose m l : ℕ) : ℝ) =
        (G'.card : ℝ) / (Nat.choose m l : ℝ) := by
      rw [Finset.card_map]
    dsimp only at h ⊢
    rw [← hGeq]
    refine ⟨?_, fun β hβ => ?_⟩
    · rw [hexp m l t hl G', hα]
      exact h.1
    · rw [hprob m l t hl G' β, hα]
      exact h.2 β hβ

end Sub.S3526s10
