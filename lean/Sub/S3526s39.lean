import Mathlib
import Audit.A3526
import Audit.A3526s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s39

theorem solution : Audit.A3526.claim_39 ↔ Audit.A3526s39.claim_1 := by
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
  have hmatch_iff : ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (s : ℕ),
      Audit.A3526.matchNum (H.map (liftSetEmb m)) ≤ s ↔
        Audit.A3526s39.noMatchingOfSize H s := by
    intro m H s
    unfold Audit.A3526.matchNum Audit.A3526s39.noMatchingOfSize
    rw [Finset.sup_le_iff]
    constructor
    · intro h M hMH hMdisj
      let M' := M.map (liftSetEmb m)
      have hM'mem : M' ∈ (H.map (liftSetEmb m)).powerset.filter
          (fun N => ∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr hMH), ?_⟩
        intro A' hA' B' hB' hne
        rcases Finset.mem_map.mp hA' with ⟨A, hA, rfl⟩
        rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
        have hAB : A ≠ B := fun heq => hne (by rw [heq])
        exact (hlift_disj m A B).mpr (hMdisj A hA B hB hAB)
      have hle := h M' hM'mem
      rwa [Finset.card_map] at hle
    · intro h M' hM'mem
      have hM'p := Finset.mem_filter.mp hM'mem
      have hM'sub : M' ⊆ H.map (liftSetEmb m) := Finset.mem_powerset.mp hM'p.1
      have hM'disj := hM'p.2
      have hM'Icc : ∀ A ∈ M', A ⊆ Finset.Icc 1 m := by
        intro A hA
        rcases Finset.mem_map.mp (hM'sub hA) with ⟨B, _, rfl⟩
        exact hlift_sub m B
      let M := dropFam m M'
      have hMM' : M.map (liftSetEmb m) = M' := hlift_dropFam m M' hM'Icc
      have hMsub : M ⊆ H := by
        intro A hA
        have hmem : A.map (toN m) ∈ H.map (liftSetEmb m) := hM'sub (Finset.mem_filter.mp hA).2
        rcases Finset.mem_map.mp hmem with ⟨B, hBH, hBA⟩
        have heq : B = A := hlift_inj m hBA
        rwa [← heq]
      have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
        intro A hA B hB hne
        have hA' : A.map (toN m) ∈ M' := (Finset.mem_filter.mp hA).2
        have hB' : B.map (toN m) ∈ M' := (Finset.mem_filter.mp hB).2
        have hne' : A.map (toN m) ≠ B.map (toN m) := fun heq => hne (hlift_inj m heq)
        exact (hlift_disj m A B).mp (hM'disj _ hA' _ hB' hne')
      have hle := h M hMsub hMdisj
      rw [← hMM', Finset.card_map]
      exact hle
  have hemc : ∀ n k s : ℕ,
      Audit.A3526.emcMax n k s = Nat.choose n k - Nat.choose (n - s) k ↔
        Audit.A3526s39.emcEq n k s := by
    intro n k s
    let S := (Audit.A3526.kSubsets n k).powerset.filter
      (fun F => Audit.A3526.matchNum F < s + 1)
    have hne : S.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      unfold Audit.A3526.matchNum
      have hle0 : ((∅ : Finset (Finset ℕ)).powerset.filter
          (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card ≤ 0 := by
        apply Finset.sup_le
        intro M hM
        have hMempty : M = ∅ :=
          Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1)
        rw [hMempty, Finset.card_empty]
      exact Nat.lt_succ_of_le (hle0.trans (Nat.zero_le s))
    have hsup_eq : Audit.A3526.emcMax n k s = S.sup Finset.card := by
      unfold Audit.A3526.emcMax
      exact congrArg (fun T : Finset (Finset (Finset ℕ)) => T.sup Finset.card)
        (by ext F; simp only [S, Finset.mem_filter])
    rw [hsup_eq]
    unfold Audit.A3526s39.emcEq
    constructor
    · intro heq
      constructor
      · intro F' hF'card hF'm
        have hmem : F'.map (liftSetEmb n) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG_sub n k F' hF'card), ?_⟩
          exact Nat.lt_succ_of_le ((hmatch_iff n F' s).mpr hF'm)
        calc F'.card = (F'.map (liftSetEmb n)).card := (Finset.card_map _).symm
          _ ≤ S.sup Finset.card := Finset.le_sup (f := Finset.card) hmem
          _ = Nat.choose n k - Nat.choose (n - s) k := heq
      · rcases Finset.exists_mem_eq_sup S hne Finset.card with ⟨F, hFS, hFsup⟩
        have hFp := Finset.mem_filter.mp hFS
        have hFsub : F ⊆ Audit.A3526.kSubsets n k := Finset.mem_powerset.mp hFp.1
        have hFlt : Audit.A3526.matchNum F ≤ s := Nat.lt_succ_iff.mp hFp.2
        have hFIcc : ∀ A ∈ F, A ⊆ Finset.Icc 1 n :=
          fun A hA => (Finset.mem_powersetCard.mp (hFsub hA)).1
        let F' := dropFam n F
        have hF'eq : F'.map (liftSetEmb n) = F := hlift_dropFam n F hFIcc
        refine ⟨F', ?_, ?_, ?_⟩
        · intro A hA
          rw [← Finset.card_map (toN n)]
          exact (Finset.mem_powersetCard.mp (hFsub (Finset.mem_filter.mp hA).2)).2
        · exact (hmatch_iff n F' s).mp (by rwa [hF'eq])
        · calc F'.card = (F'.map (liftSetEmb n)).card := (Finset.card_map _).symm
            _ = F.card := by rw [hF'eq]
            _ = S.sup Finset.card := hFsup.symm
            _ = Nat.choose n k - Nat.choose (n - s) k := heq
    · rintro ⟨hle, ⟨F', hF'card, hF'm, hF'eq⟩⟩
      apply le_antisymm
      · apply Finset.sup_le
        intro F hFS
        have hFp := Finset.mem_filter.mp hFS
        have hFsub : F ⊆ Audit.A3526.kSubsets n k := Finset.mem_powerset.mp hFp.1
        have hFlt : Audit.A3526.matchNum F ≤ s := Nat.lt_succ_iff.mp hFp.2
        have hFIcc : ∀ A ∈ F, A ⊆ Finset.Icc 1 n :=
          fun A hA => (Finset.mem_powersetCard.mp (hFsub hA)).1
        let G' := dropFam n F
        have hG'eq : G'.map (liftSetEmb n) = F := hlift_dropFam n F hFIcc
        have hG'card : ∀ A ∈ G', A.card = k := by
          intro A hA
          rw [← Finset.card_map (toN n)]
          exact (Finset.mem_powersetCard.mp (hFsub (Finset.mem_filter.mp hA).2)).2
        have hG'm : Audit.A3526s39.noMatchingOfSize G' s :=
          (hmatch_iff n G' s).mp (by rwa [hG'eq])
        calc F.card = (G'.map (liftSetEmb n)).card := by rw [hG'eq]
          _ = G'.card := Finset.card_map _
          _ ≤ Nat.choose n k - Nat.choose (n - s) k := hle G' hG'card hG'm
      · have hmem : F'.map (liftSetEmb n) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG_sub n k F' hF'card), ?_⟩
          exact Nat.lt_succ_of_le ((hmatch_iff n F' s).mpr hF'm)
        calc Nat.choose n k - Nat.choose (n - s) k = F'.card := hF'eq.symm
          _ = (F'.map (liftSetEmb n)).card := (Finset.card_map _).symm
          _ ≤ S.sup Finset.card := Finset.le_sup (f := Finset.card) hmem
  have h14_iff : Audit.A3526.claim_14 ↔
      (∀ ε : ℝ, 0 < ε →
        ∃ s0 : ℕ, ∀ (n k s : ℕ),
          0 < k → 0 < s → k * (s + 1) ≤ n →
          s0 ≤ s →
          (s : ℝ) + (1666 / 1000 + ε) * (s : ℝ) * ((k : ℝ) - 1) ≤ (n : ℝ) →
          Audit.A3526s39.emcEq n k s) := by
    unfold Audit.A3526.claim_14
    constructor
    · intro h ε hε
      rcases h ε hε with ⟨s0, hs0⟩
      refine ⟨s0, fun n k s hk hs hkn hs0s hineq => ?_⟩
      have hn : 1 ≤ n := le_trans (Nat.mul_pos hk (Nat.succ_pos s)) hkn
      exact (hemc n k s).mp (hs0 n k s hn hk hs hkn hs0s hineq)
    · intro h ε hε
      rcases h ε hε with ⟨s0, hs0⟩
      exact ⟨s0, fun n k s _ hk hs hkn hs0s hineq =>
        (hemc n k s).mpr (hs0 n k s hk hs hkn hs0s hineq)⟩
  have h1_iff : Audit.A3526.claim_1 ↔
      (∃ s0 : ℕ, ∀ (n k s : ℕ),
        0 < k → 0 < s → k * (s + 1) ≤ n →
        s0 ≤ s →
        (5 / 3 : ℝ) * (s : ℝ) * (k : ℝ) - (2 / 3 : ℝ) * (s : ℝ) ≤ (n : ℝ) →
        Audit.A3526s39.emcEq n k s) := by
    unfold Audit.A3526.claim_1
    constructor
    · rintro ⟨s0, hs0⟩
      refine ⟨s0, fun n k s hk hs hkn hs0s hineq => ?_⟩
      have hn : 1 ≤ n := le_trans (Nat.mul_pos hk (Nat.succ_pos s)) hkn
      exact (hemc n k s).mp (hs0 n k s hn hk hs hkn hs0s hineq)
    · rintro ⟨s0, hs0⟩
      exact ⟨s0, fun n k s _ hk hs hkn hs0s hineq =>
        (hemc n k s).mpr (hs0 n k s hk hs hkn hs0s hineq)⟩
  exact imp_congr h14_iff h1_iff

end Sub.S3526s39
