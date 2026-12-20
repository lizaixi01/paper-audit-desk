import Mathlib
import Audit.A5117
import Audit.A5117s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5117s4

-- Revalidation of the structural proof in Sub.S8206 originally submitted by manganese-ds.
open scoped Classical

private def liftNat (k : ℕ) (i : Fin k) : ℕ := i.val + 1

private lemma liftNat_inj (k : ℕ) : Function.Injective (liftNat k) := by
  intro a b h
  exact Fin.ext (by simp [liftNat] at h; omega)

private def mapBlock (k : ℕ) (B : Finset (Fin k)) : Finset ℕ :=
  B.image (liftNat k)

private def unmapBlock (k : ℕ) (J : Finset ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => liftNat k i ∈ J)

private lemma unmap_mapBlock (k : ℕ) (B : Finset (Fin k)) :
    unmapBlock k (mapBlock k B) = B := by
  ext i
  simp [unmapBlock, mapBlock, (liftNat_inj k).eq_iff]

private lemma map_unmapBlock (k : ℕ) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 k) :
    mapBlock k (unmapBlock k J) = J := by
  ext a
  simp only [mapBlock, unmapBlock, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro ha
    have hI := hJ ha
    simp only [Finset.mem_Icc] at hI
    refine ⟨⟨a - 1, by omega⟩, ?_, ?_⟩
    · simp only [liftNat]; convert ha; omega
    · simp only [liftNat]; omega

private lemma mapBlock_inj (k : ℕ) : Function.Injective (mapBlock k) := by
  intro A B h
  have := congrArg (unmapBlock k) h
  simpa [unmap_mapBlock] using this

private lemma mapBlock_card (k : ℕ) (B : Finset (Fin k)) :
    (mapBlock k B).card = B.card :=
  Finset.card_image_of_injective B (liftNat_inj k)

private def mapPart (k : ℕ) (P : Finset (Finset (Fin k))) : Finset (Finset ℕ) :=
  P.image (mapBlock k)

private def unmapPart (k : ℕ) (Q : Finset (Finset ℕ)) : Finset (Finset (Fin k)) :=
  Q.image (unmapBlock k)

private lemma mapPart_mem_iff (k q : ℕ) (P : Finset (Finset (Fin k))) :
    P ∈ Audit.A5117.parts (Finset.univ : Finset (Fin k)) q ↔
      mapPart k P ∈ Audit.A5117s4.setPartitions (Finset.Icc 1 k) q := by
  simp only [Audit.A5117.parts, Audit.A5117s4.setPartitions, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_powersetCard, mapPart]
  constructor
  · rintro ⟨-, hcard, hne, huniq⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨B, -, rfl⟩
      rw [Finset.mem_powerset]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
      simp only [liftNat, Finset.mem_Icc]; omega
    · rw [Finset.card_image_of_injective P (mapBlock_inj k)]; exact hcard
    · intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨B, hB, rfl⟩
      exact (hne B hB).image _
    · intro J₁ h₁ J₂ h₂ hneJ
      rcases Finset.mem_image.mp h₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨B₂, hB₂, rfl⟩
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases Finset.mem_image.mp ha₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨i₂, hi₂, heq⟩
      have hi : i₁ = i₂ := liftNat_inj k heq.symm
      subst hi
      have hB : B₁ = B₂ := (huniq i₁ (Finset.mem_univ _)).unique ⟨hB₁, hi₁⟩ ⟨hB₂, hi₂⟩
      exact hneJ (congrArg (mapBlock k) hB)
    · ext a
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨J, ⟨B, -, rfl⟩, ha⟩
        rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
        simp only [liftNat]; omega
      · intro ha
        obtain ⟨B, ⟨hB, hiB⟩, -⟩ := huniq ⟨a - 1, by omega⟩ (Finset.mem_univ _)
        refine ⟨mapBlock k B, ⟨B, hB, rfl⟩, Finset.mem_image.mpr ⟨⟨a - 1, by omega⟩, hiB, ?_⟩⟩
        simp only [liftNat]; omega
  · rintro ⟨⟨hsub, hcard⟩, hne, hdisj, hcov⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B _
      rw [Finset.mem_powerset]
      intro _ _
      exact Finset.mem_univ _
    · rwa [Finset.card_image_of_injective P (mapBlock_inj k)] at hcard
    · intro B hB
      have := hne (mapBlock k B) (Finset.mem_image_of_mem _ hB)
      rcases this with ⟨a, ha⟩
      rcases Finset.mem_image.mp ha with ⟨i, hi, -⟩
      exact ⟨i, hi⟩
    · intro i _
      have hi : liftNat k i ∈ (P.image (mapBlock k)).biUnion id := by
        rw [hcov]; simp only [liftNat, Finset.mem_Icc]; omega
      rcases Finset.mem_biUnion.mp hi with ⟨J, hJ, hiJ⟩
      rcases Finset.mem_image.mp hJ with ⟨B, hB, rfl⟩
      refine ⟨B, ⟨hB, ?_⟩, ?_⟩
      · rcases Finset.mem_image.mp hiJ with ⟨i', hi', heq⟩
        have : i' = i := liftNat_inj k heq
        rwa [← this]
      · rintro B' ⟨hB', hiB'⟩
        by_contra hneB
        have hneM : mapBlock k B' ≠ mapBlock k B := fun h => hneB (mapBlock_inj k h)
        have hd := hdisj _ (Finset.mem_image_of_mem _ hB') _ (Finset.mem_image_of_mem _ hB) hneM
        exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ hiB') hiJ

private lemma unmap_mem_of_mem_mapPart (k : ℕ) (P : Finset (Finset (Fin k)))
    {J : Finset ℕ} (hJ : J ∈ mapPart k P) : unmapBlock k J ∈ P := by
  rcases Finset.mem_image.mp hJ with ⟨B, hB, rfl⟩
  rwa [unmap_mapBlock]

private lemma injection_eq (k p : ℕ) (P : Finset (Finset (Fin k))) (x : ℕ → ℂ) :
    (∑ g : P ↪ Fin p, ∏ B : P, x ((g B).val + 1) ^ B.val.card) =
      ∑ j ∈ ((mapPart k P).pi (fun _ => Finset.Icc 1 p)).filter (fun j =>
          ∀ J₁ (h₁ : J₁ ∈ mapPart k P), ∀ J₂ (h₂ : J₂ ∈ mapPart k P),
            j J₁ h₁ = j J₂ h₂ → J₁ = J₂),
        ∏ J ∈ (mapPart k P).attach, x (j J.val J.property) ^ J.val.card := by
  refine Finset.sum_bij
    (fun (g : P ↪ Fin p) _ =>
      fun J hJ => (g ⟨unmapBlock k J, unmap_mem_of_mem_mapPart k P hJ⟩).val + 1)
    ?_ ?_ ?_ ?_
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · intro J hJ; omega
    · intro J₁ h₁ J₂ h₂ heq
      have hsub : (⟨unmapBlock k J₁, unmap_mem_of_mem_mapPart k P h₁⟩ : P) =
          ⟨unmapBlock k J₂, unmap_mem_of_mem_mapPart k P h₂⟩ :=
        g.injective (Fin.ext (by omega))
      have hunmap : unmapBlock k J₁ = unmapBlock k J₂ := congrArg Subtype.val hsub
      rcases Finset.mem_image.mp h₁ with ⟨B₁, -, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨B₂, -, rfl⟩
      rw [unmap_mapBlock, unmap_mapBlock] at hunmap
      rw [hunmap]
  · intro g₁ _ g₂ _ heq
    ext ⟨B, hB⟩
    have hmem : mapBlock k B ∈ mapPart k P := Finset.mem_image_of_mem _ hB
    have h := congrFun (congrFun heq (mapBlock k B)) hmem
    have hu : (⟨unmapBlock k (mapBlock k B), unmap_mem_of_mem_mapPart k P hmem⟩ : P) = ⟨B, hB⟩ :=
      Subtype.ext (unmap_mapBlock k B)
    rw [hu] at h
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_Icc] at hj
    rcases hj with ⟨hmem, hinj⟩
    refine ⟨⟨fun B => ⟨j (mapBlock k B.val) (Finset.mem_image_of_mem _ B.property) - 1, by
        have := hmem (mapBlock k B.val) (Finset.mem_image_of_mem _ B.property)
        omega⟩, ?_⟩, Finset.mem_univ _, ?_⟩
    · intro B₁ B₂ heq
      have h1 := hmem (mapBlock k B₁.val) (Finset.mem_image_of_mem _ B₁.property)
      have h2 := hmem (mapBlock k B₂.val) (Finset.mem_image_of_mem _ B₂.property)
      have hv : j (mapBlock k B₁.val) (Finset.mem_image_of_mem _ B₁.property) =
          j (mapBlock k B₂.val) (Finset.mem_image_of_mem _ B₂.property) := by
        have := congrArg Fin.val heq
        dsimp at this
        omega
      have hm := hinj _ (Finset.mem_image_of_mem _ B₁.property) _ (Finset.mem_image_of_mem _ B₂.property) hv
      exact Subtype.ext (mapBlock_inj k hm)
    · funext J hJ
      rcases Finset.mem_image.mp hJ with ⟨B, hB, rfl⟩
      have hmemB : mapBlock k B ∈ mapPart k P := Finset.mem_image_of_mem _ hB
      have h1 := hmem (mapBlock k B) hmemB
      change (j (mapBlock k (unmapBlock k (mapBlock k B)))
        (Finset.mem_image_of_mem _ (unmap_mem_of_mem_mapPart k P hmemB)) - 1) + 1 = j (mapBlock k B) hmemB
      have heqJ : mapBlock k (unmapBlock k (mapBlock k B)) = mapBlock k B := by rw [unmap_mapBlock]
      simp_rw [heqJ]
      omega
  · intro g _
    refine Finset.prod_bij
      (fun (B : P) _ => (⟨mapBlock k B.val, Finset.mem_image_of_mem _ B.property⟩ : {J // J ∈ mapPart k P}))
      (fun _ _ => Finset.mem_attach _ _)
      (fun B₁ _ B₂ _ heq => Subtype.ext (mapBlock_inj k (congrArg Subtype.val heq)))
      (by rintro ⟨J, hJ⟩ _
          rcases Finset.mem_image.mp hJ with ⟨B, hB, rfl⟩
          exact ⟨⟨B, hB⟩, Finset.mem_univ _, rfl⟩)
      (by intro B _
          have hu : (⟨unmapBlock k (mapBlock k B.val),
            unmap_mem_of_mem_mapPart k P (Finset.mem_image_of_mem _ B.property)⟩ : P) = B :=
            Subtype.ext (unmap_mapBlock k B.val)
          dsimp
          rw [hu, mapBlock_card])

private lemma lhs_eq (m n p : ℕ) (hpn : p ≤ n) (x : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 (min (m - 1) n),
      Audit.A5117.tupleSum (Finset.univ : Finset (Fin (m - 1))) q
        (fun j : Fin p => x ((j.castLE hpn).val + 1))) =
    ∑ q ∈ Finset.Icc 1 (min (m - 1) n),
      ∑ Q ∈ Audit.A5117s4.setPartitions (Finset.Icc 1 (m - 1)) q,
        ∑ j ∈ (Q.pi (fun _ => Finset.Icc 1 p)).filter (fun j =>
            ∀ J₁ (h₁ : J₁ ∈ Q), ∀ J₂ (h₂ : J₂ ∈ Q), j J₁ h₁ = j J₂ h₂ → J₁ = J₂),
          ∏ J ∈ Q.attach, x (j J.val J.property) ^ J.val.card := by
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold Audit.A5117.tupleSum Audit.A5117.injectionSum
  refine Finset.sum_bij (fun P _ => mapPart (m - 1) P) ?_ ?_ ?_ ?_
  · intro P hP
    exact (mapPart_mem_iff (m - 1) q P).mp hP
  · intro P₁ _ P₂ _ heq
    ext B
    have := congrArg (fun S => mapBlock (m - 1) B ∈ S) heq
    simp only [mapPart, Finset.mem_image, (mapBlock_inj (m - 1)).eq_iff, exists_eq_right] at this
    exact Iff.of_eq this
  · intro Q hQ
    have hsub : ∀ J ∈ Q, J ⊆ Finset.Icc 1 (m - 1) := by
      simp only [Audit.A5117s4.setPartitions, Finset.mem_filter, Finset.mem_powersetCard] at hQ
      intro J hJ
      exact Finset.mem_powerset.mp (hQ.1.1 hJ)
    have hmap : mapPart (m - 1) (unmapPart (m - 1) Q) = Q := by
      ext J
      simp only [mapPart, unmapPart, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨J', hJ', rfl⟩, rfl⟩
        rwa [map_unmapBlock (m - 1) (hsub J' hJ')]
      · intro hJ
        exact ⟨unmapBlock (m - 1) J, ⟨J, hJ, rfl⟩, map_unmapBlock (m - 1) (hsub J hJ)⟩
    refine ⟨unmapPart (m - 1) Q, ?_, hmap⟩
    rw [mapPart_mem_iff, hmap]
    exact hQ
  · intro P _
    simpa only [Fin.val_castLE] using injection_eq (m - 1) p P x

private lemma rhs_eq (n : ℕ) (x : ℕ → ℂ) :
    (∑ j : Fin n, x (j.val + 1)) = ∑ j ∈ Finset.Icc 1 n, x j := by
  refine Finset.sum_bij (fun (j : Fin n) _ => j.val + 1) ?_ ?_ ?_ ?_
  · intro j _; simp only [Finset.mem_Icc]; omega
  · intro a _ b _ h; exact Fin.ext (by omega)
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    refine ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp; omega
  · intro _ _; rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5117.claim_4 ↔ Audit.A5117s4.claim_1 := by
  constructor
  · intro h m n p hm _ hp hpn x
    rw [← lhs_eq m n p hpn x, ← rhs_eq n x]
    exact h m n p hm hp hpn (fun j => x (j.val + 1))
  · intro h m n p hm hp hpn x
    let x' : ℕ → ℂ := fun i => if hi : 1 ≤ i ∧ i ≤ n then x ⟨i - 1, by omega⟩ else 0
    have hL := lhs_eq m n p hpn x'
    have hR := rhs_eq n x'
    have hx (j : Fin n) : x' (j.val + 1) = x j := by
      exact (dite_eq_left (by omega : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n)).trans (congrArg x (Fin.ext (by dsimp)))
    have h0 := h m n p hm (le_trans hp hpn) hp hpn x'
    rw [← hL, ← hR] at h0
    simpa only [hx] using h0

end Sub.S5117s4
