import Mathlib
import Audit.A2916
import Audit.A2916s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s22

theorem solution : Audit.A2916.claim_22 ↔ Audit.A2916s22.claim_1 := by
  have h_tensor :
      ∀ {k n : ℕ} (G : Audit.A2916.KUniformHypergraph k n) (hk : 1 ≤ k)
        (lam : ℝ) (x : Fin n → ℝ) (i : Fin n),
        Audit.A2916.tensorApply hk
          (fun idx => lam * Audit.A2916.idTensor k n idx - Audit.A2916.laplacianTensor G idx) x i = 0 ↔
        lam * x i ^ (k - 1) =
          (G.degree i : ℝ) * x i ^ (k - 1) -
            ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s := by
    intro k n G hk lam x i
    have hk3 : 3 ≤ k := G.hk
    let cons : (Fin (k - 1) → Fin n) → (Fin k → Fin n) :=
      fun f j => if h : j.1 = 0 then i else f ⟨j.1 - 1, by omega⟩
    have hcons0 : ∀ f : Fin (k - 1) → Fin n, cons f ⟨0, by omega⟩ = i := by
      intro f
      exact dif_pos rfl
    have hconsS : ∀ (f : Fin (k - 1) → Fin n) (r : Fin (k - 1)),
        cons f ⟨r.1 + 1, by omega⟩ = f r := by
      intro f r
      change (if h : r.1 + 1 = 0 then i else f ⟨r.1 + 1 - 1, by omega⟩) = f r
      have hne : r.1 + 1 ≠ 0 := Nat.succ_ne_zero r.1
      rw [dif_neg hne]
      exact congrArg f (Fin.ext (Nat.add_sub_cancel r.1 1))
    have h_const : ∀ f : Fin (k - 1) → Fin n,
        (∀ a b : Fin k, cons f a = cons f b) ↔ f = fun _ => i := by
      intro f
      constructor
      · intro h
        funext r
        have h1 := h ⟨r.1 + 1, by omega⟩ ⟨0, by omega⟩
        rw [hconsS f r, hcons0 f] at h1
        exact h1
      · intro hf a b
        have hci : ∀ c : Fin k, cons f c = i := by
          intro c
          by_cases hc : c.1 = 0
          · change (if h : c.1 = 0 then i else f ⟨c.1 - 1, by omega⟩) = i
            exact dif_pos hc
          · change (if h : c.1 = 0 then i else f ⟨c.1 - 1, by omega⟩) = i
            exact (dif_neg hc).trans (congrFun hf ⟨c.1 - 1, by omega⟩)
        rw [hci a, hci b]
    have h_split :
        Audit.A2916.tensorApply hk
          (fun idx => lam * Audit.A2916.idTensor k n idx - Audit.A2916.laplacianTensor G idx) x i =
        (∑ f : Fin (k - 1) → Fin n,
          lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r)) -
        (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) +
        (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) := by
      unfold Audit.A2916.tensorApply Audit.A2916.laplacianTensor
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      change (lam * Audit.A2916.idTensor k n (cons f) -
          (Audit.A2916.degTensor G (cons f) - Audit.A2916.adjTensor G (cons f))) *
        ∏ r : Fin (k - 1), x (f r) =
        lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r) -
        Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r) +
        Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)
      ring
    have h_id :
        (∑ f : Fin (k - 1) → Fin n,
          lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        lam * x i ^ (k - 1) := by
      have hs :
          (∑ f : Fin (k - 1) → Fin n,
            lam * Audit.A2916.idTensor k n (cons f) * ∏ r : Fin (k - 1), x (f r)) =
          lam * Audit.A2916.idTensor k n (cons (fun _ => i)) *
            ∏ _r : Fin (k - 1), x i := by
        refine Finset.sum_eq_single_of_mem (fun _ => i) (Finset.mem_univ _) fun f _ hf => ?_
        unfold Audit.A2916.idTensor
        have hc : ¬ ∀ a b : Fin k, cons f a = cons f b := fun h => hf ((h_const f).1 h)
        rw [if_neg hc, mul_zero, zero_mul]
      rw [hs]
      unfold Audit.A2916.idTensor
      have hc : ∀ a b : Fin k, cons (fun _ => i) a = cons (fun _ => i) b :=
        (h_const (fun _ => i)).2 rfl
      rw [if_pos hc, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_deg :
        (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        (G.degree i : ℝ) * x i ^ (k - 1) := by
      have hs :
          (∑ f : Fin (k - 1) → Fin n,
            Audit.A2916.degTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
          Audit.A2916.degTensor G (cons (fun _ => i)) *
            ∏ _r : Fin (k - 1), x i := by
        refine Finset.sum_eq_single_of_mem (fun _ => i) (Finset.mem_univ _) fun f _ hf => ?_
        unfold Audit.A2916.degTensor
        have hc : ¬ ∀ a b : Fin k, cons f a = cons f b := fun h => hf ((h_const f).1 h)
        rw [if_neg hc, zero_mul]
      rw [hs]
      unfold Audit.A2916.degTensor
      have hc : ∀ a b : Fin k, cons (fun _ => i) a = cons (fun _ => i) b :=
        (h_const (fun _ => i)).2 rfl
      rw [if_pos hc, hcons0 (fun _ => i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_img_cons : ∀ f : Fin (k - 1) → Fin n,
        Finset.image (cons f) Finset.univ = insert i (Finset.image f Finset.univ) := by
      intro f
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 = 0
        · left
          change (if h : j.1 = 0 then i else f ⟨j.1 - 1, by omega⟩) = i
          exact dif_pos hj
        · right
          refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
          change f ⟨j.1 - 1, by omega⟩ = if h : j.1 = 0 then i else f ⟨j.1 - 1, by omega⟩
          rw [dif_neg hj]
      · rintro (hv | ⟨r, hv⟩)
        · rw [hv]
          exact ⟨⟨0, by omega⟩, hcons0 f⟩
        · rw [← hv]
          exact ⟨⟨r.1 + 1, by omega⟩, hconsS f r⟩
    have h_fiber_char : ∀ (e : Finset (Fin n)), e ∈ G.edges → i ∈ e →
        ∀ f : Fin (k - 1) → Fin n,
          Finset.image (cons f) Finset.univ = e ↔
          Function.Injective f ∧ Finset.image f Finset.univ = e.erase i := by
      intro e he hie f
      have hecard : e.card = k := G.uniform e he
      have herase : (e.erase i).card = k - 1 := by
        rw [Finset.card_erase_of_mem hie, hecard]
      constructor
      · intro hf
        rw [h_img_cons f] at hf
        have hnot : i ∉ Finset.image f Finset.univ := by
          intro hmem
          have heq : Finset.image f Finset.univ = e := by
            rw [← hf, Finset.insert_eq_of_mem hmem]
          have hle : (Finset.image f Finset.univ).card ≤ k - 1 := by
            have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (k - 1)))) (f := f)
            rw [Finset.card_univ, Fintype.card_fin] at h1
            exact h1
          rw [heq, hecard] at hle
          omega
        have himg : Finset.image f Finset.univ = e.erase i := by
          rw [← hf, Finset.erase_insert hnot]
        have hinj : Function.Injective f := by
          have hcard : (Finset.image f Finset.univ).card =
              (Finset.univ : Finset (Fin (k - 1))).card := by
            rw [himg, herase, Finset.card_univ, Fintype.card_fin]
          have hion := Finset.injOn_of_card_image_eq hcard
          intro a b hab
          exact hion ((Finset.mem_univ a))
            ((Finset.mem_univ b)) hab
        exact ⟨hinj, himg⟩
      · rintro ⟨_, himg⟩
        rw [h_img_cons f, himg, Finset.insert_erase hie]
    have h_card_fiber : ∀ (e : Finset (Fin n)), e ∈ G.edges → i ∈ e →
        ∀ (t : Finset (Fin (k - 1) → Fin n)),
          (∀ f, f ∈ t ↔ Finset.image (cons f) Finset.univ = e) →
          t.card = Nat.factorial (k - 1) := by
      intro e he hie t ht
      have herase : (e.erase i).card = k - 1 := by
        rw [Finset.card_erase_of_mem hie, G.uniform e he]
      have heq_card : Fintype.card (Fin (k - 1) ≃ ↥(e.erase i)) = Nat.factorial (k - 1) := by
        have hsub : Fintype.card ↥(e.erase i) = Fintype.card (Fin (k - 1)) := by
          rw [Fintype.card_coe, herase, Fintype.card_fin]
        obtain ⟨e0⟩ := Fintype.card_eq.mp hsub
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (k - 1))) e0)]
        change Fintype.card (Equiv.Perm (Fin (k - 1))) = Nat.factorial (k - 1)
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [← heq_card, ← Finset.card_univ]
      symm
      refine Finset.card_bij
        (fun (σ : Fin (k - 1) ≃ ↥(e.erase i)) _ r => (σ r).1) ?_ ?_ ?_
      · intro σ _
        refine (ht _).2 ((h_fiber_char e he hie (fun r => (σ r).1)).2 ⟨?_, ?_⟩)
        · intro a b hab
          exact σ.injective (Subtype.ext hab)
        · ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, rfl⟩
            exact (σ r).2
          · intro hv
            refine ⟨σ.symm ⟨v, hv⟩, ?_⟩
            change (σ (σ.symm ⟨v, hv⟩)).1 = v
            rw [Equiv.apply_symm_apply]
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext fun r => Subtype.ext (congrFun h r)
      · intro f hf
        obtain ⟨hinj, himg⟩ := (h_fiber_char e he hie f).1 ((ht f).1 hf)
        have hmem : ∀ r : Fin (k - 1), f r ∈ e.erase i := fun r => by
          rw [← himg]
          exact Finset.mem_image_of_mem f (Finset.mem_univ r)
        let g : Fin (k - 1) → ↥(e.erase i) := fun r => ⟨f r, hmem r⟩
        have hginj : Function.Injective g := fun a b hab =>
          hinj (congrArg Subtype.val hab)
        have hgsurj : Function.Surjective g := by
          intro ⟨v, hv⟩
          rw [← himg, Finset.mem_image] at hv
          obtain ⟨r, _, hr⟩ := hv
          exact ⟨r, Subtype.ext hr⟩
        exact ⟨Equiv.ofBijective g ⟨hginj, hgsurj⟩, Finset.mem_univ _, rfl⟩
    have h_adj :
        (∑ f : Fin (k - 1) → Fin n,
          Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
        ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s := by
      let S : Finset (Fin (k - 1) → Fin n) :=
        Finset.univ.filter (fun f => Finset.image (cons f) Finset.univ ∈ G.edges)
      have h_filter :
          (∑ f : Fin (k - 1) → Fin n,
            Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
          ∑ f ∈ S, ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) *
            ∏ r : Fin (k - 1), x (f r) := by
        change (∑ f : Fin (k - 1) → Fin n,
            Audit.A2916.adjTensor G (cons f) * ∏ r : Fin (k - 1), x (f r)) =
          ∑ f ∈ Finset.univ.filter (fun f => Finset.image (cons f) Finset.univ ∈ G.edges),
            ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r)
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        unfold Audit.A2916.adjTensor
        by_cases hf : Finset.image (cons f) Finset.univ ∈ G.edges
        · rw [if_pos hf, if_pos hf]
        · rw [if_neg hf, if_neg hf, zero_mul]
      rw [h_filter]
      have h_maps : ∀ f ∈ S,
          Finset.image (cons f) Finset.univ ∈ G.edges.filter (fun e => i ∈ e) := by
        intro f hf
        have hmem : Finset.image (cons f) Finset.univ ∈ G.edges := (Finset.mem_filter.mp hf).2
        rw [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        rw [h_img_cons f]
        exact Finset.mem_insert_self i _
      rw [← Finset.sum_fiberwise_of_maps_to h_maps]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_filter] at he
      have h_body : ∀ f : Fin (k - 1) → Fin n, Finset.image (cons f) Finset.univ = e →
          ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * (∏ r : Fin (k - 1), x (f r)) =
          ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * (∏ s ∈ e.erase i, x s) := by
        intro f hf
        obtain ⟨hinj, himg⟩ := (h_fiber_char e he.1 he.2 f).1 hf
        congr 1
        rw [← himg, Finset.prod_image (fun a _ b _ hab => hinj hab)]
      rw [Finset.sum_congr rfl (fun f hf => h_body f (Finset.mem_filter.mp hf).2)]
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [h_card_fiber e he.1 he.2 _ fun f => by
        constructor
        · intro hf
          exact (Finset.mem_filter.mp hf).2
        · intro hf
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rw [hf]; exact he.1⟩, hf⟩]
      have hfac : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      rw [← mul_assoc, mul_one_div_cancel hfac, one_mul]
    rw [h_split, h_id, h_deg, h_adj]
    constructor <;> intro h <;> linarith
  have h_path :
      ∀ {k n s : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (E : Finset (Finset (Fin n))),
        (∃ (hd : 0 < s) (f : Fin (s * (k - 1) + 1) ≃ Fin n),
          E = Finset.univ.image (fun r : Fin s =>
            Finset.univ.image (fun j : Fin k =>
              f ⟨r.1 * (k - 1) + j.1, by
                have h1 : (r.1 + 1) * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ r.2
                have h2 : r.1 * (k - 1) + (k - 1) = (r.1 + 1) * (k - 1) :=
                  (Nat.succ_mul r.1 (k - 1)).symm
                omega⟩))) ↔
        (∃ v : ℕ → ℕ → Fin n,
          (∀ t j t' j', Audit.A2916s22.pathValid k s t j → Audit.A2916s22.pathValid k s t' j' →
            v t j = v t' j' → t = t' ∧ j = j') ∧
          (∀ i : Fin n, ∃ t j, Audit.A2916s22.pathValid k s t j ∧ v t j = i) ∧
          E = (Finset.range s).image (Audit.A2916s22.pathEdge v k)) := by
    intro k n s hk hs E
    have hlt : ∀ {t j : ℕ},
        Audit.A2916s22.pathValid k s t j → t * (k - 1) + j < s * (k - 1) + 1 := by
      intro t j hv
      rcases hv with ⟨rfl, hj⟩ | ⟨_, ht, _, hj⟩
      · have h1 : 1 * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ hs
        omega
      · have h1 : (t + 1) * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ ht
        have h2 : t * (k - 1) + (k - 1) = (t + 1) * (k - 1) := (Nat.succ_mul t (k - 1)).symm
        omega
    have henc_inj : ∀ {t j t' j' : ℕ},
        Audit.A2916s22.pathValid k s t j → Audit.A2916s22.pathValid k s t' j' →
        t * (k - 1) + j = t' * (k - 1) + j' → t = t' ∧ j = j' := by
      intro t j t' j' hv hv' heq
      rcases hv with ⟨rfl, hj⟩ | ⟨ht0, ht, hj0, hj⟩ <;>
        rcases hv' with ⟨rfl, hj'⟩ | ⟨ht'0, ht', hj'0, hj'⟩
      · exact ⟨rfl, by omega⟩
      · have h1 : 1 * (k - 1) ≤ t' * (k - 1) := Nat.mul_le_mul_right _ ht'0
        omega
      · have h1 : 1 * (k - 1) ≤ t * (k - 1) := Nat.mul_le_mul_right _ ht0
        omega
      · have htt' : t = t' := by
          rcases lt_trichotomy t t' with h | h | h
          · have h1 : (t + 1) * (k - 1) ≤ t' * (k - 1) := Nat.mul_le_mul_right _ h
            have h2 : t * (k - 1) + (k - 1) = (t + 1) * (k - 1) := (Nat.succ_mul t (k - 1)).symm
            omega
          · exact h
          · have h1 : (t' + 1) * (k - 1) ≤ t * (k - 1) := Nat.mul_le_mul_right _ h
            have h2 : t' * (k - 1) + (k - 1) = (t' + 1) * (k - 1) := (Nat.succ_mul t' (k - 1)).symm
            omega
        subst htt'
        exact ⟨rfl, by omega⟩
    let decT : ℕ → ℕ := fun m => if m < k then 0 else (m - 1) / (k - 1)
    let decJ : ℕ → ℕ := fun m => if m < k then m else (m - 1) % (k - 1) + 1
    have hdec : ∀ m : ℕ, m < s * (k - 1) + 1 →
        Audit.A2916s22.pathValid k s (decT m) (decJ m) ∧
        decT m * (k - 1) + decJ m = m := by
      intro m hm
      by_cases hmk : m < k
      · have hT : decT m = 0 := if_pos hmk
        have hJ : decJ m = m := if_pos hmk
        rw [hT, hJ]
        exact ⟨Or.inl ⟨rfl, hmk⟩, by rw [Nat.zero_mul, Nat.zero_add]⟩
      · have hT : decT m = (m - 1) / (k - 1) := if_neg hmk
        have hJ : decJ m = (m - 1) % (k - 1) + 1 := if_neg hmk
        rw [hT, hJ]
        have hk1 : 0 < k - 1 := by omega
        have hdiv_ge : 1 ≤ (m - 1) / (k - 1) :=
          (Nat.le_div_iff_mul_le hk1).mpr (by omega)
        have hdiv_lt : (m - 1) / (k - 1) < s :=
          Nat.div_lt_of_lt_mul (by
            have hcomm : (k - 1) * s = s * (k - 1) := Nat.mul_comm _ _
            omega)
        have hmod_lt : (m - 1) % (k - 1) < k - 1 := Nat.mod_lt _ hk1
        have hdm : (k - 1) * ((m - 1) / (k - 1)) + (m - 1) % (k - 1) = m - 1 :=
          Nat.div_add_mod (m - 1) (k - 1)
        refine ⟨Or.inr ⟨by omega, hdiv_lt, by omega, by omega⟩, ?_⟩
        rw [Nat.mul_comm]
        omega
    constructor
    · rintro ⟨_, f, rfl⟩
      let v : ℕ → ℕ → Fin n := fun t j =>
        if h : t * (k - 1) + j < s * (k - 1) + 1 then f ⟨t * (k - 1) + j, h⟩
        else f ⟨0, by omega⟩
      have hv_eq : ∀ {t j : ℕ} (hp : Audit.A2916s22.pathValid k s t j),
          v t j = f ⟨t * (k - 1) + j, hlt hp⟩ := fun hp => dif_pos (hlt hp)
      have hv_eq' : ∀ {m t j : ℕ} (hm : m < s * (k - 1) + 1)
          (hp : Audit.A2916s22.pathValid k s t j), m = t * (k - 1) + j →
          v t j = f ⟨m, hm⟩ := by
        intro m t j hm hp hmtj
        rw [hv_eq hp]
        exact congrArg f (Fin.ext hmtj.symm)
      refine ⟨v, ?_, ?_, ?_⟩
      · intro t j t' j' hp hp' heq
        rw [hv_eq hp, hv_eq hp'] at heq
        exact henc_inj hp hp' (congrArg Fin.val (f.injective heq))
      · intro i
        let m := f.symm i
        refine ⟨decT m.1, decJ m.1, (hdec m.1 m.2).1, ?_⟩
        rw [hv_eq (hdec m.1 m.2).1]
        have hm : (⟨decT m.1 * (k - 1) + decJ m.1, hlt (hdec m.1 m.2).1⟩ :
            Fin (s * (k - 1) + 1)) = m := Fin.ext (hdec m.1 m.2).2
        rw [hm]
        exact f.apply_symm_apply i
      · have h_edge_eq : ∀ (t : ℕ) (ht : t < s),
            Audit.A2916s22.pathEdge v k t =
            Finset.univ.image (fun j : Fin k =>
              f ⟨t * (k - 1) + j.1, by
                have h1 : (t + 1) * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ ht
                have h2 : t * (k - 1) + (k - 1) = (t + 1) * (k - 1) :=
                  (Nat.succ_mul t (k - 1)).symm
                omega⟩) := by
          intro t ht
          ext x
          by_cases ht0 : t = 0
          · simp only [Audit.A2916s22.pathEdge, if_pos ht0, Finset.mem_image,
              Finset.mem_range, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩
              exact ⟨⟨j, hj⟩, (hv_eq' _ (Or.inl ⟨rfl, hj⟩) (by simp only [ht0])).symm⟩
            · rintro ⟨j, rfl⟩
              exact ⟨j.1, j.2, hv_eq' _ (Or.inl ⟨rfl, j.2⟩) (by simp only [ht0])⟩
          · simp only [Audit.A2916s22.pathEdge, if_neg ht0, Finset.mem_insert,
              Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, true_and]
            have hp0 : Audit.A2916s22.pathValid k s (t - 1) (k - 1) := by
              by_cases ht1 : t = 1
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
            have hmul : (t - 1) * (k - 1) + (k - 1) = t * (k - 1) := by
              have ht1 : 1 ≤ t := by omega
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
            constructor
            · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
              · exact ⟨⟨0, by omega⟩, (hv_eq' _ hp0 (by simp only [hmul, Nat.add_zero])).symm⟩
              · exact ⟨⟨j, hjk⟩, (hv_eq' _ (Or.inr ⟨by omega, ht, hj1, hjk⟩) rfl).symm⟩
            · rintro ⟨j, rfl⟩
              by_cases hj0 : j.1 = 0
              · left
                exact (hv_eq' _ hp0 (by omega)).symm
              · right
                exact ⟨j.1, ⟨by omega, j.2⟩,
                  hv_eq' _ (Or.inr ⟨by omega, ht, by omega, j.2⟩) rfl⟩
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨r.1, r.2, h_edge_eq r.1 r.2⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, ht⟩, (h_edge_eq t ht).symm⟩
    · rintro ⟨v, hinj, hsurj, rfl⟩
      let g : Fin (s * (k - 1) + 1) → Fin n := fun m => v (decT m.1) (decJ m.1)
      have hginj : Function.Injective g := by
        intro m1 m2 heq
        have h1 := (hdec m1.1 m1.2).1
        have h2 := (hdec m2.1 m2.2).1
        obtain ⟨ht, hj⟩ := hinj _ _ _ _ h1 h2 heq
        apply Fin.ext
        rw [← (hdec m1.1 m1.2).2, ← (hdec m2.1 m2.2).2, ht, hj]
      have hgsurj : Function.Surjective g := by
        intro i
        obtain ⟨t, j, hp, hvtj⟩ := hsurj i
        refine ⟨⟨t * (k - 1) + j, hlt hp⟩, ?_⟩
        have hd := hdec (t * (k - 1) + j) (hlt hp)
        obtain ⟨ht, hj⟩ := henc_inj hd.1 hp hd.2
        change v (decT (t * (k - 1) + j)) (decJ (t * (k - 1) + j)) = i
        rw [ht, hj, hvtj]
      let f : Fin (s * (k - 1) + 1) ≃ Fin n := Equiv.ofBijective g ⟨hginj, hgsurj⟩
      have hf_val : ∀ {t j : ℕ} (hp : Audit.A2916s22.pathValid k s t j),
          f ⟨t * (k - 1) + j, hlt hp⟩ = v t j := by
        intro t j hp
        have hd := hdec (t * (k - 1) + j) (hlt hp)
        obtain ⟨ht, hj⟩ := henc_inj hd.1 hp hd.2
        change v (decT (t * (k - 1) + j)) (decJ (t * (k - 1) + j)) = v t j
        rw [ht, hj]
      have hf_eq : ∀ {m t j : ℕ} (hm : m < s * (k - 1) + 1)
          (hp : Audit.A2916s22.pathValid k s t j), m = t * (k - 1) + j →
          f ⟨m, hm⟩ = v t j := by
        intro m t j hm hp hmtj
        have heq_fin : (⟨m, hm⟩ : Fin (s * (k - 1) + 1)) = ⟨t * (k - 1) + j, hlt hp⟩ :=
          Fin.ext hmtj
        rw [heq_fin, hf_val hp]
      refine ⟨hs, f, ?_⟩
      have h_edge_eq : ∀ (t : ℕ) (ht : t < s),
          Audit.A2916s22.pathEdge v k t =
          Finset.univ.image (fun j : Fin k =>
            f ⟨t * (k - 1) + j.1, by
              have h1 : (t + 1) * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ ht
              have h2 : t * (k - 1) + (k - 1) = (t + 1) * (k - 1) :=
                (Nat.succ_mul t (k - 1)).symm
              omega⟩) := by
        intro t ht
        ext x
        by_cases ht0 : t = 0
        · simp only [Audit.A2916s22.pathEdge, if_pos ht0, Finset.mem_image,
            Finset.mem_range, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨⟨j, hj⟩, hf_eq _ (Or.inl ⟨rfl, hj⟩) (by simp only [ht0])⟩
          · rintro ⟨j, rfl⟩
            exact ⟨j.1, j.2, (hf_eq _ (Or.inl ⟨rfl, j.2⟩) (by simp only [ht0])).symm⟩
        · simp only [Audit.A2916s22.pathEdge, if_neg ht0, Finset.mem_insert,
            Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, true_and]
          have hp0 : Audit.A2916s22.pathValid k s (t - 1) (k - 1) := by
            by_cases ht1 : t = 1
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
          have hmul : (t - 1) * (k - 1) + (k - 1) = t * (k - 1) := by
            have ht1 : 1 ≤ t := by omega
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
          constructor
          · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
            · exact ⟨⟨0, by omega⟩, hf_eq _ hp0 (by simp only [hmul, Nat.add_zero])⟩
            · exact ⟨⟨j, hjk⟩, hf_eq _ (Or.inr ⟨by omega, ht, hj1, hjk⟩) rfl⟩
          · rintro ⟨j, rfl⟩
            by_cases hj0 : j.1 = 0
            · left
              exact hf_eq _ hp0 (by omega)
            · right
              exact ⟨j.1, ⟨by omega, j.2⟩,
                (hf_eq _ (Or.inr ⟨by omega, ht, by omega, j.2⟩) rfl).symm⟩
      ext e
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, (h_edge_eq t ht).symm⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r.1, r.2, h_edge_eq r.1 r.2⟩
  constructor
  · intro h n k s hk hn hs G hp
    let G' : Audit.A2916.KUniformHypergraph k n := ⟨G.edges, hk, hn, G.uniform, G.nontriv⟩
    have hp' : G'.IsHyperpath s := (h_path hk (by omega) G.edges).2 hp
    obtain ⟨x, hx0, hxeq⟩ := h G' s hs hp'
    refine ⟨x, hx0, fun v => ?_⟩
    unfold Audit.A2916s22.lapAct
    exact (h_tensor G' (by omega) 1 x v).1 (hxeq v)
  · intro h k n G s hs hp
    let G' : Audit.A2916s22.Hyp n k := ⟨G.edges, G.uniform, G.nonempty_edges⟩
    have hp' : Audit.A2916s22.IsHyperpath n k s G' :=
      (h_path G.hk (by omega) G.edges).1 hp
    obtain ⟨x, hx0, hxeq⟩ := h n k s G.hk G.hn hs G' hp'
    refine ⟨x, hx0, fun v => ?_⟩
    exact (h_tensor G (by have := G.hk; omega) 1 x v).2 (hxeq v)

end Sub.S2916s22
