import Audit.A4031
import Audit.A4031s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6321

open scoped Classical

private lemma deg_eq_of_equiv {V W : Type}
    (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph W)
    (e : W ≃ ↥S) (hadj : ∀ x y : W, H.Adj x y ↔ G.Adj (e x).1 (e y).1)
    (x : W) [Fintype (H.neighborSet x)] :
    H.degree x = Audit.A4031.deg G S (e x).1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold Audit.A4031.deg Audit.A4031.nb
  refine Finset.card_nbij' (fun y => (e y).1)
    (fun v => if hv : v ∈ S then e.symm ⟨v, hv⟩ else x) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(e y).2, (hadj x y).mp hy⟩)
  · intro v hv
    obtain ⟨hvS, hgv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    simp only [hvS, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (hadj x (e.symm ⟨v, hvS⟩)).mpr (by simpa using hgv)
  · intro y _
    simp only [(e y).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro v hv
    obtain ⟨hvS, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    simp only [hvS, ↓reduceDIte, Equiv.apply_symm_apply]

private lemma lowerBound_eq_low_of_equiv {V W : Type} [Fintype W]
    (G : SimpleGraph V) (S : Finset V) (H : SimpleGraph W)
    (e : W ≃ ↥S) (hadj : ∀ x y : W, H.Adj x y ↔ G.Adj (e x).1 (e y).1) (lam : ℝ) :
    Audit.A4031s10.lowerBound H lam = Audit.A4031.low G S lam := by
  unfold Audit.A4031s10.lowerBound Audit.A4031.low Audit.A4031.rootL
  rw [← Finset.prod_coe_sort S]
  refine Fintype.prod_equiv e _ _ (fun x => ?_)
  rw [deg_eq_of_equiv G S H e hadj x]

private lemma low_union_no_cross {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hdisj : Disjoint A B) (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) (lam : ℝ) :
    Audit.A4031.low G (A ∪ B) lam = Audit.A4031.low G A lam * Audit.A4031.low G B lam := by
  unfold Audit.A4031.low
  rw [Finset.prod_union hdisj]
  congr 1
  · apply Finset.prod_congr rfl
    intro u hu
    have hnb : Audit.A4031.nb G (A ∪ B) u = Audit.A4031.nb G A u := by
      ext v
      simp only [Audit.A4031.nb, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hvA | hvB, hadj⟩
        · exact ⟨hvA, hadj⟩
        · exact False.elim (hno u hu v hvB hadj)
      · rintro ⟨hvA, hadj⟩
        exact ⟨Or.inl hvA, hadj⟩
    simp only [Audit.A4031.deg, hnb]
  · apply Finset.prod_congr rfl
    intro v hv
    have hnb : Audit.A4031.nb G (A ∪ B) v = Audit.A4031.nb G B v := by
      ext u
      simp only [Audit.A4031.nb, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨huA | huB, hadj⟩
        · exact False.elim (hno u huA v hv hadj.symm)
        · exact ⟨huB, hadj⟩
      · rintro ⟨huB, hadj⟩
        exact ⟨Or.inr huB, hadj⟩
    simp only [Audit.A4031.deg, hnb]

private lemma low_nonneg {V : Type} (G : SimpleGraph V) (S : Finset V) (lam : ℝ) (hlam : 0 < lam) :
    0 ≤ Audit.A4031.low G S lam := by
  unfold Audit.A4031.low Audit.A4031.rootL
  apply Finset.prod_nonneg
  intro v _
  exact Real.rpow_nonneg (by positivity) _

private lemma walk_lift_to_comp {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (w : V) (hw : w ∈ S) :
    let H := G.induce (S : Set V)
    let C : Finset V := S.filter (fun v => ∃ hv : v ∈ S, H.Reachable ⟨w, hw⟩ ⟨v, hv⟩)
    ∀ {a b : ↥(S : Set V)} (_ : H.Walk a b),
      (ha : a.1 ∈ C) →
      ∃ (hb : b.1 ∈ C), (G.induce (C : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  intro H C a b p
  induction p with
  | nil =>
    intro ha
    exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons u v z huv _ ih =>
    intro huC
    have hu_reach : H.Reachable ⟨w, hw⟩ u := by
      obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp huC
      exact hreach
    have hvC : v.1 ∈ C := by
      refine Finset.mem_filter.mpr ⟨v.2, v.2, hu_reach.trans (SimpleGraph.Adj.reachable huv)⟩
    obtain ⟨hzC, hrest⟩ := ih hvC
    have hstep : (G.induce (C : Set V)).Adj ⟨u.1, huC⟩ ⟨v.1, hvC⟩ := huv
    exact ⟨hzC, (SimpleGraph.Adj.reachable hstep).trans hrest⟩

theorem solution : Audit.A4031.claim_10 ↔ Audit.A4031s10.claim_1 := by
  constructor
  · intro h V _ G w lam _ hmax hlam
    let _ : DecidableEq V := Classical.decEq V
    let eU : V ≃ ↥(Finset.univ : Finset V) :=
      { toFun := fun v => ⟨v, Finset.mem_univ v⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hdeg_univ : ∀ v : V, G.degree v = Audit.A4031.deg G Finset.univ v :=
      fun v => deg_eq_of_equiv G Finset.univ G eU (fun _ _ => Iff.rfl) v
    have hwmax : Audit.A4031.maximumAt G Finset.univ w :=
      ⟨Finset.mem_univ w, fun v _ => by rw [← hdeg_univ, ← hdeg_univ]; exact hmax v⟩
    have hstep := h V G Finset.univ lam hlam w hwmax
    have hG : Audit.A4031s10.lowerBound G lam = Audit.A4031.low G Finset.univ lam :=
      lowerBound_eq_low_of_equiv G Finset.univ G eU (fun _ _ => Iff.rfl) lam
    let eE : {v : V | v ≠ w} ≃ ↥(Finset.univ.erase w) :=
      { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, Finset.ne_of_mem_erase x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : Audit.A4031s10.lowerBound (G.induce {v : V | v ≠ w}) lam =
        Audit.A4031.low G (Finset.univ.erase w) lam :=
      lowerBound_eq_low_of_equiv G (Finset.univ.erase w) (G.induce {v : V | v ≠ w}) eE
        (fun _ _ => Iff.rfl) lam
    have hmem_rest : ∀ v : V, v ∈ Audit.A4031.restV G Finset.univ w ↔ v ≠ w ∧ ¬ G.Adj w v := by
      intro v
      simp [Audit.A4031.restV, Audit.A4031.closedN, Audit.A4031.nb]
    let eR : {v : V | v ≠ w ∧ ¬ G.Adj w v} ≃ ↥(Audit.A4031.restV G Finset.univ w) :=
      { toFun := fun x => ⟨x.1, (hmem_rest x.1).mpr x.2⟩
        invFun := fun x => ⟨x.1, (hmem_rest x.1).mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h2 : Audit.A4031s10.lowerBound (G.induce {v : V | v ≠ w ∧ ¬ G.Adj w v}) lam =
        Audit.A4031.low G (Audit.A4031.restV G Finset.univ w) lam :=
      lowerBound_eq_low_of_equiv G (Audit.A4031.restV G Finset.univ w)
        (G.induce {v : V | v ≠ w ∧ ¬ G.Adj w v}) eR (fun _ _ => Iff.rfl) lam
    rw [hG, h1, h2]
    exact hstep
  · intro h V _ G S p hp w hw
    let H := G.induce (S : Set V)
    let C : Finset V := S.filter (fun v => ∃ hv : v ∈ S, H.Reachable ⟨w, hw.1⟩ ⟨v, hv⟩)
    let R : Finset V := S \ C
    have hCS : C ⊆ S := Finset.filter_subset _ _
    have hwC : w ∈ C := Finset.mem_filter.mpr ⟨hw.1, hw.1, SimpleGraph.Reachable.refl _⟩
    have hdisj : Disjoint C R := Finset.disjoint_sdiff
    have hunion : C ∪ R = S := Finset.union_sdiff_of_subset hCS
    have hno : ∀ u ∈ C, ∀ v ∈ R, ¬ G.Adj u v := by
      intro u huC v hvR hadj
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hvR).1
      have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hvR).2
      obtain ⟨huS, _, hreach⟩ := Finset.mem_filter.mp huC
      apply hv_notC
      refine Finset.mem_filter.mpr ⟨hvS, hvS, hreach.trans
        (SimpleGraph.Adj.reachable (show H.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj))⟩
    have : Nonempty ↥(C : Set V) := ⟨⟨w, hwC⟩⟩
    have hconn : (G.induce (C : Set V)).Connected := SimpleGraph.Connected.mk fun x y => by
      obtain ⟨_, _, hx_reach⟩ := Finset.mem_filter.mp x.2
      obtain ⟨_, _, hy_reach⟩ := Finset.mem_filter.mp y.2
      obtain ⟨px⟩ := hx_reach
      obtain ⟨py⟩ := hy_reach
      obtain ⟨_, hwx⟩ := walk_lift_to_comp G S w hw.1 px hwC
      obtain ⟨_, hwy⟩ := walk_lift_to_comp G S w hw.1 py hwC
      exact hwx.symm.trans hwy
    let eC : ↥(C : Set V) ≃ ↥C := Equiv.refl _
    have hmaxC : ∀ x : ↥(C : Set V),
        (G.induce (C : Set V)).degree x ≤ (G.induce (C : Set V)).degree ⟨w, hwC⟩ := by
      intro x
      rw [deg_eq_of_equiv G C (G.induce (C : Set V)) eC (fun _ _ => Iff.rfl) x,
        deg_eq_of_equiv G C (G.induce (C : Set V)) eC (fun _ _ => Iff.rfl) ⟨w, hwC⟩]
      have hdegC : ∀ u ∈ C, Audit.A4031.deg G C u = Audit.A4031.deg G S u := by
        intro u huC
        unfold Audit.A4031.deg
        congr 1
        ext v
        simp only [Audit.A4031.nb, Finset.mem_filter]
        constructor
        · rintro ⟨hvC, hadj⟩
          exact ⟨hCS hvC, hadj⟩
        · rintro ⟨hvS, hadj⟩
          refine ⟨?_, hadj⟩
          by_contra hv_notC
          exact hno u huC v (Finset.mem_sdiff.mpr ⟨hvS, hv_notC⟩) hadj
      change Audit.A4031.deg G C x.1 ≤ Audit.A4031.deg G C w
      rw [hdegC x.1 x.2, hdegC w hwC]
      exact hw.2 x.1 (hCS x.2)
    have hCstep := h ↥(C : Set V) (G.induce (C : Set V)) ⟨w, hwC⟩ p hconn hmaxC hp
    have hC_lhs : ∀ [Fintype ↥(C : Set V)],
        Audit.A4031s10.lowerBound (G.induce (C : Set V)) p = Audit.A4031.low G C p :=
      fun {_} => lowerBound_eq_low_of_equiv G C (G.induce (C : Set V)) eC (fun _ _ => Iff.rfl) p
    let eCE : {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩} ≃ ↥(C.erase w) :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h0 => x.2 (Subtype.ext h0), x.1.2⟩⟩
        invFun := fun y => ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
          fun h0 => Finset.ne_of_mem_erase y.2 (congrArg Subtype.val h0)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hC_erase : ∀ {_ : Fintype {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩}},
        Audit.A4031s10.lowerBound ((G.induce (C : Set V)).induce {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩}) p =
          Audit.A4031.low G (C.erase w) p :=
      fun {_} => lowerBound_eq_low_of_equiv G (C.erase w)
        ((G.induce (C : Set V)).induce {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩}) eCE
        (fun _ _ => Iff.rfl) p
    have hmem_restC : ∀ v : V, v ∈ Audit.A4031.restV G C w ↔ v ∈ C ∧ v ≠ w ∧ ¬ G.Adj w v := by
      intro v
      simp [Audit.A4031.restV, Audit.A4031.closedN, Audit.A4031.nb]
      tauto
    let eCR : {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩ ∧ ¬ (G.induce (C : Set V)).Adj ⟨w, hwC⟩ v} ≃
        ↥(Audit.A4031.restV G C w) :=
      { toFun := fun x => ⟨x.1.1, (hmem_restC x.1.1).mpr ⟨x.1.2, fun h0 => x.2.1 (Subtype.ext h0), x.2.2⟩⟩
        invFun := fun y => ⟨⟨y.1, ((hmem_restC y.1).mp y.2).1⟩,
          ⟨fun h0 => ((hmem_restC y.1).mp y.2).2.1 (congrArg Subtype.val h0),
            ((hmem_restC y.1).mp y.2).2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hC_rest : ∀ {_ : Fintype {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩ ∧ ¬ (G.induce (C : Set V)).Adj ⟨w, hwC⟩ v}},
        Audit.A4031s10.lowerBound
          ((G.induce (C : Set V)).induce {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩ ∧ ¬ (G.induce (C : Set V)).Adj ⟨w, hwC⟩ v}) p =
          Audit.A4031.low G (Audit.A4031.restV G C w) p :=
      fun {_} => lowerBound_eq_low_of_equiv G (Audit.A4031.restV G C w)
        ((G.induce (C : Set V)).induce {v : ↥(C : Set V) | v ≠ ⟨w, hwC⟩ ∧ ¬ (G.induce (C : Set V)).Adj ⟨w, hwC⟩ v})
        eCR (fun _ _ => Iff.rfl) p
    rw [hC_lhs, hC_erase, hC_rest] at hCstep
    have hS_eq : Audit.A4031.low G S p = Audit.A4031.low G C p * Audit.A4031.low G R p := by
      rw [← hunion]
      exact low_union_no_cross G C R hdisj hno p
    have hSe_eq : Audit.A4031.low G (S.erase w) p =
        Audit.A4031.low G (C.erase w) p * Audit.A4031.low G R p := by
      have hu : C.erase w ∪ R = S.erase w := by
        ext v
        simp only [Finset.mem_union, Finset.mem_erase, R, Finset.mem_sdiff]
        constructor
        · rintro (⟨hne, hvC⟩ | ⟨hvS, hv_notC⟩)
          · exact ⟨hne, hCS hvC⟩
          · exact ⟨fun h0 => hv_notC (h0 ▸ hwC), hvS⟩
        · rintro ⟨hne, hvS⟩
          by_cases hvC : v ∈ C
          · exact Or.inl ⟨hne, hvC⟩
          · exact Or.inr ⟨hvS, hvC⟩
      rw [← hu]
      exact low_union_no_cross G (C.erase w) R
        (Finset.disjoint_of_subset_left (Finset.erase_subset w C) hdisj)
        (fun u hu v hv => hno u (Finset.mem_of_mem_erase hu) v hv) p
    have hSr_eq : Audit.A4031.low G (Audit.A4031.restV G S w) p =
        Audit.A4031.low G (Audit.A4031.restV G C w) p * Audit.A4031.low G R p := by
      have hu : Audit.A4031.restV G C w ∪ R = Audit.A4031.restV G S w := by
        ext v
        simp only [Finset.mem_union, Audit.A4031.restV, Audit.A4031.closedN, Audit.A4031.nb,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter, R]
        constructor
        · rintro (⟨hvC, hnot⟩ | ⟨hvS, hv_notC⟩)
          · refine ⟨hCS hvC, ?_⟩
            rintro (rfl | ⟨_, hadj⟩)
            · exact hnot (Or.inl rfl)
            · exact hnot (Or.inr ⟨hvC, hadj⟩)
          · refine ⟨hvS, ?_⟩
            rintro (rfl | ⟨_, hadj⟩)
            · exact hv_notC hwC
            · exact hno w hwC v (Finset.mem_sdiff.mpr ⟨hvS, hv_notC⟩) hadj
        · rintro ⟨hvS, hnot⟩
          by_cases hvC : v ∈ C
          · left
            refine ⟨hvC, ?_⟩
            rintro (rfl | ⟨_, hadj⟩)
            · exact hnot (Or.inl rfl)
            · exact hnot (Or.inr ⟨hvS, hadj⟩)
          · exact Or.inr ⟨hvS, hvC⟩
      rw [← hu]
      exact low_union_no_cross G (Audit.A4031.restV G C w) R
        (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj)
        (fun u hu v hv => hno u (Finset.sdiff_subset hu) v hv) p
    rw [hS_eq, hSe_eq, hSr_eq]
    have hRnn : 0 ≤ Audit.A4031.low G R p := low_nonneg G R p hp
    have hmul := mul_le_mul_of_nonneg_right hCstep hRnn
    linarith

end Sub.S6321
