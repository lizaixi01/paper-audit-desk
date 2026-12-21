import Mathlib
import Audit.A3560
import Audit.A3560s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3560s2

theorem solution : Audit.A3560.claim_2 ↔ Audit.A3560s2.claim_1 := by
  have hcore : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Audit.A3560.Multigraph V E) (H : Audit.A3560s2.PaperGraph V),
      (∀ u v : V, H.adjacency u v = (Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)).card) →
      ∀ f : V → ℤ,
        let Amax : Finset V := Finset.univ.filter fun v => ∀ w : V, f w ≤ f v
        let Amin : Finset V := Finset.univ.filter fun v => ∀ w : V, f v ≤ f w
        ((∀ v ∈ Amax, (Audit.A3560.outdeg G Amax v : ℤ) ≤ Audit.A3560.lapInt G f v) ∧
          (∀ v ∈ Amin, Audit.A3560.lapInt G f v ≤ -(Audit.A3560.outdeg G Amin v : ℤ))) ↔
        ((∀ v ∈ Audit.A3560s2.PaperMaxSet f,
          (Audit.A3560s2.PaperOutdeg H (Audit.A3560s2.PaperMaxSet f) v : ℤ) ≤
            Audit.A3560s2.PaperLaplacianAt H f v) ∧
          (∀ v ∈ Audit.A3560s2.PaperMinSet f,
          Audit.A3560s2.PaperLaplacianAt H f v ≤
            -(Audit.A3560s2.PaperOutdeg H (Audit.A3560s2.PaperMinSet f) v : ℤ))) := by
    intro V E instFV instDV instFE instDE G H hm f Amax Amin
    let T : V → V → Finset E := fun u v => Finset.univ.filter fun e : E =>
      (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)
    have hdisj : ∀ (U : Finset V) (v : V), Set.PairwiseDisjoint (U : Set V) (fun w => T v w) := by
      intro U v w₁ _ w₂ _ hne
      change Disjoint (T v w₁) (T v w₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      rcases he₁ with ⟨hv1, hw1⟩ | ⟨hw1, hv1⟩ <;> rcases he₂ with ⟨hv2, hw2⟩ | ⟨hw2, hv2⟩
      · exact hne (hw1.symm.trans hw2)
      · exact G.loopless e (hv1.trans hv2.symm)
      · exact G.loopless e (hv2.trans hv1.symm)
      · exact hne (hw1.symm.trans hw2)
    have houtdeg : ∀ (A : Finset V) (v : V),
        Audit.A3560.outdeg G A v = Audit.A3560s2.PaperOutdeg H A v := by
      intro A v
      unfold Audit.A3560.outdeg Audit.A3560s2.PaperOutdeg
      have hU : (Finset.univ.filter fun w : V => w ∉ A).biUnion (fun w => T v w) =
          Finset.univ.filter fun e : E =>
            (G.src e = v ∧ G.dst e ∉ A) ∨ (G.dst e = v ∧ G.src e ∉ A) := by
        ext e
        simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, ⟨hv, hdw⟩ | ⟨hsw, hv⟩⟩
          · exact Or.inl ⟨hv, by rw [hdw]; exact hw⟩
          · exact Or.inr ⟨hv, by rw [hsw]; exact hw⟩
        · rintro (⟨hv, hnot⟩ | ⟨hv, hnot⟩)
          · exact ⟨G.dst e, hnot, Or.inl ⟨hv, rfl⟩⟩
          · exact ⟨G.src e, hnot, Or.inr ⟨rfl, hv⟩⟩
      rw [← hU, Finset.card_biUnion (hdisj _ v)]
      exact Finset.sum_congr rfl fun w _ => (hm v w).symm
    have hlap : ∀ (g : V → ℤ) (v : V),
        Audit.A3560.lapInt G g v = Audit.A3560s2.PaperLaplacianAt H g v := by
      intro g v
      unfold Audit.A3560.lapInt Audit.A3560s2.PaperLaplacianAt
      have hsupp : ∀ e : E, e ∈ Finset.univ →
          e ∉ Finset.univ.biUnion (fun w => T v w) →
          (if G.src e = v then g v - g (G.dst e)
           else if G.dst e = v then g v - g (G.src e) else 0) = 0 := by
        intro e _ he
        have h1 : G.src e ≠ v := fun hs =>
          he (Finset.mem_biUnion.mpr ⟨G.dst e, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hs, rfl⟩⟩⟩)
        have h2 : G.dst e ≠ v := fun hd =>
          he (Finset.mem_biUnion.mpr ⟨G.src e, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hd⟩⟩⟩)
        rw [if_neg h1, if_neg h2]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion (fun w => T v w))) hsupp]
      rw [Finset.sum_biUnion (hdisj Finset.univ v)]
      refine Finset.sum_congr rfl fun w _ => ?_
      trans ∑ _e ∈ T v w, (g v - g w)
      · refine Finset.sum_congr rfl fun e he => ?_
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [if_pos hs, hd]
        · have hne : G.src e ≠ v := fun h => G.loopless e (h.trans hd.symm)
          rw [if_neg hne, if_pos hd, hs]
      · rw [Finset.sum_const, nsmul_eq_mul, ← hm v w]
    have hmax : Amax = Audit.A3560s2.PaperMaxSet f := by
      ext v
      simp only [Amax, Audit.A3560s2.PaperMaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmin : Amin = Audit.A3560s2.PaperMinSet f := by
      ext v
      simp only [Amin, Audit.A3560s2.PaperMinSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hv' : v ∈ Amax := by rw [hmax]; exact hv
        have hr := h1 v hv'
        rw [houtdeg Amax v, hlap f v, hmax] at hr
        exact hr
      · have hv' : v ∈ Amin := by rw [hmin]; exact hv
        have hr := h2 v hv'
        rw [houtdeg Amin v, hlap f v, hmin] at hr
        exact hr
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hv' : v ∈ Audit.A3560s2.PaperMaxSet f := by rw [← hmax]; exact hv
        have hr := h1 v hv'
        rw [← hmax, ← houtdeg Amax v, ← hlap f v] at hr
        exact hr
      · have hv' : v ∈ Audit.A3560s2.PaperMinSet f := by rw [← hmin]; exact hv
        have hr := h2 v hv'
        rw [← hmin, ← houtdeg Amin v, ← hlap f v] at hr
        exact hr
  constructor
  · intro h V instFV instDV H hne hconn f
    let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let E : Type := Σ p : {p : V × V // (ord p.1).val < (ord p.2).val}, Fin (H.adjacency p.1.1 p.1.2)
    let src : E → V := fun e => e.1.1.1
    let dst : E → V := fun e => e.1.1.2
    have hloop : ∀ e : E, src e ≠ dst e := by
      intro e heq
      have hlt : (ord e.1.1.1).val < (ord e.1.1.2).val := e.1.2
      rw [show e.1.1.1 = e.1.1.2 from heq] at hlt
      exact lt_irrefl _ hlt
    have hcard : ∀ u v : V,
        (Finset.univ.filter fun e : E =>
          (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)).card = H.adjacency u v := by
      intro u v
      rcases lt_trichotomy (ord u).val (ord v).val with huv | huv | hvu
      · rw [← Finset.card_fin (H.adjacency u v)]
        symm
        refine Finset.card_bij
          (fun (k : Fin (H.adjacency u v)) _ => (⟨⟨(u, v), huv⟩, k⟩ : E)) ?_ ?_ ?_
        · intro k _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨rfl, rfl⟩
        · intro k₁ _ k₂ _ heq
          exact eq_of_heq (Sigma.mk.inj heq).2
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases e with ⟨⟨⟨a, b⟩, hab⟩, k⟩
          rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · change a = u at ha; change b = v at hb
            subst ha; subst hb
            exact ⟨k, Finset.mem_univ k, rfl⟩
          · change a = v at ha; change b = u at hb
            subst ha; subst hb
            nomatch lt_asymm huv hab
      · have heq : u = v := ord.injective (Fin.ext huv)
        subst heq
        rw [H.loopless u, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact hloop e (ha.trans hb.symm)
        · exact hloop e (ha.trans hb.symm)
      · rw [H.symm u v, ← Finset.card_fin (H.adjacency v u)]
        symm
        refine Finset.card_bij
          (fun (k : Fin (H.adjacency v u)) _ => (⟨⟨(v, u), hvu⟩, k⟩ : E)) ?_ ?_ ?_
        · intro k _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨rfl, rfl⟩
        · intro k₁ _ k₂ _ heq
          exact eq_of_heq (Sigma.mk.inj heq).2
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases e with ⟨⟨⟨a, b⟩, hab⟩, k⟩
          rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · change a = u at ha; change b = v at hb
            subst ha; subst hb
            nomatch lt_asymm hvu hab
          · change a = v at ha; change b = u at hb
            subst ha; subst hb
            exact ⟨k, Finset.mem_univ k, rfl⟩
    have hconnG : ∀ u v : V, Relation.ReflTransGen
        (fun x y => ∃ e : E, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)) u v := by
      intro u v
      have hc := hconn u v
      induction hc with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rw [← hcard] at hstep
        obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hstep)
        exact ⟨e, (Finset.mem_filter.mp he).2⟩
    let G : Audit.A3560.Multigraph V E := ⟨src, dst, hloop, hne, hconnG⟩
    have hm : ∀ u v : V, H.adjacency u v = (Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)).card :=
      fun u v => (hcard u v).symm
    exact (hcore V E G H hm f).mp (@h V E instFV instDV _ _ G f)
  · intro h V E instFV instDV instFE instDE G f
    let m : V → V → ℕ := fun u v => (Finset.univ.filter fun e : E =>
      (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)).card
    have hsym : ∀ u v : V, m u v = m v u := by
      intro u v
      exact congrArg Finset.card (by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.comm)
    have hdiag : ∀ u : V, m u u = 0 := by
      intro u
      change (Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = u)).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact G.loopless e (ha.trans hb.symm)
      · exact G.loopless e (ha.trans hb.symm)
    have hconn : ∀ u v : V, Relation.ReflTransGen (fun x y => m x y ≠ 0) u v := by
      intro u v
      have hc := G.connected u v
      induction hc with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨e, he⟩ := hstep
        exact Relation.ReflTransGen.tail ih
          (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩))
    let H : Audit.A3560s2.PaperGraph V := ⟨m, hsym, hdiag⟩
    exact (hcore V E G H (fun _ _ => rfl) f).mpr (@h V instFV instDV H G.nonempty hconn f)

end Sub.S3560s2
