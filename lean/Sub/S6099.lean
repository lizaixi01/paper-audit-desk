import Audit.A4030
import Audit.A4030s83

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6099

private lemma distRS_le_card_sub {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) {k : ℕ} (hk : k ≤ D.card) (u : ↥D → F) :
    Audit.A4030.distRS D k u ≤ D.card - k := by
  obtain ⟨S, hSD, hSk⟩ := Finset.exists_subset_card_eq hk
  let v : Polynomial F := Lagrange.interpolate S id (Audit.A4030.extRS D u)
  have hv : v.degree < (k : WithBot ℕ) := by
    rw [← hSk]
    exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  refine (Audit.A4030.distLeRS D u hv).trans ?_
  have hsub : D.filter (fun x =>
      Audit.A4030.extRS D u x ≠ Audit.A4030.extRS D (Audit.A4030.evalRS D v) x) ⊆ D \ S := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    refine ⟨hx.1, fun hxS => hx.2 ?_⟩
    rw [Audit.A4030.extEvalRS v hx.1]
    exact (Lagrange.eval_interpolate_at_node (Audit.A4030.extRS D u) (Set.injOn_id _) hxS).symm
  calc
    Audit.A4030.hamRS D u (Audit.A4030.evalRS D v)
        ≤ (D \ S).card := Finset.card_le_card hsub
    _ = D.card - S.card := Finset.card_sdiff_of_subset hSD
    _ = D.card - k := by rw [hSk]

private lemma degree_lt_iff_natDegree_lt {F : Type} [Semiring F] {f : Polynomial F} {k : ℕ}
    (hk : 1 ≤ k) : f.degree < (k : WithBot ℕ) ↔ f.natDegree < k := by
  by_cases hf : f = 0
  · subst hf
    simp [show (0 : ℕ) < k by omega]
  · exact (Polynomial.natDegree_lt_iff_degree_lt hf).symm

private lemma hamRS_eval_eq {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) (u : ↥D → F) (f : Polynomial F) :
    Audit.A4030.hamRS D u (Audit.A4030.evalRS D f) =
      (D.filter (fun x => f.eval x ≠ Audit.A4030.extRS D u x)).card := by
  unfold Audit.A4030.hamRS
  congr 1
  refine Finset.filter_congr fun x hx => ?_
  rw [Audit.A4030.extEvalRS f hx, ne_comm]

private lemma deepRS_iff_forall {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ D.card) (u : ↥D → F) :
    Audit.A4030.deepRS D k u ↔
      ∀ f : Polynomial F, f.natDegree < k →
        D.card - k ≤ (D.filter (fun x => f.eval x ≠ Audit.A4030.extRS D u x)).card := by
  constructor
  · intro hd f hf
    have hfd : f.degree < (k : WithBot ℕ) := (degree_lt_iff_natDegree_lt hk).mpr hf
    rw [← hamRS_eval_eq D u f]
    unfold Audit.A4030.deepRS at hd
    rw [← hd]
    exact Audit.A4030.distLeRS D u hfd
  · intro h
    unfold Audit.A4030.deepRS
    apply le_antisymm (distRS_le_card_sub D hkn u)
    obtain ⟨v, hv, hm⟩ := Audit.A4030.nearestRS D k u
    have hvn : v.natDegree < k := (degree_lt_iff_natDegree_lt hk).mp hv
    rw [← hm, hamRS_eval_eq]
    exact h v hvn

private lemma polyRS_deg_iff_exists {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) {k : ℕ} (hk : 1 ≤ k) (hkn : k < D.card) (u : ↥D → F) :
    (Audit.A4030.polyRS D u).degree = (k : WithBot ℕ) ↔
      ∃ f : Polynomial F, f.natDegree = k ∧ ∀ x ∈ D, f.eval x = Audit.A4030.extRS D u x := by
  constructor
  · intro hd
    refine ⟨Audit.A4030.polyRS D u, Polynomial.natDegree_eq_of_degree_eq_some hd, ?_⟩
    intro x hx
    have he := congrFun (Audit.A4030.evalPolyRS D u) ⟨x, hx⟩
    simpa [Audit.A4030.evalRS, Audit.A4030.extRS, hx] using he
  · rintro ⟨f, hdeg, heval⟩
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hfd : f.degree = (k : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hfne, hdeg]
    have hlt : f.degree < (D.card : WithBot ℕ) := by
      rw [hfd]
      exact_mod_cast hkn
    have heq : Audit.A4030.evalRS D f = u := by
      funext x
      have hx := heval x.1 x.2
      simpa [Audit.A4030.evalRS, Audit.A4030.extRS, x.2] using hx
    have hpoly : Audit.A4030.polyRS D u = f := by
      rw [← heq]
      exact Audit.A4030.polyEvalRS hlt
    rw [hpoly, hfd]

private lemma card_nzS {F : Type} [Field F] [DecidableEq F] [Fintype F] :
    (Audit.A4030.nzS F).card = Fintype.card F - 1 := by
  simp [Audit.A4030.nzS, Audit.A4030.fullS]

private lemma map_nzS {F₁ F₂ : Type} [Field F₁] [DecidableEq F₁] [Fintype F₁]
    [Field F₂] [DecidableEq F₂] [Fintype F₂] (e : F₁ ≃+* F₂) :
    ∀ x : F₁, e x ∈ Audit.A4030.nzS F₂ ↔ x ∈ Audit.A4030.nzS F₁ := by
  intro x
  simp [Audit.A4030.nzS, Audit.A4030.fullS, map_eq_zero_iff e e.injective]

theorem solution : Audit.A4030.claim_83 ↔ Audit.A4030s83.claim_1 := by
  constructor
  · intro h p instP k
    dsimp only
    intro hk hkn u
    have hcardD : (Audit.A4030.nzS (ZMod p)).card = p - 1 := by
      rw [card_nzS, ZMod.card]
    have hkp : k < p - 1 := by
      have h' : k < (Audit.A4030.nzS (ZMod p)).card := hkn
      omega
    let u' : ↥(Audit.A4030.nzS (ZMod p)) → ZMod p := fun x => u x.1
    have hres := h (ZMod p) p (ZMod.card p) k hk hkp u'
    have hdeep := deepRS_iff_forall (Audit.A4030.nzS (ZMod p)) hk hkn.le u'
    have hpoly := polyRS_deg_iff_exists (Audit.A4030.nzS (ZMod p)) hk hkn u'
    have hcongr1 :
        (∀ f : Polynomial (ZMod p), f.natDegree < k →
          (Finset.univ.erase (0 : ZMod p)).card - k ≤
            ((Finset.univ.erase (0 : ZMod p)).filter (fun x => f.eval x ≠ u x)).card) ↔
        (∀ f : Polynomial (ZMod p), f.natDegree < k →
          (Audit.A4030.nzS (ZMod p)).card - k ≤
            ((Audit.A4030.nzS (ZMod p)).filter (fun x =>
              f.eval x ≠ Audit.A4030.extRS (Audit.A4030.nzS (ZMod p)) u' x)).card) := by
      have hfilt : ∀ f : Polynomial (ZMod p),
          (Finset.univ.erase (0 : ZMod p)).filter (fun x => f.eval x ≠ u x) =
          (Audit.A4030.nzS (ZMod p)).filter (fun x =>
            f.eval x ≠ Audit.A4030.extRS (Audit.A4030.nzS (ZMod p)) u' x) := by
        intro f
        refine Finset.filter_congr fun x hx => ?_
        have hx' : x ∈ Audit.A4030.nzS (ZMod p) := hx
        simp [Audit.A4030.extRS, hx', u']
      constructor <;> intro hh f hf
      · rw [← hfilt f]; exact hh f hf
      · rw [hfilt f]; exact hh f hf
    have hcongr2 :
        (∃ f : Polynomial (ZMod p), f.natDegree = k ∧
          ∀ x ∈ (Finset.univ.erase (0 : ZMod p)), f.eval x = u x) ↔
        (∃ f : Polynomial (ZMod p), f.natDegree = k ∧
          ∀ x ∈ Audit.A4030.nzS (ZMod p),
            f.eval x = Audit.A4030.extRS (Audit.A4030.nzS (ZMod p)) u' x) := by
      constructor <;> rintro ⟨f, hdeg, hf⟩ <;> refine ⟨f, hdeg, fun x hx => ?_⟩
      · have hx' : x ∈ Audit.A4030.nzS (ZMod p) := hx
        simpa [Audit.A4030.extRS, hx', u'] using hf x hx
      · have hx' : x ∈ Audit.A4030.nzS (ZMod p) := hx
        simpa [Audit.A4030.extRS, hx', u'] using hf x hx'
    exact hcongr1.trans (hdeep.symm.trans (hres.trans (hpoly.trans hcongr2.symm)))
  · intro h F instF instDec instFin p instChar hcard k hk hkp u
    have hp_pos : 0 < p := by
      rw [← hcard]
      exact Fintype.card_pos
    have hp : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right (by omega)
    let _instFact : Fact p.Prime := ⟨hp⟩
    let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, by rw [ZMod.card, hcard]⟩
    let e : ZMod p ≃+* F := RingEquiv.ofBijective φ hbij
    let DZ : Finset (ZMod p) := Finset.univ.erase 0
    let DF : Finset F := Audit.A4030.nzS F
    have hcardZ : DZ.card = p - 1 := by simp [DZ, ZMod.card]
    have hcardF : DF.card = p - 1 := by rw [card_nzS, hcard]
    have hkZ : k < DZ.card := by omega
    have hkF : k < DF.card := by omega
    let uZ : ZMod p → ZMod p := fun x => e.symm (Audit.A4030.extRS DF u (e x))
    have hres := h p k
    dsimp only at hres
    have hres' := hres hk hkZ uZ
    have hdeep := deepRS_iff_forall DF hk hkF.le u
    have hpoly := polyRS_deg_iff_exists DF hk hkF u
    have hcongr1 :
        (∀ f : Polynomial F, f.natDegree < k →
          DF.card - k ≤ (DF.filter (fun x => f.eval x ≠ Audit.A4030.extRS DF u x)).card) ↔
        (∀ g : Polynomial (ZMod p), g.natDegree < k →
          DZ.card - k ≤ (DZ.filter (fun x => g.eval x ≠ uZ x)).card) := by
      have hcard_eq : ∀ g : Polynomial (ZMod p),
          (DF.filter (fun x => (g.map e.toRingHom).eval x ≠ Audit.A4030.extRS DF u x)).card =
          (DZ.filter (fun x => g.eval x ≠ uZ x)).card := by
        intro g
        refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨?_, ?_⟩
          · have hxZ := (map_nzS e (e.symm x)).mp (by simpa [e.apply_symm_apply] using hx.1)
            simpa [DZ, Audit.A4030.nzS, Audit.A4030.fullS] using hxZ
          · intro heq
            apply hx.2
            have heval : (g.map e.toRingHom).eval (e (e.symm x)) = e (g.eval (e.symm x)) :=
              Polynomial.eval_map_apply e.toRingHom (e.symm x)
            rw [e.apply_symm_apply] at heval
            rw [heval, heq]
            simp [uZ, e.apply_symm_apply]
        · intro x₁ _ x₂ _ hxx
          exact e.symm.injective hxx
        · intro y hy
          rw [Finset.mem_filter] at hy
          refine ⟨e y, ?_, e.symm_apply_apply y⟩
          rw [Finset.mem_filter]
          refine ⟨(map_nzS e y).mpr (by simpa [DZ, Audit.A4030.nzS, Audit.A4030.fullS] using hy.1), ?_⟩
          intro heq
          apply hy.2
          have heval : (g.map e.toRingHom).eval (e y) = e (g.eval y) :=
            Polynomial.eval_map_apply e.toRingHom y
          rw [heval] at heq
          exact e.injective (by simpa [uZ, e.apply_symm_apply] using heq)
      constructor
      · intro hh g hg
        rw [hcardZ, ← hcardF, ← hcard_eq g]
        exact hh (g.map e.toRingHom) ((Polynomial.natDegree_map_eq_of_injective e.injective g).trans_lt hg)
      · intro hh f hf
        let g : Polynomial (ZMod p) := f.map e.symm.toRingHom
        have hfg : g.map e.toRingHom = f := by
          change (f.map e.symm.toRingHom).map e.toRingHom = f
          rw [Polynomial.map_map]
          have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id F := by
            ext x
            exact e.apply_symm_apply x
          rw [hcomp, Polynomial.map_id]
        have hg : g.natDegree < k :=
          (Polynomial.natDegree_map_eq_of_injective e.symm.injective f).trans_lt hf
        rw [hcardF, ← hcardZ, ← hfg, hcard_eq g]
        exact hh g hg
    have hcongr2 :
        (∃ g : Polynomial (ZMod p), g.natDegree = k ∧ ∀ x ∈ DZ, g.eval x = uZ x) ↔
        (∃ f : Polynomial F, f.natDegree = k ∧ ∀ x ∈ DF, f.eval x = Audit.A4030.extRS DF u x) := by
      constructor
      · rintro ⟨g, hdeg, hg⟩
        refine ⟨g.map e.toRingHom,
          (Polynomial.natDegree_map_eq_of_injective e.injective g).trans hdeg, ?_⟩
        intro x hx
        have hy : e.symm x ∈ DZ := by
          have := (map_nzS e (e.symm x)).mp (by simpa [e.apply_symm_apply] using hx)
          simpa [DZ, Audit.A4030.nzS, Audit.A4030.fullS] using this
        have heval : (g.map e.toRingHom).eval (e (e.symm x)) = e (g.eval (e.symm x)) :=
          Polynomial.eval_map_apply e.toRingHom (e.symm x)
        rw [e.apply_symm_apply] at heval
        rw [heval, hg (e.symm x) hy]
        simp [uZ, e.apply_symm_apply]
      · rintro ⟨f, hdeg, hf⟩
        refine ⟨f.map e.symm.toRingHom,
          (Polynomial.natDegree_map_eq_of_injective e.symm.injective f).trans hdeg, ?_⟩
        intro y hy
        have hx : e y ∈ DF :=
          (map_nzS e y).mpr (by simpa [DZ, Audit.A4030.nzS, Audit.A4030.fullS] using hy)
        have heval : (f.map e.symm.toRingHom).eval (e.symm (e y)) = e.symm (f.eval (e y)) :=
          Polynomial.eval_map_apply e.symm.toRingHom (e y)
        rw [e.symm_apply_apply] at heval
        rw [heval, hf (e y) hx]
    exact hdeep.trans (hcongr1.trans (hres'.trans (hcongr2.trans hpoly.symm)))

end Sub.S6099
