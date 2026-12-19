import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7536

open SimpleGraph

noncomputable def paMatching {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : Prop := by
  classical
  exact (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ v : V, (M.filter (fun e => v ∈ e)).card ≤ 1)

noncomputable def paSat {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion (fun e => e.toFinset)

noncomputable def paPerfectOn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (M : Finset (Sym2 V)) : Prop :=
  paMatching G M ∧ paSat M = S

noncomputable def paPerfectCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun M : Finset (Sym2 V) => paPerfectOn G S M)).card

noncomputable def paMax {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : Prop :=
  paMatching G M ∧
    ∀ M' : Finset (Sym2 V), paMatching G M' → M'.card ≤ M.card

noncomputable def paMaxCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun M : Finset (Sym2 V) => paMax G M)).card

noncomputable def paFactorCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ v : V, ∃ M : Finset (Sym2 V), paPerfectOn G (Finset.univ.erase v) M

lemma paMatching_not_isDiag {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : paMatching G M) {e : Sym2 V} (he : e ∈ M) :
    ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (hM.1 e he)

lemma paMatching_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : paMatching G M) {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) (hne : e₁ ≠ e₂) :
    Disjoint e₁.toFinset e₂.toFinset := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hv₁' : v ∈ e₁ := (Sym2.mem_toFinset).1 hv₁
  have hv₂' : v ∈ e₂ := (Sym2.mem_toFinset).1 hv₂
  have hmem₁ : e₁ ∈ M.filter (fun e => v ∈ e) := by simp [h₁, hv₁']
  have hmem₂ : e₂ ∈ M.filter (fun e => v ∈ e) := by simp [h₂, hv₂']
  have hgt : 1 < (M.filter (fun e => v ∈ e)).card :=
    Finset.one_lt_card.2 ⟨e₁, hmem₁, e₂, hmem₂, hne⟩
  have hle := hM.2 v
  omega

lemma paSat_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : paMatching G M) :
    (paSat M).card = 2 * M.card := by
  unfold paSat
  rw [Finset.card_biUnion]
  · calc
      ∑ e ∈ M, e.toFinset.card = ∑ e ∈ M, 2 := by
        refine Finset.sum_congr rfl ?_
        intro e he
        exact Sym2.card_toFinset_of_not_isDiag e (paMatching_not_isDiag hM he)
      _ = 2 * M.card := by simp [mul_comm]
  · intro e₁ h₁ e₂ h₂ hne
    exact paMatching_disjoint hM h₁ h₂ hne

lemma paPerfectOn_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}
    (h : paPerfectOn G S M) : 2 * M.card = S.card := by
  have hc := paSat_card h.1
  rw [h.2] at hc
  exact hc.symm

lemma paMatching_two_mul_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : paMatching G M) :
    2 * M.card ≤ Fintype.card V := by
  have hle : (paSat M).card ≤ Fintype.card V := by
    have hsub : paSat M ⊆ Finset.univ := Finset.subset_univ _
    simpa using Finset.card_le_card hsub
  have hc := paSat_card hM
  omega

lemma paMax_of_perfect {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {M : Finset (Sym2 V)}
    (hG : paFactorCritical G) (hP : paPerfectOn G (Finset.univ.erase v) M) :
    paMax G M := by
  refine ⟨hP.1, ?_⟩
  intro M' hM'
  have h1 : 2 * M'.card ≤ Fintype.card V := paMatching_two_mul_card_le hM'
  have h2 : 2 * M.card = Fintype.card V - 1 := by
    have h := paPerfectOn_card hP
    have hc : (Finset.univ.erase v : Finset V).card = Fintype.card V - 1 := by simp
    rw [hc] at h
    exact h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  omega

lemma paMax_exists_omitted {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hG : paFactorCritical G) (hM : paMax G M) :
    ∃ v : V, paPerfectOn G (Finset.univ.erase v) M := by
  rcases hG.1 with ⟨v0⟩
  obtain ⟨P, hP⟩ := hG.2 v0
  have hPM : P.card ≤ M.card := hM.2 P hP.1
  have hMcard_le : M.card ≤ P.card := by
    have h1 : 2 * M.card ≤ Fintype.card V := paMatching_two_mul_card_le hM.1
    have h2 : 2 * P.card = Fintype.card V - 1 := by
      have h := paPerfectOn_card hP
      have hc : (Finset.univ.erase v0 : Finset V).card = Fintype.card V - 1 := by simp
      rw [hc] at h
      exact h
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v0⟩
    omega
  have hcard : M.card = P.card := le_antisymm hMcard_le hPM
  have hsatcard : (paSat M).card = Fintype.card V - 1 := by
    rw [paSat_card hM.1]
    have h := paPerfectOn_card hP
    have hc : (Finset.univ.erase v0 : Finset V).card = Fintype.card V - 1 := by simp
    rw [hc] at h
    omega
  have hcompcard : (Finset.univ \ paSat M).card = 1 := by
    have hsub : paSat M ⊆ Finset.univ := Finset.subset_univ _
    have hcarduniv : (Finset.univ : Finset V).card = Fintype.card V := by simp
    rw [Finset.card_sdiff_of_subset hsub, hcarduniv, hsatcard]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v0⟩
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcompcard
  refine ⟨v, hM.1, ?_⟩
  have hvnot : v ∉ paSat M := by
    have : v ∈ Finset.univ \ paSat M := by rw [hv]; simp
    exact (Finset.mem_sdiff.1 this).2
  ext x
  constructor
  · intro hx
    have hxne : x ≠ v := by
      intro hxv
      exact hvnot (hxv ▸ hx)
    exact Finset.mem_erase.2 ⟨hxne, Finset.mem_univ x⟩
  · intro hx
    have hxne : x ≠ v := (Finset.mem_erase.1 hx).1
    by_contra hxnot
    have hxcomp : x ∈ Finset.univ \ paSat M :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxnot⟩
    rw [hv] at hxcomp
    exact hxne (Finset.mem_singleton.1 hxcomp)

lemma paPerfectOn_omitted_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} {v w : V}
    (hv : paPerfectOn G (Finset.univ.erase v) M)
    (hw : paPerfectOn G (Finset.univ.erase w) M) : v = w := by
  have h : Finset.univ.erase v = Finset.univ.erase w := by rw [← hv.2, ← hw.2]
  by_contra hne
  have hvmem : v ∈ Finset.univ.erase w := by
    rw [Finset.mem_erase]
    exact ⟨hne, Finset.mem_univ v⟩
  have hvmem' : v ∈ Finset.univ.erase v := by rwa [← h] at hvmem
  exact (Finset.mem_erase.1 hvmem').1 rfl

noncomputable def paOmitted {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : paFactorCritical G) (M : Finset (Sym2 V)) : V := by
  classical
  exact if h : paMax G M then Classical.choose (paMax_exists_omitted hG h)
    else Classical.choice hG.1

lemma paOmitted_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : paFactorCritical G) {M : Finset (Sym2 V)}
    (hM : paMax G M) :
    paPerfectOn G (Finset.univ.erase (paOmitted hG M)) M := by
  unfold paOmitted
  rw [dif_pos hM]
  exact Classical.choose_spec (paMax_exists_omitted hG hM)

lemma paMaxCount_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : paFactorCritical G) :
    paMaxCount G = ∑ v : V, paPerfectCount G (Finset.univ.erase v) := by
  classical
  have hstep : paMaxCount G =
      ∑ v ∈ (Finset.univ : Finset V),
        ((Finset.univ.filter (fun M : Finset (Sym2 V) => paMax G M)).filter
          (fun M => paOmitted hG M = v)).card := by
    unfold paMaxCount
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := paOmitted hG)]
    intro M hM
    exact Finset.mem_univ _
  rw [hstep]
  refine Finset.sum_congr rfl ?_
  intro v hv
  unfold paPerfectCount
  congr 1
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmax, hom⟩
    have hspec := paOmitted_spec hG hmax
    rwa [hom] at hspec
  · intro hperf
    have hmax := paMax_of_perfect hG hperf
    exact ⟨hmax, paPerfectOn_omitted_unique (paOmitted_spec hG hmax) hperf⟩

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    paFactorCritical G →
      paMaxCount G = ∑ v : Fin n, paPerfectCount G (Finset.univ.erase v)

theorem prove_claim_1 : claim_1 := by
  intro n G hG
  exact paMaxCount_eq_sum hG

end Audit.A7536
