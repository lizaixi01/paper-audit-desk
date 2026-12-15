import Mathlib
import Audit.A3276
import Audit.A3276s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s1

theorem aux_rem_iff {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (v : α) :
    v ∈ Audit.A3276.rem G S ↔ ¬ Audit.A3276s1.ClosedNbhd G S v := by
  unfold Audit.A3276.rem Audit.A3276s1.ClosedNbhd
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Audit.A3276.mem_nbh]

theorem aux_isolating_univ {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (F : Set Audit.A3276s1.GraphObj) :
    Audit.A3276s1.IsIsolating G F Finset.univ := by
  unfold Audit.A3276s1.IsIsolating
  rintro ⟨m, H, -, hm0, f, -, hf, -⟩
  exact hf ⟨0, Nat.pos_of_ne_zero hm0⟩ (Or.inl (Finset.mem_univ _))

theorem aux_b_to_a {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (F : Set Audit.A3276s1.GraphObj) (S : Finset α) :
    Audit.A3276s1.IsIsolating G F S ↔
      Audit.A3276.IsolSetF G
        {H : Audit.A3276.GraphTy | (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F} S := by
  constructor
  · intro hB
    unfold Audit.A3276.IsolSetF at *
    intro H hH hocc
    obtain ⟨f, hfmem, hfinj, hfadj⟩ := hocc
    exact hB ⟨H.1 + 1, H.2, hH, by omega, f, hfinj,
      fun i => (aux_rem_iff G S (f i)).mp (hfmem i), hfadj⟩
  · intro hA
    unfold Audit.A3276s1.IsIsolating at *
    unfold Audit.A3276.IsolSetF at hA
    rintro ⟨m, Hb, hmem, hm0, f, hfinj, hfnot, hfadj⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    exact hA ⟨k, Hb⟩ hmem ⟨f,
      fun i => (aux_rem_iff G S (f i)).mpr (hfnot i), hfinj, hfadj⟩

theorem aux_a_to_b {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (Fam : Set Audit.A3276.GraphTy) (S : Finset α) :
    Audit.A3276s1.IsIsolating G
        {obj : Audit.A3276s1.GraphObj | ∃ H : Audit.A3276.GraphTy,
          H ∈ Fam ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)} S ↔
      Audit.A3276.IsolSetF G Fam S := by
  constructor
  · intro hB
    unfold Audit.A3276.IsolSetF at *
    intro H hH hocc
    obtain ⟨f, hfmem, hfinj, hfadj⟩ := hocc
    exact hB ⟨H.1 + 1, H.2, ⟨H, hH, rfl⟩, by omega, f, hfinj,
      fun i => (aux_rem_iff G S (f i)).mp (hfmem i), hfadj⟩
  · intro hA
    unfold Audit.A3276s1.IsIsolating at *
    unfold Audit.A3276.IsolSetF at hA
    rintro ⟨m, Hb, hmem, -, f, hfinj, hfnot, hfadj⟩
    obtain ⟨H, hH, hobj⟩ := hmem
    have hm : m = H.1 + 1 := congrArg Sigma.fst hobj
    subst hm
    have hHb : Hb = H.2 := eq_of_heq (Sigma.mk.inj_iff.mp hobj).2
    subst hHb
    exact hA H hH ⟨f, fun i => (aux_rem_iff G S (f i)).mpr (hfnot i), hfinj, hfadj⟩

theorem aux_iota_spec {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (Fam : Set Audit.A3276.GraphTy) :
    ∃ S : Finset α, Audit.A3276.IsolSetF G Fam S ∧
      S.card = Audit.A3276.iotaF G Fam := by
  classical
  obtain ⟨S, hcard, hisol⟩ := Nat.find_spec (Audit.A3276.exists_isolF G Fam)
  exact ⟨S, hisol, hcard⟩

theorem aux_iota_le {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (Fam : Set Audit.A3276.GraphTy) (k : Nat)
    (h : ∃ S : Finset α, Audit.A3276.IsolSetF G Fam S ∧ S.card = k) :
    Audit.A3276.iotaF G Fam ≤ k := by
  classical
  obtain ⟨S, hisol, hcard⟩ := h
  exact Nat.find_min' _ ⟨S, hcard, hisol⟩

theorem aux_iso_spec {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (F : Set Audit.A3276s1.GraphObj) :
    ∃ S : Finset α, Audit.A3276s1.IsIsolating G F S ∧
      S.card = Audit.A3276s1.IsolationNumber G F := by
  have hne : {k : Nat | ∃ S : Finset α,
      Audit.A3276s1.IsIsolating G F S ∧ S.card = k}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, aux_isolating_univ G F, rfl⟩
  obtain ⟨S, hisol, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hisol, hcard⟩

theorem aux_iso_le {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (F : Set Audit.A3276s1.GraphObj) (k : Nat)
    (h : ∃ S : Finset α, Audit.A3276s1.IsIsolating G F S ∧ S.card = k) :
    Audit.A3276s1.IsolationNumber G F ≤ k := by
  obtain ⟨S, hisol, hcard⟩ := h
  exact Nat.sInf_le ⟨S, hisol, hcard⟩

theorem solution : Audit.A3276.claim_1 ↔ Audit.A3276s1.claim_1 := by
  constructor
  · intro hA
    unfold Audit.A3276.claim_1 at hA
    intro n α instF instD _ G F F' hsub
    have hsubA : {H : Audit.A3276.GraphTy |
        (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F'} ⊆
        {H : Audit.A3276.GraphTy |
        (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F} := fun H hH => hsub hH
    have hleA := hA α G _ _ hsubA
    have step1 : Audit.A3276s1.IsolationNumber G F' ≤
        Audit.A3276.iotaF G {H : Audit.A3276.GraphTy |
          (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F'} := by
      obtain ⟨S, hisolA, hcard⟩ := aux_iota_spec G
        {H : Audit.A3276.GraphTy |
          (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F'}
      have hisolB : Audit.A3276s1.IsIsolating G F' S :=
        (aux_b_to_a G F' S).mpr hisolA
      exact aux_iso_le G F' _ ⟨S, hisolB, hcard⟩
    have step2 : Audit.A3276.iotaF G {H : Audit.A3276.GraphTy |
        (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F} ≤
        Audit.A3276s1.IsolationNumber G F := by
      obtain ⟨S, hisolB, hcard⟩ := aux_iso_spec G F
      have hisolA : Audit.A3276.IsolSetF G {H : Audit.A3276.GraphTy |
          (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj) ∈ F} S :=
        (aux_b_to_a G F S).mp hisolB
      exact aux_iota_le G _ _ ⟨S, hisolA, hcard⟩
    exact le_trans step1 (le_trans hleA step2)
  · intro hB
    unfold Audit.A3276s1.claim_1 at hB
    intro α instF instD G Fam Fam' hsub
    have hsubB : {obj : Audit.A3276s1.GraphObj | ∃ H : Audit.A3276.GraphTy,
        H ∈ Fam' ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)} ⊆
        {obj : Audit.A3276s1.GraphObj | ∃ H : Audit.A3276.GraphTy,
        H ∈ Fam ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)} := by
      rintro obj ⟨H, hH, rfl⟩
      exact ⟨H, hsub hH, rfl⟩
    have hleB := hB (Fintype.card α) α rfl G _ _ hsubB
    have step1 : Audit.A3276.iotaF G Fam' ≤
        Audit.A3276s1.IsolationNumber G {obj : Audit.A3276s1.GraphObj |
          ∃ H : Audit.A3276.GraphTy,
          H ∈ Fam' ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)} := by
      obtain ⟨S, hisolB, hcard⟩ := aux_iso_spec G
        {obj : Audit.A3276s1.GraphObj | ∃ H : Audit.A3276.GraphTy,
          H ∈ Fam' ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)}
      have hisolA : Audit.A3276.IsolSetF G Fam' S :=
        (aux_a_to_b G Fam' S).mp hisolB
      exact aux_iota_le G Fam' _ ⟨S, hisolA, hcard⟩
    have step2 : Audit.A3276s1.IsolationNumber G {obj : Audit.A3276s1.GraphObj |
        ∃ H : Audit.A3276.GraphTy,
        H ∈ Fam ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)} ≤
        Audit.A3276.iotaF G Fam := by
      obtain ⟨S, hisolA, hcard⟩ := aux_iota_spec G Fam
      have hisolB : Audit.A3276s1.IsIsolating G {obj : Audit.A3276s1.GraphObj |
          ∃ H : Audit.A3276.GraphTy,
          H ∈ Fam ∧ obj = (⟨H.1 + 1, H.2⟩ : Audit.A3276s1.GraphObj)} S :=
        (aux_a_to_b G Fam S).mpr hisolA
      exact aux_iso_le G _ _ ⟨S, hisolB, hcard⟩
    exact le_trans step1 (le_trans hleB step2)

end Sub.S3276s1
