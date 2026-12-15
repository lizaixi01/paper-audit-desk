import Mathlib
import Audit.A3276
import Audit.A3276s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s3

theorem solution : Audit.A3276.claim_3 ↔ Audit.A3276s3.claim_1 := by
  classical
  have key : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)),
      Audit.A3276.IsolSetK G k S ↔ Audit.A3276s3.IsIsolatingK k G S := by
    intro n G k S
    have hadj : ∀ a b : Fin n, (¬ G.Adj a b) ↔ (¬ G.Adj b a) :=
      fun a b => not_congr (SimpleGraph.adj_comm G a b)
    have hrem : ∀ v : Fin n, v ∈ Audit.A3276.rem G S ↔
        v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u := by
      intro v
      simp [Audit.A3276.rem, Audit.A3276.mem_nbh]
    have hnbIn : ∀ (T : Finset (Fin n)) (v u : Fin n),
        u ∈ Audit.A3276.nbIn G T v ↔ u ∈ T ∧ G.Adj v u := by
      intro T v u
      simp only [Audit.A3276.nbIn, Finset.mem_filter]
    have hset : ∀ v : Fin n,
        {w : Fin n | G.Adj v w ∧ w ∉ S ∧ (∀ u ∈ S, ¬ G.Adj u w)} =
          ↑(Audit.A3276.nbIn G (Audit.A3276.rem G S) v) := by
      intro v
      ext w
      simp only [Set.mem_setOf_eq, Finset.mem_coe, hnbIn, hrem]
      constructor
      · rintro ⟨hvw, hwS, hw⟩
        refine ⟨⟨hwS, ?_⟩, hvw⟩
        intro u hu
        exact (hadj w u).mpr (hw u hu)
      · rintro ⟨⟨hwS, hw⟩, hvw⟩
        refine ⟨hvw, hwS, ?_⟩
        intro u hu
        exact (hadj u w).mpr (hw u hu)
    constructor
    · intro h v hvS hvAdj
      have hvrem : v ∈ Audit.A3276.rem G S := by
        rw [hrem]
        refine ⟨hvS, ?_⟩
        intro u hu
        exact (hadj v u).mpr (hvAdj u hu)
      have hle := h v hvrem
      rw [hset v]
      simpa using hle
    · intro h v hvrem
      rw [hrem] at hvrem
      have hle := h v hvrem.1 (fun u hu => (hadj u v).mpr (hvrem.2 u hu))
      have hcard : (Audit.A3276.nbIn G (Audit.A3276.rem G S) v).card ≤ k := by
        simpa [hset v] using hle
      exact hcard
  have eq_min : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ),
      Audit.A3276.iotak G k = Audit.A3276s3.iotaK k G := by
    intro n G k
    unfold Audit.A3276s3.iotaK
    have hiot : Audit.A3276.iotak G k =
        Nat.find (Audit.A3276.exists_isolK G k) := rfl
    have hspec := Nat.find_spec (Audit.A3276.exists_isolK G k)
    rcases hspec with ⟨S0, hcard0, hisol0⟩
    have hmem : Audit.A3276.iotak G k ∈
        {m : ℕ | ∃ S : Finset (Fin n), Audit.A3276s3.IsIsolatingK k G S ∧ S.card = m} := by
      refine ⟨S0, (key G k S0).mp hisol0, ?_⟩
      rw [hiot]
      exact hcard0
    have hnonempty :
        {m : ℕ | ∃ S : Finset (Fin n), Audit.A3276s3.IsIsolatingK k G S ∧ S.card = m}.Nonempty :=
      ⟨_, hmem⟩
    have hle1 : Audit.A3276.iotak G k ≤
        sInf {m : ℕ | ∃ S : Finset (Fin n), Audit.A3276s3.IsIsolatingK k G S ∧ S.card = m} := by
      rw [hiot]
      apply Nat.find_min'
      rcases Nat.sInf_mem hnonempty with ⟨S1, hisol1, hcard1⟩
      exact ⟨S1, hcard1, (key G k S1).mpr hisol1⟩
    have hle2 :
        sInf {m : ℕ | ∃ S : Finset (Fin n), Audit.A3276s3.IsIsolatingK k G S ∧ S.card = m} ≤
          Audit.A3276.iotak G k :=
      Nat.sInf_le hmem
    exact le_antisymm hle1 hle2
  constructor
  · intro h n k hn hk
    rcases h n k hn hk with ⟨h1, h2⟩
    have htop : (⊤ᶜ : SimpleGraph (Fin n)) = ⊥ := by
      ext v w
      simp
    constructor
    · rw [← eq_min (⊤ᶜ : SimpleGraph (Fin n)) k, htop]
      exact h2
    · rw [← eq_min (⊤ : SimpleGraph (Fin n)) k]
      exact h1
  · intro h n k hn hk
    rcases h n k hn hk with ⟨h1, h2⟩
    have htop : (⊤ᶜ : SimpleGraph (Fin n)) = ⊥ := by
      ext v w
      simp
    constructor
    · rw [eq_min (⊤ : SimpleGraph (Fin n)) k]
      exact h2
    · rw [eq_min (⊥ : SimpleGraph (Fin n)) k, ← htop]
      exact h1

end Sub.S3276s3
