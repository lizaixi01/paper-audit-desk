import Mathlib
import Audit.A2924
import Audit.A2924s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s11

open Filter Asymptotics Finset Audit.A2924s11

private lemma uniform_bound (P : ℕ → ℝ → Prop)
    (mono : ∀ n a b, a ≤ b → P n b → P n a) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, P n (δ * n)) ↔
    (∀ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ => (n : ℝ)) → ∀ᶠ n in atTop, P n (f n)) := by
  classical
  constructor
  · rintro ⟨δ, hδ, N, hN⟩ f hf
    filter_upwards [eventually_ge_atTop N, hf.bound hδ] with n hn hb
    apply mono n _ _ _ (hN n hn)
    simp only [Real.norm_eq_abs, Nat.abs_cast] at hb
    exact (le_abs_self _).trans hb
  · intro h
    by_contra bad
    push_neg at bad
    have witness (k : ℕ) : ∃ n ≥ k, ¬ P n (1 / ((k:ℝ)+1) * n) := by
      exact bad _ (by positivity) k
    choose N ge broken using witness
    let f : ℕ → ℝ := fun n => if t : ∃ k, N k = n then
      1 / ((t.choose : ℝ) + 1) * n else 0
    have small : f =o[atTop] (fun n : ℕ => (n : ℝ)) := by
      apply Asymptotics.IsLittleO.of_bound
      intro c hc
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hc
      have far : ∀ᶠ n in atTop, ∀ i ∈ range K, N i < n :=
        (Finset.eventually_all _).mpr (fun i _ => eventually_gt_atTop _)
      filter_upwards [far] with n hn
      simp only [f, Real.norm_eq_abs, Nat.abs_cast]
      split
      · rename_i ht
        have hl : K ≤ ht.choose := by
          by_contra! low
          exact (hn _ (mem_range.mpr low)).ne ht.choose_spec
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hl 1 : (K:ℝ) + 1 ≤ (ht.choose:ℝ) + 1)).trans
          hK.le) (by positivity)
      · simp only [abs_zero]
        positivity
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h f small)
    have ok := hM (N M) (ge M)
    have t : ∃ k, N k = N M := ⟨M, rfl⟩
    simp only [f, dif_pos t] at ok
    have badAt := broken t.choose
    rw [t.choose_spec] at badAt
    exact badAt ok

private def goodFin (ε : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ f : Fin n × Fin n → Fin n, (∀ a, (univ.filter (fun x => f x = a)).card = n) →
    (∀ i a : Fin n, ((univ.filter (fun j : Fin n => f (i,j) = a)).card : ℝ) ≤ b ∧
      ((univ.filter (fun j : Fin n => f (j,i) = a)).card : ℝ) ≤ b) →
    ∃ T : Finset (Fin n × Fin n), Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) ∧ Set.InjOn f (T : Set (Fin n × Fin n)) ∧
      (1-ε) * n ≤ (T.card : ℝ)

private def goodNat (ε : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ S : Fin n → Fin n → ℕ,
    IsEquiNSquare n S →
    (∀ i : Fin n, ∀ k ∈ Icc 1 n,
      (((univ : Finset (Fin n)).filter (fun j : Fin n => S i j = k)).card : ℝ) ≤ b) →
    (∀ j : Fin n, ∀ k ∈ Icc 1 n,
      (((univ : Finset (Fin n)).filter (fun i : Fin n => S i j = k)).card : ℝ) ≤ b) →
    ∃ T : Finset (Fin n × Fin n), IsPartTransversal n S T ∧ (1-ε) * n ≤ (T.card : ℝ)

private lemma same_symbol {n : ℕ} (a b : Fin n) :
    a.val + 1 = b.val + 1 ↔ a = b := by
  constructor
  · exact fun h => Fin.ext (Nat.add_right_cancel h)
  · exact fun h => h ▸ rfl

private lemma in_alphabet {n : ℕ} (a : Fin n) : a.val + 1 ∈ Icc 1 n :=
  mem_Icc.mpr ⟨by omega, by omega⟩

private lemma alphabet_onto {n k : ℕ} (hk : k ∈ Icc 1 n) :
    ∃ a : Fin n, a.val + 1 = k := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hk
  exact ⟨⟨k - 1, by omega⟩, Nat.sub_add_cancel lo⟩

private lemma same_transversal {n : ℕ} {S : Fin n → Fin n → ℕ} {f : Fin n × Fin n → Fin n}
    (he : ∀ i j, (f (i,j)).val + 1 = S i j) (T : Finset (Fin n × Fin n)) :
    IsPartTransversal n S T ↔ Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) ∧ Set.InjOn f (T : Set (Fin n × Fin n)) := by
  have eq (x y : Fin n × Fin n) : S x.1 x.2 = S y.1 y.2 ↔ f x = f y := by
    rw [← he, ← he, same_symbol]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy e
      exact Classical.byContradiction (fun ne => (h x hx y hy ne).1 e)
    · intro x hx y hy e
      exact Classical.byContradiction (fun ne => (h x hx y hy ne).2.1 e)
    · intro x hx y hy e
      exact Classical.byContradiction (fun ne => (h x hx y hy ne).2.2 ((eq x y).mpr e))
  · rintro ⟨h1,h2,h3⟩ x hx y hy ne
    exact ⟨fun e => ne (h1 hx hy e), fun e => ne (h2 hx hy e),
      fun e => ne (h3 hx hy ((eq x y).mp e))⟩

private lemma convert_bound (ε : ℝ) (n : ℕ) (b : ℝ) :
    goodFin ε n b ↔ goodNat ε n b := by
  constructor
  · intro h S hs hr hc
    choose u hu using fun i j => alphabet_onto (hs.1 i j)
    let f : Fin n × Fin n → Fin n := fun x => u x.1 x.2
    have he : ∀ i j, (f (i,j)).val + 1 = S i j := hu
    have sym (i j a : Fin n) : S i j = a.val + 1 ↔ f (i,j) = a := by
      rw [← he, same_symbol]
    have counts (a : Fin n) : (univ.filter (fun x => f x = a)).card = n := by
      simpa only [sym] using hs.2 _ (in_alphabet a)
    have bounds (i a : Fin n) :
        ((univ.filter (fun j : Fin n => f (i,j) = a)).card : ℝ) ≤ b ∧
        ((univ.filter (fun j : Fin n => f (j,i) = a)).card : ℝ) ≤ b := by
      simpa only [sym] using And.intro (hr i _ (in_alphabet a)) (hc i _ (in_alphabet a))
    obtain ⟨T,h1,h2,h3,L⟩ := h f counts bounds
    exact ⟨T, (same_transversal he T).mpr ⟨h1,h2,h3⟩, L⟩
  · intro h f counts bounds
    let S := fun i j => (f (i,j)).val + 1
    have he : ∀ i j, (f (i,j)).val + 1 = S i j := fun _ _ => rfl
    have hs : IsEquiNSquare n S := by
      refine ⟨fun i j => in_alphabet (f (i,j)), ?_⟩
      intro k hk
      obtain ⟨a, rfl⟩ := alphabet_onto hk
      simpa only [S, same_symbol] using counts a
    have hr (i : Fin n) (k : ℕ) (hk : k ∈ Icc 1 n) :
        ((univ.filter (fun j : Fin n => S i j = k)).card : ℝ) ≤ b := by
      obtain ⟨a, rfl⟩ := alphabet_onto hk
      simpa only [S, same_symbol] using (bounds i a).1
    have hc (j : Fin n) (k : ℕ) (hk : k ∈ Icc 1 n) :
        ((univ.filter (fun i : Fin n => S i j = k)).card : ℝ) ≤ b := by
      obtain ⟨a, rfl⟩ := alphabet_onto hk
      simpa only [S, same_symbol] using (bounds j a).2
    obtain ⟨T,ht,L⟩ := h S hs hr hc
    obtain ⟨h1,h2,h3⟩ := (same_transversal he T).mp ht
    exact ⟨T,h1,h2,h3,L⟩

private lemma transport (ε : ℝ) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, goodFin ε n (δ*n)) ↔
    (∀ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ => (n : ℝ)) → ∀ᶠ n in atTop, goodNat ε n (f n)) := by
  have mono : ∀ n a b, a ≤ b → goodFin ε n b → goodFin ε n a := by
    intro n a b le h f count bounds
    exact h f count fun i j => ⟨(bounds i j).1.trans le, (bounds i j).2.trans le⟩
  rw [uniform_bound _ mono]
  constructor
  · intro h f hf
    exact (h f hf).mono fun n t => (convert_bound ε n _).mp t
  · intro h f hf
    exact (h f hf).mono fun n t => (convert_bound ε n _).mpr t

theorem solution : Audit.A2924.claim_11 ↔ Audit.A2924s11.claim_1 := by
  constructor
  · intro h ε he
    exact (transport ε).mp (h ε he)
  · intro h ε he
    exact (transport ε).mpr (h ε he)

end Sub.S2924s11
