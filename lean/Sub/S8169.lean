import Mathlib.Data.Fintype.Card
import Audit.A1851

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8169

open Audit.A1851

-- The even-indexed and odd-indexed path edges are each pairwise disjoint.
private lemma missed_parity {n t : ℕ} {C : Finset (Fin n)}
    {E : Fin (2*t+2) → Finset (Fin n)}
    (hc : C.card = t) (h : adjacentOnlyOnce E) (r : ℕ) (hr : r ≤ 1) :
    ∃ i : Fin (2*t+2), i.val % 2 = r ∧ ¬ meets (E i) C := by
  classical
  let f (j : Fin (t+1)) : Fin (2*t+2) := ⟨2*j.val+r,by omega⟩
  by_contra! hh
  have hex (j : Fin (t+1)) : ∃ x : C, x.val ∈ E (f j) := by
    obtain ⟨x,hx,hc'⟩ := hh (f j) (by simp only [f]; omega)
    exact ⟨⟨x,hc'⟩,hx⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i j he
    have ht := hg i
    rw [he] at ht
    rcases lt_trichotomy i.val j.val with hl | heq | hl
    · exact False.elim (h.2 (f i) (f j) (by simp only [f]; omega) _ ht (hg j))
    · exact Fin.ext heq
    · exact False.elim (h.2 (f j) (f i) (by simp only [f]; omega) _ (hg j) ht)
  have hb := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin,Fintype.card_coe,hc] at hb
  omega

theorem prove_claim_2 : Audit.A1851.claim_2 := by
  intro n t C p q E hc hpq _ _ h hall
  obtain ⟨a,ha,hu⟩ := missed_parity hc h 0 (by decide)
  obtain ⟨b,hb,hv⟩ := missed_parity hc h 1 (by decide)
  obtain ⟨hpa,hqa⟩ := (hall a).resolve_left hu
  obtain ⟨hpb,hqb⟩ := (hall b).resolve_left hv
  have coinc (i j : Fin (2*t+2)) (hij : i.val+1 = j.val)
      (hi : p ∈ E i) (hj : p ∈ E j) (h'i : q ∈ E i) (h'j : q ∈ E j) : False :=
    hpq ((h.1 i j hij).unique ⟨hi,hj⟩ ⟨h'i,h'j⟩)

  by_cases h₁ : a.val+1 < b.val
  · exact h.2 a b h₁ p hpa hpb
  by_cases h₂ : b.val+1 < a.val
  · exact h.2 b a h₂ p hpb hpa
  by_cases h₃ : a.val+1 = b.val
  · exact coinc a b h₃ hpa hpb hqa hqb
  exact coinc b a (by omega) hpb hpa hqb hqa

end Sub.S8169
