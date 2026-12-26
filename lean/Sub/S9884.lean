import Audit.A9844
import Audit.A9844s1
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9884

open Audit.A9844 Finset

def sep {V : Type} (H : SimpleGraph V) {q : ℕ} (f g : V → Fin q) : Prop :=
  ∃ side : V → Bool, ∀ u v, H.Adj u v → (f u = g v ∨ g u = f v) → side u ≠ side v

theorem switchSep {V : Type} {H : SimpleGraph V} {q : ℕ} {f g : V → Fin q}
    (hf : homRule H properH f) (hg : homRule H properH g) :
    canSwitch H q f g ↔ sep H f g := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun u v huv hc he => ?_⟩
    have ha := h (.inl u) (.inr v) huv
    have hb := h (.inl v) (.inr u) huv.symm
    rcases hc with heq|heq <;> cases hv : s v <;>
      simp [properH,he,hv,heq] at ha hb
  · rintro ⟨s,h⟩
    have pair : ∀ u v, H.Adj u v →
        (if s u then g u else f u) ≠ (if s v then f v else g v) := by
      intro u v huv eq
      have h1 : f u ≠ f v := hf _ _ huv
      have h2 : g u ≠ g v := hg _ _ huv
      cases hu : s u <;> cases hv : s v <;> simp [hu,hv] at eq
      · exact h u v huv (.inl eq) (hu.trans hv.symm)
      · exact h1 eq
      · exact h2 eq
      · exact h u v huv (.inr eq) (hu.trans hv.symm)
    refine ⟨s,?_⟩
    intro a b hab
    cases a <;> cases b
    · exact False.elim hab
    · exact pair _ _ hab
    · exact (pair _ _ hab).symm
    · exact False.elim hab

theorem small {q : ℕ} (hq : q ≤ 2) : regularSwitch q := by
  intro V _ H _ _ _ f g hf hg
  apply (switchSep hf hg).mpr
  refine ⟨fun v => decide ((f v).val = 0),?_⟩
  intro u v huv _
  have hne : (f u).val ≠ (f v).val := fun e => hf _ _ huv (Fin.ext e)
  simp only [ne_eq,decide_eq_decide]
  omega

def pairGraph (q : ℕ) : SimpleGraph (Fin q × Fin q) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := by constructor; exact fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

theorem regularPair (q : ℕ) : regularOn (pairGraph q) univ ((q-1)*(q-1)) := by
  classical
  intro x _
  have nbr : nb (pairGraph q) univ x = (univ.erase x.1) ×ˢ (univ.erase x.2) := by
    ext y
    simp only [nb,mem_filter,mem_univ,true_and,mem_product,mem_erase,and_true]
    change (x.1 ≠ y.1 ∧ x.2 ≠ y.2) ↔ (y.1 ≠ x.1 ∧ y.2 ≠ x.2)
    simp only [ne_comm]
  unfold deg
  rw [nbr,card_product,card_erase_of_mem (mem_univ _),card_erase_of_mem (mem_univ _)]
  simp

theorem pullback {q : ℕ} (hq : 3 ≤ q) (h : regularSwitch q)
    {V : Type} {H : SimpleGraph V} {f g : V → Fin q}
    (hf : homRule H properH f) (hg : homRule H properH g) : sep H f g := by
  have hf' : homRule (pairGraph q) properH Prod.fst := fun _ _ h => h.1
  have hg' : homRule (pairGraph q) properH Prod.snd := fun _ _ h => h.2
  have hp : 0 < q - 1 := by omega
  obtain ⟨s,hs⟩ := (switchSep hf' hg').mp (h _ _ _ (Nat.mul_pos hp hp) (regularPair q) _ _ hf' hg')
  exact ⟨fun v => s (f v,g v),fun u v huv hc =>
    hs (f u,g u) (f v,g v) ⟨hf u v huv,hg u v huv⟩ hc⟩
theorem solution : Audit.A9844.claim_1 ↔ Audit.A9844s1.claim_1 := by
  constructor
  · intro h q hq
    by_contra hh
    apply (show ¬regularSwitch q from fun hs => (by omega : ¬ q ≤ 2) ((h.2 q).mp hs))
    intro W _ H d _ _ f g hf hg
    let e := Fintype.equivFin W
    let K : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
    let a := f ∘ e.symm
    let b := g ∘ e.symm
    have hp : ∀ u v, K.Adj u v → a u ≠ a v ∧ b u ≠ b v :=
      fun _ _ huv => ⟨hf _ _ huv,hg _ _ huv⟩
    have hs : sep K a b := by
      by_contra hc
      exact hh ⟨Fintype.card W,K,a,b,hp,hc⟩
    obtain ⟨s,hside⟩ := hs
    refine (switchSep hf hg).mpr ⟨fun v => s (e v),?_⟩
    intro u v huv hc
    apply hside (e u) (e v)
    · change H.Adj (e.symm (e u)) (e.symm (e v))
      simpa using huv
    · simpa [a,b] using hc
  · intro h
    have hn : ∀ q, 3 ≤ q → ¬ regularSwitch q := by
      intro q hq he
      obtain ⟨n,H,f,g,hp,hno⟩ := h q hq
      exact hno (pullback hq he (H := H) (f := f) (g := g)
        (fun u v huv => (hp u v huv).1) (fun u v huv => (hp u v huv).2))
    refine ⟨fun hh => hn 3 (le_refl _) (hh 3 (le_refl _)),fun q => ⟨?_,small⟩⟩
    intro hs
    by_contra! hc
    exact hn q (by omega) hs

end Sub.S9884
