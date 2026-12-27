import Mathlib
import Audit.A2686
import Audit.A2686s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s1

open Audit.A2686 Audit.A2686s1

def block {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ X ⊆ S, X.card = k ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y

theorem grow {n k : ℕ} {S T : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {v : Fin n} (hv : v ∈ S) (hT : ∀ x ∈ T, x ∈ S ∧ G.Adj v x)
    (h : block G k T) : block G (k+1) S := by
  obtain ⟨X,hxt,hx,ha⟩ := h
  have hne : v ∉ X := fun h => (hT v (hxt h)).2.ne rfl
  refine ⟨insert v X,Finset.insert_subset hv (fun x h => (hT x (hxt h)).1), ?_,?_⟩
  · rw [Finset.card_insert_of_notMem hne,hx]
  · intro x h₁ y h₂ hne'
    rcases Finset.mem_insert.mp h₁ with rfl|hx'
    · exact (hT y (hxt ((Finset.mem_insert.mp h₂).resolve_left (Ne.symm hne')))).2
    · rcases Finset.mem_insert.mp h₂ with rfl|hy
      · exact (hT x (hxt hx')).2.symm
      · exact ha x hx' y hy hne'

theorem widen {n k : ℕ} {S T : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    (hst : T ⊆ S) (h : block G k T) : block G k S := by
  obtain ⟨X,hx,ha⟩ := h
  exact ⟨X,Finset.Subset.trans hx hst,ha⟩

theorem finite_bound (s t : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      B ≤ S.card → block G s S ∨ block Gᶜ t S := by
  classical
  induction s generalizing t with
  | zero => exact ⟨0, fun n G S _ => Or.inl ⟨∅,Finset.empty_subset S,rfl,by simp⟩⟩
  | succ s hs =>
    induction t with
    | zero => exact ⟨0, fun n G S _ => Or.inr ⟨∅,Finset.empty_subset S,rfl,by simp⟩⟩
    | succ t ht =>
      obtain ⟨A,hA⟩ := hs (t+1)
      obtain ⟨B,hB⟩ := ht
      refine ⟨A+B+1,?_⟩
      intro n G S hS
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let T := S.erase v
      let U := T.filter (G.Adj v)
      let W := T.filter (fun x => ¬ G.Adj v x)
      have hu : ∀ x ∈ U, x ∈ S ∧ G.Adj v x := by
        intro x hx
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
        exact ⟨(Finset.mem_erase.mp ha).2,hb⟩
      have hw : ∀ x ∈ W, x ∈ S ∧ Gᶜ.Adj v x := by
        intro x hx
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
        obtain ⟨hc,hd⟩ := Finset.mem_erase.mp ha
        exact ⟨hd, Ne.symm hc,hb⟩
      by_cases h : A ≤ U.card
      · rcases hA n G U h with hc|hi
        · exact Or.inl (grow hv hu hc)
        · exact Or.inr (widen (fun x hx => (hu x hx).1) hi)
      · have hc : U.card + W.card = S.card - 1 := by
          exact (Finset.card_filter_add_card_filter_not (s := T) (G.Adj v)).trans
            (Finset.card_erase_of_mem hv)
        rcases hB n G W (by omega) with hc'|hi
        · exact Or.inl (widen (fun x hx => (hw x hx).1) hc')
        · exact Or.inr (grow hv hw hi)

theorem has_bound (s t : ℕ) : RamseyProperty s t (RamseyNumber s t) := by
  apply Nat.sInf_mem (s := {n : ℕ | RamseyProperty s t n})
  obtain ⟨B,hB⟩ := finite_bound s t
  refine ⟨B,?_⟩
  intro G
  rcases hB B G Finset.univ (by simp) with ⟨X,_,hc,hg⟩|⟨X,_,hc,hg⟩
  · exact Or.inl ⟨X,hc,hg⟩
  · exact Or.inr ⟨X,hc,fun x hx y hy hne => (hg x hx y hy hne).2⟩

theorem split_iff (n t : ℕ) :
    (∃ G : SimpleGraph (Fin n), k4free G ∧ indepLt G t) ↔ ¬ RamseyProperty 4 t n := by
  classical
  constructor
  · rintro ⟨G,hg,hi⟩ hp
    rcases hp G with ⟨X,hx,ha⟩|⟨X,hx,ha⟩
    · exact hg X hx ((G.isClique_iff).mpr (fun x h y h' => ha x h y h'))
    · exact (hi X (G.isIndepSet_iff.mpr (fun x h y h' => ha x h y h'))).ne hx
  · intro h
    unfold RamseyProperty at h
    obtain ⟨G,hg⟩ := not_forall.mp h
    refine ⟨G,?_,?_⟩
    · intro X hx hc
      exact hg (Or.inl ⟨X,hx,fun x h y h' => G.isClique_iff.mp hc h h'⟩)
    · intro X hi
      by_contra! hle
      obtain ⟨Y,hy,hcard⟩ := Finset.exists_subset_card_eq hle
      exact hg (Or.inr ⟨Y,hcard,fun x h y h' => G.isIndepSet_iff.mp hi (hy h) (hy h')⟩)

theorem solution : Audit.A2686.claim_1 ↔ Audit.A2686s1.claim_1 := by
  constructor
  · rintro ⟨c,hc,T,hT,h⟩
    refine ⟨c,hc,T,by omega,?_⟩
    intro t ht
    rw [← mul_div_assoc]
    by_contra! hlt
    exact (split_iff _ _).mp (h t ht _ hlt) (has_bound 4 t)
  · rintro ⟨c,hc,T,hT,h⟩
    refine ⟨c,hc,max T 3,le_max_right _ _,?_⟩
    intro t ht n hn
    rw [mul_div_assoc] at hn
    apply (split_iff _ _).mpr
    intro hp
    have hle : RamseyNumber 4 t ≤ n := Nat.sInf_le (s := {k | RamseyProperty 4 t k}) hp
    have hs : (RamseyNumber 4 t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    exact hn.not_ge ((h t ((le_max_left _ _).trans ht)).trans hs)

end Sub.S2686s1
