import Mathlib.Data.List.Perm.Basic
import Audit.A1833

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8170

open Audit.A1833

private lemma winner_plays {V : Type} (b : V → V → Bool) (T : SeedTree V) :
    playingWinner b T ∈ leafOrder T := by
  induction T with
  | leaf v => simp [playingWinner, leafOrder]
  | fork a c ha hc =>
    simp only [playingWinner, leafOrder, List.mem_append]
    split
    · exact Or.inl ha
    · exact Or.inr hc

-- Orient each match by placing its winning subtree on the left. The seeding
-- changes by a permutation, so the resulting arborescence still spans once.
private lemma orient_matches {V : Type} (b : V → V → Bool)
    (hb : ∀ x y, x ≠ y → b x y = !b y x)
    (h : ℕ) (T : SeedTree V) (hn : (leafOrder T).Nodup) (he : bracketBalanced h T) :
    ∃ U, (leafOrder T).Perm (leafOrder U) ∧ binomialEmbedding b h U (playingWinner b T) := by
  induction h generalizing T with
  | zero =>
    cases T with
    | leaf v => exact ⟨.leaf v,List.Perm.refl _,rfl⟩
    | fork a c => exact False.elim he
  | succ h ih =>
    cases T with
    | leaf v => exact False.elim he
    | fork a c =>
      rw [leafOrder,List.nodup_append] at hn
      rw [bracketBalanced] at he
      obtain ⟨A,hA,h1⟩ := ih a hn.1 he.1
      obtain ⟨C,hC,h2⟩ := ih c hn.2.1 he.2
      have hne := hn.2.2 _ (winner_plays b a) _ (winner_plays b c)
      by_cases e : b (playingWinner b a) (playingWinner b c) = true
      · refine ⟨.fork A C,hA.append hC,?_⟩
        simp only [playingWinner,binomialEmbedding,e,ite_true]
        exact ⟨_,h1,h2,e⟩
      · have e' : b (playingWinner b c) (playingWinner b a) = true := by
          rw [hb _ _ hne.symm]
          simp [e]
        refine ⟨.fork C A,(hA.append hC).trans List.perm_append_comm,?_⟩
        simp only [playingWinner,binomialEmbedding,ite_eq_right e]
        exact ⟨_,h2,h1,e'⟩

private lemma replay {V : Type} (b : V → V → Bool)
    (h : ℕ) (T : SeedTree V) (v : V) (e : binomialEmbedding b h T v) :
    bracketBalanced h T ∧ playingWinner b T = v := by
  induction h generalizing T v with
  | zero =>
    cases T with
    | leaf x => exact ⟨trivial,e⟩
    | fork a c => exact False.elim e
  | succ h ih =>
    cases T with
    | leaf x => exact False.elim e
    | fork a c =>
      obtain ⟨w,ha,hc,hw⟩ := e
      obtain ⟨ha',ea⟩ := ih a v ha
      obtain ⟨hc',ec⟩ := ih c w hc
      exact ⟨⟨ha',hc'⟩,by simp [playingWinner,ea,ec,hw]⟩

theorem prove_claim_1 : Audit.A1833.claim_1 := by
  intro n h b v hb
  constructor
  · rintro ⟨T,⟨hn,hs⟩,he,rfl⟩
    obtain ⟨U,hU,hu⟩ := orient_matches b hb h T hn he
    exact ⟨U,⟨hU.nodup_iff.mp hn,fun x => hU.mem_iff.mp (hs x)⟩,hu⟩
  · rintro ⟨T,hs,he⟩
    exact ⟨T,hs,replay b h T v he⟩

end Sub.S8170
