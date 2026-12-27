import Audit.A9831
import Audit.A9831s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10171

open Audit.A9831 Finset
open scoped symmDiff
variable {α : Type} {M : Finset ℕ} {s k : ℕ}

def follows (R : α → α → Prop) (v : Fin k → α) : Prop :=
  ∀ i j : Fin k, j.val = (i.val+1)%k → R (v i) (v j)

theorem firstOf (v : Fin k → α) (hk : 0 < k) :
    (List.ofFn v).head? = some (v ⟨0,hk⟩) := by
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa using hk),List.getElem_ofFn]

theorem followsChain {R : α → α → Prop} (v : Fin k → α) (hk : 0 < k)
    (h : follows R v) : (List.ofFn v ++ [v ⟨0,hk⟩]).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hn : i < k := by simpa using hi
  rw [List.getElem_append_left (by simpa using hn),List.getElem_ofFn]
  by_cases e : i+1 < k
  · rw [List.getElem_append_left (by simpa using e),List.getElem_ofFn]
    exact h _ _ (Nat.mod_eq_of_lt e).symm
  · have eq : i+1 = k := by omega
    rw [List.getElem_append_right (by simp [eq])]
    have p : ([v ⟨0,hk⟩] : List α)[i+1-(List.ofFn v).length]'(by simp [eq]) = v ⟨0,hk⟩ := by
      simp [eq]
    rw [p]
    apply h
    simp [eq]

theorem chainFollows {R : α → α → Prop} {l : List α} {a : α}
    (ha : l.head? = some a) (hc : (l ++ [a]).IsChain R) :
    follows R l.get := by
  intro i j hj
  have h := List.isChain_iff_getElem.mp hc i.val (by simp)
  rw [List.getElem_append_left i.isLt] at h
  by_cases he : i.val+1 < l.length
  · rw [List.getElem_append_left he] at h
    rw [Nat.mod_eq_of_lt he] at hj
    simpa only [List.get_eq_getElem,hj] using h
  · have hi : i.val + 1 = l.length := by omega
    rw [List.getElem_append_right hi.ge] at h
    have hz : j.val = 0 := by rw [hj,hi,Nat.mod_self]
    have ha' : l.get j = a := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at ha
      simpa only [List.get_eq_getElem,hz] using Option.some.inj ha
    rw [ha']
    simpa [hi,List.get_eq_getElem] using h

theorem walkChain {G : SimpleGraph α} (a : α) (l : List α) (b : α)
    (hc : (a :: (l ++ [b])).IsChain G.Adj) :
    ∃ p : G.Walk a b, p.support = a :: (l ++ [b]) := by
  induction l generalizing a with
  | nil =>
    exact ⟨.cons (List.isChain_cons_cons.mp hc).1 .nil,rfl⟩
  | cons c l ih =>
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨p,hp⟩ := ih c hc
    exact ⟨.cons ha p,by rw [SimpleGraph.Walk.support_cons,hp]; rfl⟩

theorem givesCycle [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (v : Fin k → α) (hv : Function.Bijective v)
    (hc : follows G.Adj v) (hk : 3 ≤ k) : G.IsHamiltonian := by
  intro _
  have hcard : Fintype.card α = k := by
    rw [← Fintype.card_congr (Equiv.ofBijective v hv),Fintype.card_fin]
  have hpos : 0 < k := by omega
  let a := v ⟨0,hpos⟩
  have hhead : (List.ofFn v).head? = some a := firstOf v hpos
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp hhead
  have hchain := followsChain v hpos hc
  rw [hl] at hchain
  obtain ⟨p,hp⟩ := walkChain a l a hchain
  refine ⟨a,p,SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mpr ⟨?_,?_⟩⟩
  · intro b
    have hnn : ¬ p.Nil := by rw [SimpleGraph.Walk.nil_iff_support_eq,hp]; simp
    rw [SimpleGraph.Walk.support_tail_of_not_nil p hnn,hp,List.tail_cons]
    apply List.count_eq_one_of_mem
    · rw [List.nodup_append_comm,List.singleton_append,← hl]
      exact List.nodup_ofFn.mpr hv.1
    · have hb := List.mem_ofFn.mpr (hv.2 b)
      rw [hl] at hb
      simpa [or_comm] using hb
  · rwa [Nat.card_eq_fintype_card,hcard]

theorem choosePair (n s : ℕ) (hs : s ≤ n) :
    n.choose s = 2 ↔ n = 2 ∧ s = 1 := by
  constructor
  · intro e
    cases n with
    | zero =>
      have : s=0 := by omega
      simp [this] at e
    | succ n =>
      cases s with
      | zero => simp at e
      | succ s =>
        have hlt : s+1 ≤ n := by
          by_contra h
          have he : s=n := by omega
          simp [he] at e
        rw [Nat.choose_succ_succ] at e
        change n.choose s + n.choose (s+1) = 2 at e
        have h1 := Nat.choose_pos hlt
        have h2 := Nat.choose_pos (by omega : s ≤ n)
        have h := Nat.choose_eq_one_iff.mp (by omega : n.choose s = 1)
        have h' := Nat.choose_eq_one_iff.mp (by omega : n.choose (s+1) = 1)
        omega
  · rintro ⟨rfl,rfl⟩
    decide

noncomputable def number (M : Finset ℕ) : Fin M.card ↪ ℕ :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm.toEmbedding).trans
    (Function.Embedding.subtype (fun i => i ∈ M))

theorem numberRange (M : Finset ℕ) (x : ℕ) :
    x ∈ M ↔ ∃ i, number M i = x := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe M)
  constructor
  · intro hx
    refine ⟨e ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

theorem renMem (M : Finset ℕ) (s : ℕ) (A : Finset (Fin M.card)) :
    A.map (number M) ∈ layer M s ↔ A.card = s := by
  rw [layer,mem_powersetCard,card_map]
  have h : A.map (number M) ⊆ M := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (numberRange M _).mpr ⟨j,rfl⟩
  exact and_iff_right h

theorem unnumber {B : Finset ℕ} (hb : B ∈ layer M s) :
    ∃ A : Finset (Fin M.card), A.map (number M) = B := by
  refine ⟨univ.filter (fun i => number M i ∈ B),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hj).2
  · intro h
    obtain ⟨j,rfl⟩ := (numberRange M x).mp ((mem_powersetCard.mp hb).1 h)
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem distanceMatch (M : Finset ℕ) (A B : Finset (Fin M.card)) :
    (A.map (number M) ∆ B.map (number M)).card = ((A \ B) ∪ (B \ A)).card := by
  rw [Finset.symmDiff_def,← Finset.map_sdiff,← Finset.map_sdiff,← Finset.map_union,card_map]

def ordered (M : Finset ℕ) (s : ℕ) : Prop :=
  ∃ v : Fin (M.card.choose s) → Finset ℕ, Function.Injective v ∧
    (∀ A, A ∈ layer M s ↔ ∃ i, v i = A) ∧
    (1 < M.card.choose s → follows (johnsonEdge M s) v)

theorem orderedOfCirc (hc : circulating M s) : ordered M s := by
  obtain ⟨l,a,hd,hm,ha,hc⟩ := hc
  have he : l.toFinset = layer M s := by ext x; simpa using hm x
  have hn : M.card.choose s = l.length := by
    unfold layer at he
    rw [← card_powersetCard,← he,List.toFinset_card_of_nodup hd]
  unfold ordered
  rw [hn]
  refine ⟨l.get,List.nodup_iff_injective_get.mp hd,fun A => ?_,?_⟩
  · rw [← hm,List.mem_iff_get]
  · intro hk
    rcases hc with h|h
    · simp [h] at hk
    · exact chainFollows ha h

theorem circOfOrder (hs : s ≤ M.card) (ho : ordered M s) :
    circulating M s := by
  obtain ⟨v,hv,hm,hc⟩ := ho
  have hk := Nat.choose_pos hs
  refine ⟨List.ofFn v,v ⟨0,hk⟩, List.nodup_ofFn.mpr hv,
    fun A => List.mem_ofFn.trans (hm A).symm,firstOf v hk,?_⟩
  by_cases h : 1 < M.card.choose s
  · exact Or.inr (followsChain v hk (hc h))
  · left
    have h1 : (List.ofFn v).length = 1 := by rw [List.length_ofFn]; omega
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h1
    have h0 := firstOf v hk
    rw [ha] at h0
    rw [ha,Option.some.inj h0]

theorem hamiltonianMatch (hs : s ≤ M.card) (ho : ordered M s) :
    (subsetGraph M s).IsHamiltonian ↔ ¬ (M.card = 2 ∧ s = 1) := by
  have hcard : Fintype.card ↥(layer M s) = M.card.choose s := by
    rw [Fintype.card_coe,layer,card_powersetCard]
  constructor
  · intro h ham
    have e := (choosePair _ _ hs).mpr ham
    obtain ⟨a,p,hp⟩ := h (by omega)
    have hl := (SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mp hp).2
    rw [Nat.card_eq_fintype_card] at hl
    omega
  · intro h h1
    have e : M.card.choose s ≠ 2 := mt (choosePair _ _ hs).mp h
    have hpos := Nat.choose_pos hs
    have hk : 3 ≤ M.card.choose s := by omega
    obtain ⟨v,hv,hm,hc⟩ := ho
    let w : Fin (M.card.choose s) → ↥(layer M s) :=
      fun i => ⟨v i,(hm _).mpr ⟨i,rfl⟩⟩
    have hw : Function.Bijective w := by
      refine ⟨fun i j he => hv (congrArg Subtype.val he),?_⟩
      intro a
      obtain ⟨j,hj⟩ := (hm a.val).mp a.property
      exact ⟨j,Subtype.ext hj⟩
    exact givesCycle (subsetGraph M s) w hw
      (fun i j hij => (hc (by omega) i j hij).2.2) hk h1

def cyclicLabel (n s : ℕ) : Prop :=
  ∃ v : Fin (n.choose s) → Finset (Fin n), Function.Injective v ∧
    (∀ A : Finset (Fin n), A.card = s ↔ ∃ i, v i = A) ∧
    (1 < n.choose s → follows (fun A B => ((A \ B) ∪ (B \ A)).card = 2) v)

theorem orderMatch (M : Finset ℕ) (s : ℕ) : ordered M s ↔ cyclicLabel M.card s := by
  constructor
  · rintro ⟨v,hv,hm,hc⟩
    have hv' (i) : v i ∈ layer M s := (hm _).mpr ⟨i,rfl⟩
    choose w hw using fun i => unnumber (hv' i)
    refine ⟨w,?_,?_,?_⟩
    · intro i j he
      apply hv
      rw [← hw i,← hw j,he]
    · intro A
      rw [← renMem M s A,hm]
      exact exists_congr (fun i => by
        rw [← hw i]
        exact (Finset.map_injective _).eq_iff)
    · intro hk i j hij
      have hd := (hc hk i j hij).2.2
      rw [← hw i,← hw j,distanceMatch] at hd
      exact hd
  · rintro ⟨v,hv,hm,hc⟩
    let w := fun i => (v i).map (number M)
    have hw (i) : w i ∈ layer M s := (renMem _ _ _).mpr ((hm _).mpr ⟨i,rfl⟩)
    refine ⟨w,(Finset.map_injective _).comp hv,?_,?_⟩
    · intro A
      constructor
      · intro ha
        obtain ⟨B,rfl⟩ := unnumber ha
        obtain ⟨i,rfl⟩ := (hm _).mp ((renMem _ _ _).mp ha)
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact hw i
    · intro hk i j hij
      exact ⟨hw i,hw j,(distanceMatch M (v i) (v j)).trans (hc hk i j hij)⟩

theorem solution : Audit.A9831.claim_1 ↔ Audit.A9831s1.claim_1 := by
  constructor
  · intro h n s hs
    have ho := orderedOfCirc (h (range n) s (by simpa using hs)).1
    have hc := (orderMatch _ _).mp ho
    rw [card_range] at hc
    exact hc
  · intro h M s hs
    have ho := (orderMatch M s).mpr (h M.card s hs)
    exact ⟨circOfOrder hs ho,hamiltonianMatch hs ho⟩

end Sub.S10171
