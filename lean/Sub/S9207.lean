import Mathlib
import Audit.A8782

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9207

open SimpleGraph
open scoped Sym2

def w67_graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val)
  symm := by
    refine ⟨?_⟩
    intro x y h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  loopless := by
    refine ⟨?_⟩
    intro x h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

instance w67_graph_decidableAdj (n : ℕ) :
    DecidableRel (w67_graph n).Adj :=
  fun x y => inferInstanceAs
    (Decidable ((x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val)))

def w67_color (n : ℕ) (hn : 4 ≤ n) : Sym2 (Fin n) → Fin (n - 2) :=
  Sym2.lift ⟨fun x y => ⟨(x.val + y.val - 2) % (n - 2),
    Nat.mod_lt _ (by omega)⟩, by
    intro x y
    simp [Nat.add_comm]⟩

def w67_tree (n a d : ℕ) (ha : a < 2) (hd : 2 ≤ d) (S : Finset (Fin n)) :
    SimpleGraph ↥(S : Set (Fin n)) where
  Adj x y := (x.1.1 = a ∧ 2 ≤ y.1.1) ∨ (y.1.1 = a ∧ 2 ≤ x.1.1) ∨
    (x.1.1 = 1 - a ∧ y.1.1 = d) ∨ (y.1.1 = 1 - a ∧ x.1.1 = d)
  symm := by
    refine ⟨?_⟩
    intro x y h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  loopless := by
    refine ⟨?_⟩
    intro x h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma w67_sym2_eq_of_min_max {n : ℕ} {x y u v : Fin n}
    (hmin : min x.val y.val = min u.val v.val)
    (hmax : max x.val y.val = max u.val v.val) : s(x, y) = s(u, v) := by
  rcases le_total x.val y.val with hxy | hxy <;>
    rcases le_total u.val v.val with huv | huv
  · simp only [min_eq_left hxy, max_eq_right hxy, min_eq_left huv,
      max_eq_right huv] at hmin hmax
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hmin, Fin.ext hmax⟩)
  · simp only [min_eq_left hxy, max_eq_right hxy, min_eq_right huv,
      max_eq_left huv] at hmin hmax
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hmin, Fin.ext hmax⟩)
  · simp only [min_eq_right hxy, max_eq_left hxy, min_eq_left huv,
      max_eq_right huv] at hmin hmax
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hmax, Fin.ext hmin⟩)
  · simp only [min_eq_right hxy, max_eq_left hxy, min_eq_right huv,
      max_eq_left huv] at hmin hmax
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hmax, Fin.ext hmin⟩)

lemma w67_sym2_sub_eq_of_min_max {n : ℕ} {S : Finset (Fin n)}
    {x y u v : ↥(S : Set (Fin n))}
    (hmin : min x.1.1 y.1.1 = min u.1.1 v.1.1)
    (hmax : max x.1.1 y.1.1 = max u.1.1 v.1.1) : s(x, y) = s(u, v) := by
  have h := w67_sym2_eq_of_min_max (x := x.1) (y := y.1) (u := u.1) (v := v.1)
    hmin hmax
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
  · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

lemma w67_center_inj {n a i k : ℕ} (hn : 4 ≤ n) (ha : a < 2)
    (hi : 2 ≤ i) (hin : i < n) (hk : 2 ≤ k) (hkn : k < n)
    (h : (a + i - 2) % (n - 2) = (a + k - 2) % (n - 2)) : i = k := by
  interval_cases a
  · simp only [zero_add] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have e1 : 1 + i - 2 = i - 1 := by omega
    have e2 : 1 + k - 2 = k - 1 := by omega
    rw [e1, e2] at h
    by_cases hi' : i = n - 1 <;> by_cases hk' : k = n - 1
    · omega
    · have r1 : (i - 1) % (n - 2) = 0 := by
        have e : i - 1 = n - 2 := by omega
        rw [e]
        exact Nat.mod_self _
      rw [r1, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have r2 : (k - 1) % (n - 2) = 0 := by
        have e : k - 1 = n - 2 := by omega
        rw [e]
        exact Nat.mod_self _
      rw [r2, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega

lemma w67_tree_connected {n a d : ℕ} (ha : a < 2) (hd : 2 ≤ d)
    {S : Finset (Fin n)} (han : a < n) (hdn : d < n)
    (hc : (⟨a, han⟩ : Fin n) ∈ S) (hdd : (⟨d, hdn⟩ : Fin n) ∈ S) :
    (w67_tree n a d ha hd S).Connected := by
  have key : ∀ x : ↥(S : Set (Fin n)),
      (w67_tree n a d ha hd S).Reachable x
        ⟨⟨a, han⟩, Finset.mem_coe.mpr hc⟩ := by
    intro x
    by_cases hxa : x.1.1 = a
    · have hx : x = ⟨⟨a, han⟩, Finset.mem_coe.mpr hc⟩ :=
        Subtype.ext (Fin.ext hxa)
      rw [hx]
    · by_cases hx2 : 2 ≤ x.1.1
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, hx2⟩))
      · have hxother : x.1.1 = 1 - a := by omega
        have hadj1 : (w67_tree n a d ha hd S).Adj x
            ⟨⟨d, hdn⟩, Finset.mem_coe.mpr hdd⟩ :=
          Or.inr (Or.inr (Or.inl ⟨hxother, rfl⟩))
        have hadj2 : (w67_tree n a d ha hd S).Adj
            ⟨⟨d, hdn⟩, Finset.mem_coe.mpr hdd⟩
            ⟨⟨a, han⟩, Finset.mem_coe.mpr hc⟩ :=
          Or.inr (Or.inl ⟨rfl, hd⟩)
        exact hadj1.reachable.trans hadj2.reachable
  haveI : Nonempty ↥(S : Set (Fin n)) :=
    ⟨⟨⟨a, han⟩, Finset.mem_coe.mpr hc⟩⟩
  exact ⟨fun x y => (key x).trans (key y).symm⟩

lemma w67_tree_le {n a d : ℕ} (ha : a < 2) (hd : 2 ≤ d)
    (S : Finset (Fin n)) :
    w67_tree n a d ha hd S ≤ (w67_graph n).induce (S : Set (Fin n)) := by
  intro x y h
  rw [SimpleGraph.induce_adj]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, h2⟩
  · exact Or.inr ⟨by omega, h2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

lemma w67_graph_connected {n : ℕ} (hn : 4 ≤ n) :
    (w67_graph n).Connected := by
  have key : ∀ x : Fin n, (w67_graph n).Reachable x ⟨0, by omega⟩ := by
    intro x
    by_cases hx0 : x.val = 0
    · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [hx]
    · by_cases hx2 : 2 ≤ x.val
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨by simp, hx2⟩)
      · have hadj1 : (w67_graph n).Adj x ⟨2, by omega⟩ :=
          Or.inl ⟨by omega, le_refl 2⟩
        have hadj2 : (w67_graph n).Adj ⟨2, by omega⟩ ⟨0, by omega⟩ :=
          Or.inr ⟨by simp, le_refl 2⟩
        exact hadj1.reachable.trans hadj2.reachable
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun x y => (key x).trans (key y).symm⟩

def w67_key (n : ℕ) (hn : 4 ≤ n) : Sym2 (Fin n) → Fin 2 × Fin (n - 2) :=
  Sym2.lift ⟨fun x y => (⟨min x.val y.val % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨(max x.val y.val - 2) % (n - 2), Nat.mod_lt _ (by omega)⟩), by
    intro x y
    simp [min_comm, max_comm]⟩

lemma w67_graph_card {n : ℕ} (hn : 4 ≤ n) :
    (w67_graph n).edgeFinset.card ≤ 2 * n - 4 := by
  have hinj : Set.InjOn (w67_key n hn) ↑(w67_graph n).edgeFinset := by
    intro e1 he1 e2 he2 hkey
    obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep e1
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e2
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at he1 he2
    have hxn := x.isLt
    have hyn := y.isLt
    have hun := u.isLt
    have hvn := v.isLt
    have hmin1 : min x.val y.val < 2 := by
      rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hmax1 : 2 ≤ max x.val y.val ∧ max x.val y.val < n := by
      rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega
    have hmin2 : min u.val v.val < 2 := by
      rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hmax2 : 2 ≤ max u.val v.val ∧ max u.val v.val < n := by
      rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega
    have hk : min x.val y.val % 2 = min u.val v.val % 2 ∧
        (max x.val y.val - 2) % (n - 2) = (max u.val v.val - 2) % (n - 2) := by
      have h := congrArg Prod.fst hkey
      have h' := congrArg Prod.snd hkey
      constructor
      · exact congrArg Fin.val h
      · exact congrArg Fin.val h'
    have hmin : min x.val y.val = min u.val v.val := by
      have h := hk.1
      rw [Nat.mod_eq_of_lt hmin1, Nat.mod_eq_of_lt hmin2] at h
      exact h
    have hmax : max x.val y.val = max u.val v.val := by
      have h := hk.2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    exact w67_sym2_eq_of_min_max hmin hmax
  have hcard := Finset.card_le_card_of_injOn (w67_key n hn)
    (fun e _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  have hcard' : (w67_graph n).edgeFinset.card ≤ 2 * (n - 2) := by
    simpa using hcard
  omega

lemma w67_tree_injOn {n a d : ℕ} (hn : 4 ≤ n) (ha : a < 2) (hd : 2 ≤ d)
    {S : Finset (Fin n)}
    (hcolor : (∀ x ∈ S, x.val ≠ 1 - a) ∨
      ∀ x ∈ S, 2 ≤ x.val →
        (a + x.val - 2) % (n - 2) ≠ ((1 - a) + d - 2) % (n - 2)) :
    Set.InjOn (fun e : Sym2 ↥(S : Set (Fin n)) =>
      w67_color n hn (Sym2.map Subtype.val e))
      (w67_tree n a d ha hd S).edgeSet := by
  have classify : ∀ x y : ↥(S : Set (Fin n)),
      (w67_tree n a d ha hd S).Adj x y →
      (min x.1.1 y.1.1 = a ∧ ∃ z ∈ S, z.val = max x.1.1 y.1.1 ∧ 2 ≤ z.val) ∨
      (min x.1.1 y.1.1 = 1 - a ∧ max x.1.1 y.1.1 = d ∧
        ∃ z ∈ S, z.val = 1 - a) := by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, y.1, Finset.mem_coe.mp y.2, by omega, h2⟩
    · exact Or.inl ⟨by omega, x.1, Finset.mem_coe.mp x.2, by omega, h2⟩
    · exact Or.inr ⟨by omega, by omega, x.1, Finset.mem_coe.mp x.2, h1⟩
    · exact Or.inr ⟨by omega, by omega, y.1, Finset.mem_coe.mp y.2, h1⟩
  intro e1 he1 e2 he2 hcol
  obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep e1
  obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e2
  rw [SimpleGraph.mem_edgeSet] at he1 he2
  have hcolv : (x.1.1 + y.1.1 - 2) % (n - 2) =
      (u.1.1 + v.1.1 - 2) % (n - 2) := by
    have h := congrArg Fin.val hcol
    simpa [w67_color] using h
  have hm1 := min_add_max x.1.1 y.1.1
  have hm2 := min_add_max u.1.1 v.1.1
  rcases classify x y he1 with
    ⟨hmin1, z1, hz1S, hz1val, hz1ge⟩ | ⟨hmin1, hmax1, z1, hz1S, hz1val⟩ <;>
    rcases classify u v he2 with
    ⟨hmin2, z2, hz2S, hz2val, hz2ge⟩ | ⟨hmin2, hmax2, z2, hz2S, hz2val⟩
  · have hmaxeq : max x.1.1 y.1.1 = max u.1.1 v.1.1 := by
      have hz1n := z1.isLt
      have hz2n := z2.isLt
      apply w67_center_inj hn ha (i := max x.1.1 y.1.1)
        (k := max u.1.1 v.1.1) <;> try omega
      rw [show a + max x.1.1 y.1.1 - 2 = x.1.1 + y.1.1 - 2 by omega,
        show a + max u.1.1 v.1.1 - 2 = u.1.1 + v.1.1 - 2 by omega]
      exact hcolv
    exact w67_sym2_sub_eq_of_min_max (by omega) hmaxeq
  · exfalso
    rcases hcolor with hno | hne
    · exact hno z2 hz2S hz2val
    · apply hne z1 hz1S hz1ge
      rw [hz1val, show a + max x.1.1 y.1.1 - 2 = x.1.1 + y.1.1 - 2 by omega,
        show (1 - a) + d - 2 = u.1.1 + v.1.1 - 2 by omega]
      exact hcolv
  · exfalso
    rcases hcolor with hno | hne
    · exact hno z1 hz1S hz1val
    · apply hne z2 hz2S hz2ge
      rw [hz2val, show a + max u.1.1 v.1.1 - 2 = u.1.1 + v.1.1 - 2 by omega,
        show (1 - a) + d - 2 = x.1.1 + y.1.1 - 2 by omega]
      exact hcolv.symm
  · exact w67_sym2_sub_eq_of_min_max (by omega) (by omega)

lemma w67_tree_isTree {n a d : ℕ} (hn : 4 ≤ n) (ha : a < 2) (hd : 2 ≤ d)
    {S : Finset (Fin n)}
    (hconn : (w67_tree n a d ha hd S).Connected)
    (hinj : Set.InjOn (fun e : Sym2 ↥(S : Set (Fin n)) =>
      w67_color n hn (Sym2.map Subtype.val e))
      (w67_tree n a d ha hd S).edgeSet)
    (hS : S.card = n - 1) :
    (w67_tree n a d ha hd S).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hle : Nat.card ↑(w67_tree n a d ha hd S).edgeSet ≤ n - 2 := by
    rw [Nat.card_coe_set_eq]
    have h := Set.ncard_le_ncard_of_injOn
      (fun e : Sym2 ↥(S : Set (Fin n)) =>
        w67_color n hn (Sym2.map Subtype.val e))
      (fun e _ => Set.mem_univ _) hinj
    simpa using h
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  have hcardV : Nat.card ↥(S : Set (Fin n)) = n - 1 := by
    rw [Nat.card_coe_set_eq]
    simp [hS]
  omega

theorem prove_claim_8 : Audit.A8782.claim_8 := by
  intro n hn
  have hconnG := w67_graph_connected hn
  have hcardG := w67_graph_card hn
  have hrx : Audit.A8782.rxIndexLe (w67_graph n) (n - 1) (n - 2) := by
    refine ⟨w67_color n hn, ?_⟩
    intro S hS
    obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
      by_contra h
      simp only [not_exists, not_not] at h
      have hSeq : S = Finset.univ := Finset.eq_univ_of_forall h
      rw [hSeq] at hS
      simp at hS
      omega
    have hmem : ∀ x : Fin n, x ≠ v → x ∈ S := by
      intro x hxv
      by_contra hxS
      have hsub : S ⊆ Finset.univ \ {v, x} := by
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ y, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro hyv
          rw [hyv] at hy
          exact hv hy
        · intro hyx
          rw [hyx] at hy
          exact hxS hy
      have hcardle := Finset.card_le_card hsub
      have hcard2 : (Finset.univ \ {v, x} : Finset (Fin n)).card = n - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair (Ne.symm hxv)]
      omega
    have build : ∀ (a d : ℕ) (ha : a < 2) (hd : 2 ≤ d) (han : a < n)
        (hdn : d < n), (⟨a, han⟩ : Fin n) ∈ S → (⟨d, hdn⟩ : Fin n) ∈ S →
        ((∀ x ∈ S, x.val ≠ 1 - a) ∨
          ∀ x ∈ S, 2 ≤ x.val →
            (a + x.val - 2) % (n - 2) ≠ ((1 - a) + d - 2) % (n - 2)) →
        Audit.A8782.rxSTree (w67_graph n) (w67_color n hn) S := by
      intro a d ha hd han hdn hc hdd hcolor
      have hinj := w67_tree_injOn hn ha hd hcolor
      exact ⟨S, w67_tree n a d ha hd S, Finset.Subset.refl S,
        w67_tree_le ha hd S,
        w67_tree_isTree hn ha hd
          (w67_tree_connected ha hd han hdn hc hdd) hinj hS, hinj⟩
    by_cases hv0 : v.val = 0
    · apply build 1 2 (by norm_num) (le_refl 2) (by omega) (by omega)
      · apply hmem
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      · apply hmem
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      · left
        intro x hxS hxval
        have hxv : x = v := Fin.ext (by simp at hxval; omega)
        rw [hxv] at hxS
        exact hv hxS
    · by_cases hv1 : v.val = 1
      · apply build 0 2 (by norm_num) (le_refl 2) (by omega) (by omega)
        · apply hmem
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        · apply hmem
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        · left
          intro x hxS hxval
          have hxv : x = v := Fin.ext (by simp at hxval; omega)
          rw [hxv] at hxS
          exact hv hxS
      · have hvge : 2 ≤ v.val := by omega
        set d := if v.val = 2 then n - 1 else v.val - 1 with hd_def
        have hdge : 2 ≤ d := by
          rw [hd_def]
          split_ifs <;> have := v.isLt <;> omega
        have hdlt : d < n := by
          rw [hd_def]
          split_ifs <;> have := v.isLt <;> omega
        apply build 0 d (by norm_num) hdge (by omega) hdlt
        · apply hmem
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        · apply hmem
          intro h
          have hval := congrArg Fin.val h
          simp only [] at hval
          rw [hd_def] at hval
          split_ifs at hval <;> have := v.isLt <;> omega
        · right
          intro x hxS hxge heq
          have hxne : x ≠ v := by
            intro h
            rw [h] at hxS
            exact hv hxS
          have hxv : x.val ≠ v.val := fun h => hxne (Fin.ext h)
          have h1 : (0 + x.val - 2) % (n - 2) = x.val - 2 := by
            rw [zero_add]
            exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
          by_cases hv2 : v.val = 2
          · have hd_eq : d = n - 1 := by rw [hd_def]; simp [hv2]
            have hrhs : ((1 - 0) + d - 2) % (n - 2) = 0 := by
              rw [hd_eq, show (1 - 0) + (n - 1) - 2 = n - 2 by omega]
              exact Nat.mod_self _
            rw [h1, hrhs] at heq
            omega
          · have hd_eq : d = v.val - 1 := by rw [hd_def]; simp [hv2]
            have hrhs : ((1 - 0) + d - 2) % (n - 2) = v.val - 2 := by
              rw [hd_eq, show (1 - 0) + (v.val - 1) - 2 = v.val - 2 by omega]
              exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
            rw [h1, hrhs] at heq
            omega
  have hle : Audit.A8782.tMin n (n - 1) (n - 2) ≤
      ((w67_graph n).edgeFinset.card : ℕ∞) := by
    unfold Audit.A8782.tMin
    refine iInf_le_of_le _ (iInf_le_of_le hconnG (iInf_le_of_le hrx ?_))
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card,
      Fintype.card_eq_nat_card]
    exact le_rfl
  exact le_trans hle (Nat.cast_le.mpr hcardG)

end Sub.S9207
