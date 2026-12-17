import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Audit.A3446

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6197

private def adjInd {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ :=
  if G.Adj u v then 1 else 0

private lemma adjInd_symm {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjInd G u v = adjInd G v u := by
  simp [adjInd, G.adj_comm]

private lemma adjInd_self {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    adjInd G u u = 0 := by
  simp [adjInd]

private lemma adjInd_nonneg {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ adjInd G u v := by
  unfold adjInd
  split_ifs <;> omega

private lemma adjInd_le_one {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjInd G u v ≤ 1 := by
  unfold adjInd
  split_ifs <;> omega

private lemma sum_adjInd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ u : V, adjInd G x u) = (G.degree x : ℤ) := by
  rw [← G.card_neighborFinset_eq_degree]
  have h1 : G.neighborFinset x = Finset.univ.filter (fun u : V => G.Adj x u) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [h1, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  unfold adjInd
  split_ifs <;> simp

private def closedNbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

private lemma mem_closedNbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbr G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbr, SimpleGraph.mem_neighborFinset]

private lemma card_closedNbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedNbr G v).card = G.degree v + 1 := by
  unfold closedNbr
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

private def triNear {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter (fun t => ∃ u ∈ t, u ∈ closedNbr G v)

private def ordTri {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V × V) :=
  Finset.univ.filter (fun p => G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2)

private lemma two_mul_choose_two (m : ℕ) :
    2 * ((m + 1).choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.choose_succ_succ' (m + 1) 1
    simp only [Nat.choose_one_right] at h
    have hZ : (((m + 1 + 1).choose 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + (((m + 1).choose 2 : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hZ ⊢
    linarith

private lemma six_mul_choose_three (m : ℕ) :
    6 * ((m + 1).choose 3 : ℤ) = (m : ℤ) ^ 3 - (m : ℤ) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.choose_succ_succ' (m + 1) 2
    have hZ : (((m + 1 + 1).choose 3 : ℕ) : ℤ) =
        (((m + 1).choose 2 : ℕ) : ℤ) + (((m + 1).choose 3 : ℕ) : ℤ) := by
      exact_mod_cast h
    have h2 := two_mul_choose_two m
    push_cast at hZ ⊢
    nlinarith

private lemma triple_mem_cliqueFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : V × V × V} (hp : p ∈ ordTri G) :
    ({p.1, p.2.1, p.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
  rcases p with ⟨a, b, c⟩
  simp only [ordTri, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨hab, hac, hbc⟩
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_ac : a ≠ c := G.ne_of_adj hac
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

private lemma card_ordTri_fiber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : Finset V} (ht : t ∈ G.cliqueFinset 3) :
    ((ordTri G).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t)).card = 6 := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
  rcases ht with ⟨hclique, hcard⟩
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hadj_ab : G.Adj a b := hclique (by simp) (by simp) hab
  have hadj_ac : G.Adj a c := hclique (by simp) (by simp) hac
  have hadj_bc : G.Adj b c := hclique (by simp) (by simp) hbc
  have hset :
      (ordTri G).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = ({a, b, c} : Finset V)) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨x, y, z⟩
    simp only [ordTri, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hxz, hyz⟩, hEq⟩
      have hx : x ∈ ({a, b, c} : Finset V) := by rw [← hEq]; simp
      have hy : y ∈ ({a, b, c} : Finset V) := by rw [← hEq]; simp
      have hz : z ∈ ({a, b, c} : Finset V) := by rw [← hEq]; simp
      have hne_xy : x ≠ y := G.ne_of_adj hxy
      have hne_xz : x ≠ z := G.ne_of_adj hxz
      have hne_yz : y ≠ z := G.ne_of_adj hyz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        simp_all
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨hadj_ab, hadj_ac, hadj_bc⟩, rfl⟩
      · refine ⟨⟨hadj_ac, hadj_ab, hadj_bc.symm⟩, ?_⟩
        ext u; simp; tauto
      · refine ⟨⟨hadj_ab.symm, hadj_bc, hadj_ac⟩, ?_⟩
        ext u; simp; tauto
      · refine ⟨⟨hadj_bc, hadj_ab.symm, hadj_ac.symm⟩, ?_⟩
        ext u; simp; tauto
      · refine ⟨⟨hadj_ac.symm, hadj_bc.symm, hadj_ab⟩, ?_⟩
        ext u; simp; tauto
      · refine ⟨⟨hadj_bc.symm, hadj_ac.symm, hadj_ab.symm⟩, ?_⟩
        ext u; simp; tauto
  rw [hset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab, hab.symm]
  · simp [hab, hbc, hac.symm, hbc.symm]
  · simp [hab, hac, hbc, hac.symm, hbc.symm]
  · simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

private lemma six_mul_sum_clique {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : Finset V → ℤ) :
    6 * ∑ t ∈ G.cliqueFinset 3, g t = ∑ p ∈ ordTri G, g ({p.1, p.2.1, p.2.2} : Finset V) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := ordTri G) (t := G.cliqueFinset 3)
    (g := fun p : V × V × V => ({p.1, p.2.1, p.2.2} : Finset V))
    (f := fun p : V × V × V => g ({p.1, p.2.1, p.2.2} : Finset V))
    (fun p hp => triple_mem_cliqueFinset G hp)
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have hcongr :
      ∑ p ∈ (ordTri G).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t),
          g ({p.1, p.2.1, p.2.2} : Finset V) =
        ∑ _p ∈ (ordTri G).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t), g t := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [hp.2]
  rw [hcongr, Finset.sum_const, card_ordTri_fiber G ht]
  simp [mul_comm]

private lemma sum_triNear_eq_ordTri {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * ∑ x : V, ((triNear G x).card : ℤ) =
      ∑ a : V, ∑ b : V, ∑ c : V,
        adjInd G a b * adjInd G a c * adjInd G b c *
          ∑ x : V, (1 - (1 - adjInd G a x) * (1 - adjInd G b x) * (1 - adjInd G c x)) := by
  have hswap :
      ∑ x : V, ((triNear G x).card : ℤ) =
        ∑ t ∈ G.cliqueFinset 3,
          ∑ x : V, if ∃ u ∈ t, u ∈ closedNbr G x then (1 : ℤ) else 0 := by
    have h1 : ∀ x : V, ((triNear G x).card : ℤ) =
        ∑ t ∈ G.cliqueFinset 3, if ∃ u ∈ t, u ∈ closedNbr G x then (1 : ℤ) else 0 := by
      intro x
      unfold triNear
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap, six_mul_sum_clique]
  have hmatch :
      ∑ p ∈ ordTri G,
          (∑ x : V, if ∃ u ∈ ({p.1, p.2.1, p.2.2} : Finset V), u ∈ closedNbr G x then (1 : ℤ) else 0) =
        ∑ p ∈ ordTri G,
          (∑ x : V, (1 - (1 - adjInd G p.1 x) * (1 - adjInd G p.2.1 x) * (1 - adjInd G p.2.2 x))) := by
    refine Finset.sum_congr rfl ?_
    intro ⟨a, b, c⟩ hp
    simp only [ordTri, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hab, hac, hbc⟩
    refine Finset.sum_congr rfl ?_
    intro x _
    have hiff : (∃ u ∈ ({a, b, c} : Finset V), u ∈ closedNbr G x) ↔
        G.Adj a x ∨ G.Adj b x ∨ G.Adj c x := by
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_closedNbr]
      constructor
      · rintro ⟨u, rfl | rfl | rfl, rfl | hxu⟩
        · exact Or.inr (Or.inl hab.symm)
        · exact Or.inl hxu.symm
        · exact Or.inl hab
        · exact Or.inr (Or.inl hxu.symm)
        · exact Or.inl hac
        · exact Or.inr (Or.inr hxu.symm)
      · rintro (hax | hbx | hcx)
        · exact ⟨a, Or.inl rfl, Or.inr hax.symm⟩
        · exact ⟨b, Or.inr (Or.inl rfl), Or.inr hbx.symm⟩
        · exact ⟨c, Or.inr (Or.inr rfl), Or.inr hcx.symm⟩
    rw [if_congr hiff rfl rfl]
    by_cases hax : G.Adj a x <;> by_cases hbx : G.Adj b x <;> by_cases hcx : G.Adj c x <;>
      simp [adjInd, hax, hbx, hcx]
  rw [hmatch]
  unfold ordTri
  rw [Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro c _
  by_cases hab : G.Adj a b <;> by_cases hac : G.Adj a c <;> by_cases hbc : G.Adj b c <;>
    simp [adjInd, hab, hac, hbc]

private lemma sum_ordTri_eq_star {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ a : V, ∑ b : V, ∑ c : V,
        adjInd G a b * adjInd G a c * adjInd G b c *
          ∑ x : V, (1 - (1 - adjInd G a x) * (1 - adjInd G b x) * (1 - adjInd G c x)) =
      ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
        adjInd G x u * adjInd G x v * adjInd G x w *
          (1 - (1 - adjInd G u v) * (1 - adjInd G u w) * (1 - adjInd G v w)) := by
  let A := adjInd G
  let T1 : ℤ := ∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A a x
  let T2 : ℤ := ∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A a x * A b x
  let T3 : ℤ := ∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A a x * A b x * A c x
  have hLHS :
      ∑ a : V, ∑ b : V, ∑ c : V,
          A a b * A a c * A b c *
            ∑ x : V, (1 - (1 - A a x) * (1 - A b x) * (1 - A c x)) =
        3 * T1 - 3 * T2 + T3 := by
    have hexp :
        ∑ a : V, ∑ b : V, ∑ c : V,
            A a b * A a c * A b c *
              ∑ x : V, (1 - (1 - A a x) * (1 - A b x) * (1 - A c x)) =
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A a x)
          + (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A b x)
          + (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A c x)
          - (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A a x * A b x)
          - (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A b x * A c x)
          - (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A c x * A a x)
          + (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A a x * A b x * A c x) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    have hb1 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A b x) = T1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A]
      rw [adjInd_symm G b a]
      ring
    have hc1 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A c x) = T1 := by
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A]
      rw [adjInd_symm G b a, adjInd_symm G c a]
      ring
    have hbc2 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A b x * A c x) = T2 := by
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A]
      rw [adjInd_symm G c a, adjInd_symm G c b]
      ring
    have hca2 : (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, A a b * A a c * A b c * A c x * A a x) = T2 := by
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A]
      rw [adjInd_symm G c b]
      ring
    rw [hexp, hb1, hc1, hbc2, hca2]
    dsimp only [T1, T2, T3]
    ring
  have hRHS :
      ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
          A x u * A x v * A x w *
            (1 - (1 - A u v) * (1 - A u w) * (1 - A v w)) =
        3 * T1 - 3 * T2 + T3 := by
    have hexp :
        ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
            A x u * A x v * A x w *
              (1 - (1 - A u v) * (1 - A u w) * (1 - A v w)) =
          (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v)
          + (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u w)
          + (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A v w)
          - (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v * A u w)
          - (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v * A v w)
          - (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u w * A v w)
          + (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v * A u w * A v w) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    have hr1 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v) = T1 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    have hr2 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u w) = T1 := by
      conv_lhs =>
        arg 2; ext x; arg 2; ext u
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    have hr3 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A v w) = T1 := by
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
        arg 2; ext v
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    have hr4 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v * A u w) = T2 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    have hr5 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v * A v w) = T2 := by
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      dsimp only [A]
      rw [adjInd_symm G v u]
      ring
    have hr6 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u w * A v w) = T2 := by
      conv_lhs =>
        arg 2; ext x; arg 2; ext u
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      dsimp only [A]
      rw [adjInd_symm G v u, adjInd_symm G w u]
      ring
    have hr7 : (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, A x u * A x v * A x w * A u v * A u w * A v w) = T3 := by
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext u
        rw [Finset.sum_comm]
        arg 2; ext v
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A]
      rw [adjInd_symm G x a, adjInd_symm G x b, adjInd_symm G x c]
      ring
    rw [hexp, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
    dsimp only [T1, T2, T3]
    ring
  rw [hLHS, hRHS]

private lemma sum_star_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
        adjInd G x u * adjInd G x v * adjInd G x w *
          (1 - (1 - adjInd G u v) * (1 - adjInd G u w) * (1 - adjInd G v w)) ≤
      ∑ x : V, ((G.degree x : ℤ) ^ 3 - (G.degree x : ℤ)) := by
  let f : V → V → V → V → ℤ := fun x u v w =>
    adjInd G x u * adjInd G x v * adjInd G x w *
      (1 - adjInd G u v) * (1 - adjInd G u w) * (1 - adjInd G v w)
  have hf_nonneg : ∀ x u v w : V, 0 ≤ f x u v w := by
    intro x u v w
    dsimp only [f]
    have h1 : 0 ≤ adjInd G x u := adjInd_nonneg G x u
    have h2 : 0 ≤ adjInd G x v := adjInd_nonneg G x v
    have h3 : 0 ≤ adjInd G x w := adjInd_nonneg G x w
    have h4 : 0 ≤ 1 - adjInd G u v := by linarith [adjInd_le_one G u v]
    have h5 : 0 ≤ 1 - adjInd G u w := by linarith [adjInd_le_one G u w]
    have h6 : 0 ≤ 1 - adjInd G v w := by linarith [adjInd_le_one G v w]
    positivity
  have hsplit :
      ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
          adjInd G x u * adjInd G x v * adjInd G x w *
            (1 - (1 - adjInd G u v) * (1 - adjInd G u w) * (1 - adjInd G v w)) =
        (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, adjInd G x u * adjInd G x v * adjInd G x w) -
          (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, f x u v w) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    dsimp only [f]
    ring
  have hcube :
      ∀ x : V, ∑ u : V, ∑ v : V, ∑ w : V, adjInd G x u * adjInd G x v * adjInd G x w =
        (G.degree x : ℤ) ^ 3 := by
    intro x
    have h1 :
        ∑ u : V, ∑ v : V, ∑ w : V, adjInd G x u * adjInd G x v * adjInd G x w =
          (∑ u : V, adjInd G x u) * (∑ v : V, adjInd G x v) * (∑ w : V, adjInd G x w) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, sum_adjInd]
    ring
  have hdiag :
      ∀ x : V, (G.degree x : ℤ) ≤ ∑ u : V, ∑ v : V, ∑ w : V, f x u v w := by
    intro x
    rw [← sum_adjInd G x]
    refine Finset.sum_le_sum ?_
    intro u _
    have hvw : f x u u u ≤ ∑ v : V, ∑ w : V, f x u v w := by
      have hw : f x u u u ≤ ∑ w : V, f x u u w :=
        Finset.single_le_sum (fun w _ => hf_nonneg x u u w) (Finset.mem_univ u)
      have hv : (∑ w : V, f x u u w) ≤ ∑ v : V, ∑ w : V, f x u v w :=
        Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun w _ => hf_nonneg x u v w)
          (Finset.mem_univ u)
      linarith
    have hfuuu : f x u u u = adjInd G x u := by
      dsimp only [f]
      rw [adjInd_self G u]
      unfold adjInd
      split_ifs <;> ring
    linarith
  rw [hsplit, Finset.sum_sub_distrib]
  have hcube_sum :
      (∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, adjInd G x u * adjInd G x v * adjInd G x w) =
        ∑ x : V, (G.degree x : ℤ) ^ 3 := Finset.sum_congr rfl fun x _ => hcube x
  rw [hcube_sum]
  have hdiag_sum :
      (∑ x : V, (G.degree x : ℤ)) ≤ ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V, f x u v w :=
    Finset.sum_le_sum fun x _ => hdiag x
  linarith

private lemma exists_good_vertex {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V, (triNear G v).card ≤ (G.degree v + 1).choose 3 := by
  have hsumZ :
      6 * ∑ v : V, ((triNear G v).card : ℤ) ≤
        6 * ∑ v : V, (((G.degree v + 1).choose 3 : ℕ) : ℤ) := by
    calc
      6 * ∑ v : V, ((triNear G v).card : ℤ)
          = ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
              adjInd G x u * adjInd G x v * adjInd G x w *
                (1 - (1 - adjInd G u v) * (1 - adjInd G u w) * (1 - adjInd G v w)) := by
            rw [sum_triNear_eq_ordTri, sum_ordTri_eq_star]
      _ ≤ ∑ x : V, ((G.degree x : ℤ) ^ 3 - (G.degree x : ℤ)) := sum_star_le G
      _ = ∑ x : V, 6 * (((G.degree x + 1).choose 3 : ℕ) : ℤ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact (six_mul_choose_three (G.degree x)).symm
      _ = 6 * ∑ x : V, (((G.degree x + 1).choose 3 : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]
  have hsum : ∑ v : V, (triNear G v).card ≤ ∑ v : V, (G.degree v + 1).choose 3 := by
    have hZ : ∑ v : V, ((triNear G v).card : ℤ) ≤
        ∑ v : V, (((G.degree v + 1).choose 3 : ℕ) : ℤ) := by linarith
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hZ
    exact_mod_cast hZ
  by_contra h
  push Not at h
  have hlt : ∑ v : V, (G.degree v + 1).choose 3 < ∑ v : V, (triNear G v).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => h v)
  omega

private lemma step_arith (m k d : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d + 1) :
    k.choose 3 + (m / (d + 1)) * (d + 1).choose 3 + (m % (d + 1)).choose 3 ≤
      ((m + k) / (d + 1)) * (d + 1).choose 3 + ((m + k) % (d + 1)).choose 3 := by
  set D := d + 1 with hD_def
  have hD : 0 < D := by omega
  set q := m / D
  set r := m % D
  have hm : m = D * q + r := (Nat.div_add_mod m D).symm
  have hr_lt : r < D := Nat.mod_lt m hD
  by_cases hr0 : r = 0
  · have hrc : r.choose 3 = 0 := by simp [hr0]
    by_cases hkD : k = D
    · have hmk : m + k = D * (q + 1) + 0 := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdiv : (m + k) / D = q + 1 := by
        rw [hmk, Nat.add_zero, Nat.mul_div_right _ hD]
      have hmod : (m + k) % D = 0 := by
        rw [hmk, Nat.add_zero, Nat.mul_mod_right]
      rw [hdiv, hmod, hrc, hkD]
      simp only [Nat.choose_zero_succ, Nat.add_zero]
      ring_nf
      exact le_rfl
    · have hklt : k < D := by omega
      have hmk : m + k = D * q + k := by omega
      have hdiv : (m + k) / D = q := by
        rw [hmk, Nat.mul_add_div hD, Nat.div_eq_of_lt hklt, Nat.add_zero]
      have hmod : (m + k) % D = k := by
        rw [hmk, Nat.mul_add_mod, Nat.mod_eq_of_lt hklt]
      rw [hdiv, hmod, hrc]
      omega
  · have hr_pos : 0 < r := by omega
    by_cases hrk : r + k < D
    · have hmk : m + k = D * q + (r + k) := by omega
      have hdiv : (m + k) / D = q := by
        rw [hmk, Nat.mul_add_div hD, Nat.div_eq_of_lt hrk, Nat.add_zero]
      have hmod : (m + k) % D = r + k := by
        rw [hmk, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk]
      have hc := Audit.A3446.prove_claim_2 k r (r + k) (by omega) hr_pos (by omega) (by omega)
      have hsub : k + r - (r + k) = 0 := by omega
      rw [hsub] at hc
      simp only [Nat.choose_zero_succ, Nat.add_zero] at hc
      rw [hdiv, hmod]
      omega
    · have hrk_ge : D ≤ r + k := by omega
      have hrem_lt : r + k - D < D := by omega
      have hmk : m + k = D * (q + 1) + (r + k - D) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdiv : (m + k) / D = q + 1 := by
        rw [hmk, Nat.mul_add_div hD, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      have hmod : (m + k) % D = r + k - D := by
        rw [hmk, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hc := Audit.A3446.prove_claim_2 k r D (by omega) hr_pos (by omega) (by omega)
      have hsub : k + r - D = r + k - D := by omega
      rw [hsub] at hc
      rw [hdiv, hmod, Nat.add_mul, Nat.one_mul]
      omega

private lemma bound_general (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (_hcard : Fintype.card V = n)
      (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ d) →
      (G.cliqueFinset 3).card ≤ (n / (d + 1)) * (d + 1).choose 3 + (n % (d + 1)).choose 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard d G _ hdeg
    by_cases hn : n = 0
    · subst hn
      have hempty : G.cliqueFinset 3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
        have hle : t.card ≤ Fintype.card V := Finset.card_le_univ t
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hpos : 0 < Fintype.card V := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp hpos
      rcases exists_good_vertex G with ⟨v, hv⟩
      set S : Finset V := closedNbr G v
      set k : ℕ := G.degree v + 1
      have hScard : S.card = k := card_closedNbr G v
      have hk1 : 1 ≤ k := by omega
      have hkd : k ≤ d + 1 := by
        have := hdeg v
        omega
      have hk_le_n : k ≤ n := by
        have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
        omega
      let U : Type := {u : V // u ∉ S}
      let G' : SimpleGraph U := SimpleGraph.comap Subtype.val G
      have hUcard : Fintype.card U = n - k := by
        have h1 : Fintype.card U = (Finset.univ.filter (fun u : V => u ∉ S)).card :=
          Fintype.card_subtype (fun u : V => u ∉ S)
        have h2 : Finset.univ.filter (fun u : V => u ∉ S) = Finset.univ \ S := by
          ext u; simp
        rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hScard]
      have hdeg' : ∀ u : U, G'.degree u ≤ d := by
        intro u
        have hinj : (G'.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            G.neighborFinset u.1 := by
          intro w hw
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
            SimpleGraph.mem_neighborFinset] at hw ⊢
          rcases hw with ⟨w', hw', rfl⟩
          exact hw'
        have hle : G'.degree u ≤ G.degree u.1 := by
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          calc
            (G'.neighborFinset u).card
                = ((G'.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                  (Finset.card_map _).symm
            _ ≤ (G.neighborFinset u.1).card := Finset.card_le_card hinj
        exact le_trans hle (hdeg u.1)
      have hsplit_tri :
          (G.cliqueFinset 3).card = (triNear G v).card + (G'.cliqueFinset 3).card := by
        have hpart :=
          (Finset.card_filter_add_card_filter_not (s := G.cliqueFinset 3)
            (p := fun t => ∃ u ∈ t, u ∈ S)).symm
        rw [hpart]
        congr 1
        refine (Finset.card_bij
          (fun t' (_ht' : t' ∈ G'.cliqueFinset 3) =>
            t'.map ⟨Subtype.val, Subtype.val_injective⟩)
          ?_ ?_ ?_).symm
        · intro t' ht'
          rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht'
          rcases ht' with ⟨hclique', hcard'⟩
          rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
              Finset.mem_coe] at hx hy
            rcases hx with ⟨x', hx', rfl⟩
            rcases hy with ⟨y', hy', rfl⟩
            have hne : x' ≠ y' := fun hEq => hxy (congrArg Subtype.val hEq)
            exact hclique' hx' hy' hne
          · rw [Finset.card_map, hcard']
          · rintro ⟨u, hu, huS⟩
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu
            rcases hu with ⟨u', _, rfl⟩
            exact u'.2 huS
        · intro t1 _ t2 _ hEq
          exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
        · intro t ht
          rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
          rcases ht with ⟨⟨hclique, hcardt⟩, hdisj⟩
          push Not at hdisj
          let t' : Finset U := Finset.univ.filter (fun u : U => u.1 ∈ t)
          have hmap : t'.map ⟨Subtype.val, Subtype.val_injective⟩ = t := by
            ext x
            simp only [t', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨u, hu, rfl⟩
              exact hu
            · intro hx
              exact ⟨⟨x, hdisj x hx⟩, hx, rfl⟩
          refine ⟨t', ?_, hmap⟩
          rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
          refine ⟨?_, ?_⟩
          · intro x' hx' y' hy' hne
            simp only [t', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx' hy'
            exact hclique hx' hy' (fun hEq => hne (Subtype.ext hEq))
          · rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, hcardt]
      have hIH := ih (n - k) (by omega) hUcard d G' hdeg'
      have harith := step_arith (n - k) k d hk1 hkd
      have hnk : n - k + k = n := by omega
      rw [hnk] at harith
      omega

theorem solution : Audit.A3446.claim_3 := by
  intro n d _ _ G _ hdeg
  exact bound_general n (Fintype.card_fin n) d G hdeg

end Sub.S6197
