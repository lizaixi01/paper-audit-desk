import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9357

open Finset SimpleGraph Audit.A7603
open scoped Classical

lemma pot_le_dist {V : Type} {G : SimpleGraph V} (hconn : G.Connected)
    (f : V → ℤ) (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) (a b : V) :
    |f a - f b| ≤ (G.dist a b : ℤ) := by
  have key : ∀ {x y : V} (p : G.Walk x y), |f x - f y| ≤ (p.length : ℤ) := by
    intro x y p
    induction p with
    | nil => simp
    | cons h p ih =>
      have h1 := hf _ _ h
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      calc |f _ - f _| ≤ |f _ - f _| + |f _ - f _| := abs_sub_le _ _ _
        _ ≤ 1 + (p.length : ℤ) := add_le_add h1 ih
        _ = (p.length : ℤ) + 1 := by ring
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  rw [← hp]
  exact key p
lemma adj_dist_le_one {V : Type} {G : SimpleGraph V} (hconn : G.Connected)
    {x y z : V} (h : G.Adj y z) : |(G.dist x y : ℤ) - (G.dist x z : ℤ)| ≤ 1 := by
  have h1 : G.dist x y ≤ G.dist x z + 1 := by
    calc G.dist x y ≤ G.dist x z + G.dist z y := hconn.dist_triangle
      _ ≤ G.dist x z + 1 := by
        have := SimpleGraph.dist_le (Walk.cons h.symm Walk.nil)
        simp at this
        omega
  have h2 : G.dist x z ≤ G.dist x y + 1 := by
    calc G.dist x z ≤ G.dist x y + G.dist y z := hconn.dist_triangle
      _ ≤ G.dist x y + 1 := by
        have := SimpleGraph.dist_le (Walk.cons h Walk.nil)
        simp at this
        omega
  rw [abs_le]
  constructor <;> omega

theorem prove_claim_9 : Audit.A7603.claim_9 := by
  intro q a Q u hq ha htree G H hG hH
  have hQconn : Q.Connected := htree.connected
  -- adjacency characterisations
  have adjG_inl_inl : ∀ x y : Fin q,
      G.Adj (Sum.inl x) (Sum.inl y) ↔ Q.Adj x y := by
    intro x y; rw [hG]; exact Iff.rfl
  have adjH_inl_inl : ∀ x y : Fin q,
      H.Adj (Sum.inl x) (Sum.inl y) ↔ Q.Adj x y := by
    intro x y; rw [hH]; exact Iff.rfl
  have adjG_inl_nd : ∀ x : Fin q,
      G.Adj (Sum.inl x) (Sum.inr none) ↔ x = u := by
    intro x; simp [hG, graftRel]
  have adjG_nd_inl : ∀ x : Fin q,
      G.Adj (Sum.inr none) (Sum.inl x) ↔ x = u := by
    intro x; simp [hG, graftRel]
  have adjG_inl_leaf : ∀ (x : Fin q) (i : Fin a),
      G.Adj (Sum.inl x) (Sum.inr (some i)) ↔ False := by
    intro x i; simp [hG, graftRel]
  have adjG_leaf_inl : ∀ (i : Fin a) (x : Fin q),
      G.Adj (Sum.inr (some i)) (Sum.inl x) ↔ False := by
    intro i x; simp [hG, graftRel]
  have adjG_nd_leaf : ∀ i : Fin a,
      G.Adj (Sum.inr none) (Sum.inr (some i)) := by
    intro i; simp [hG, graftRel]
  have adjG_leaf_nd : ∀ i : Fin a,
      G.Adj (Sum.inr (some i)) (Sum.inr none) := by
    intro i; simp [hG, graftRel]
  have adjG_nd_nd : G.Adj (Sum.inr none : Graft q a) (Sum.inr none) ↔ False := by
    simp [hG, graftRel]
  have adjG_leaf_leaf : ∀ i j : Fin a,
      G.Adj (Sum.inr (some i)) (Sum.inr (some j)) ↔ False := by
    intro i j; simp [hG, graftRel]
  have adjH_inl_nd : ∀ x : Fin q,
      H.Adj (Sum.inl x) (Sum.inr none) ↔ x = u := by
    intro x; simp [hH, graftRel]
  have adjH_nd_inl : ∀ x : Fin q,
      H.Adj (Sum.inr none) (Sum.inl x) ↔ x = u := by
    intro x; simp [hH, graftRel]
  have adjH_inl_leaf : ∀ (x : Fin q) (i : Fin a),
      H.Adj (Sum.inl x) (Sum.inr (some i)) ↔ x = u := by
    intro x i; simp [hH, graftRel]
  have adjH_leaf_inl : ∀ (i : Fin a) (x : Fin q),
      H.Adj (Sum.inr (some i)) (Sum.inl x) ↔ x = u := by
    intro i x; simp [hH, graftRel]
  have adjH_nd_leaf : ∀ i : Fin a,
      H.Adj (Sum.inr none) (Sum.inr (some i)) ↔ False := by
    intro i; simp [hH, graftRel]
  have adjH_leaf_nd : ∀ i : Fin a,
      H.Adj (Sum.inr (some i)) (Sum.inr none) ↔ False := by
    intro i; simp [hH, graftRel]
  have adjH_nd_nd : H.Adj (Sum.inr none : Graft q a) (Sum.inr none) ↔ False := by
    simp [hH, graftRel]
  have adjH_leaf_leaf : ∀ i j : Fin a,
      H.Adj (Sum.inr (some i)) (Sum.inr (some j)) ↔ False := by
    intro i j; simp [hH, graftRel]
  -- connectedness of both grafts
  have connG : G.Connected := by
    have hreach : ∀ v : Graft q a, G.Reachable v (Sum.inl u) := by
      intro v
      cases v with
      | inl x =>
        obtain ⟨p, _⟩ := hQconn.exists_walk_length_eq_dist x u
        exact ⟨p.map ⟨Sum.inl, fun {x y} h => (adjG_inl_inl x y).mpr h⟩⟩
      | inr t =>
        cases t with
        | none =>
          exact ⟨Walk.cons ((adjG_nd_inl u).mpr rfl) Walk.nil⟩
        | some i =>
          exact ⟨Walk.cons (adjG_leaf_nd i)
            (Walk.cons ((adjG_nd_inl u).mpr rfl) Walk.nil)⟩
    haveI : Nonempty (Graft q a) := ⟨Sum.inl u⟩
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  have connH : H.Connected := by
    have hreach : ∀ v : Graft q a, H.Reachable v (Sum.inl u) := by
      intro v
      cases v with
      | inl x =>
        obtain ⟨p, _⟩ := hQconn.exists_walk_length_eq_dist x u
        exact ⟨p.map ⟨Sum.inl, fun {x y} h => (adjH_inl_inl x y).mpr h⟩⟩
      | inr t =>
        cases t with
        | none =>
          exact ⟨Walk.cons ((adjH_nd_inl u).mpr rfl) Walk.nil⟩
        | some i =>
          exact ⟨Walk.cons ((adjH_leaf_inl i u).mpr rfl) Walk.nil⟩
    haveI : Nonempty (Graft q a) := ⟨Sum.inl u⟩
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  -- eccentricity of u in Q and a far vertex
  set D := ecc Q u with hD
  have hdist_le_D : ∀ z : Fin q, Q.dist u z ≤ D := by
    intro z
    unfold ecc at hD
    rw [hD]
    exact Finset.le_sup (Finset.mem_univ z)
  obtain ⟨zfar, _, hzfar⟩ := Finset.exists_mem_eq_sup Finset.univ
    (⟨u, Finset.mem_univ u⟩ : Finset.univ.Nonempty) (Q.dist u)
  have hzfarD : Q.dist u zfar = D := by
    unfold ecc at hD
    rw [hD, hzfar]
  have hD1 : 1 ≤ D := by
    obtain ⟨z, hz⟩ : ∃ z : Fin q, z ≠ u := by
      by_cases hu : u.val = 0
      · exact ⟨⟨1, by omega⟩, by
          intro hcontra
          have hval := congrArg Fin.val hcontra
          simp [hu] at hval⟩
      · exact ⟨⟨0, by omega⟩, by
          intro hcontra
          have hval := congrArg Fin.val hcontra
          simp at hval
          exact hu hval.symm⟩
    have hpos : 0 < Q.dist u z := by
      obtain ⟨p, hp⟩ := hQconn.exists_walk_length_eq_dist u z
      by_contra hzero
      have hlen : p.length = 0 := by omega
      cases p with
      | nil => exact hz rfl
      | cons h p => simp at hlen
    exact le_trans hpos (hdist_le_D z)
  -- distance upper bounds via lifted walks
  have dist_inl_le_G : ∀ x y : Fin q,
      G.dist (Sum.inl x) (Sum.inl y) ≤ Q.dist x y := by
    intro x y
    obtain ⟨p, hp⟩ := hQconn.exists_walk_length_eq_dist x y
    have := SimpleGraph.dist_le
      (p.map ⟨Sum.inl, fun {x y} h => (adjG_inl_inl x y).mpr h⟩)
    rwa [Walk.length_map, hp] at this
  have dist_inl_le_H : ∀ x y : Fin q,
      H.dist (Sum.inl x) (Sum.inl y) ≤ Q.dist x y := by
    intro x y
    obtain ⟨p, hp⟩ := hQconn.exists_walk_length_eq_dist x y
    have := SimpleGraph.dist_le
      (p.map ⟨Sum.inl, fun {x y} h => (adjH_inl_inl x y).mpr h⟩)
    rwa [Walk.length_map, hp] at this
  have dist_edge_G : ∀ {v w : Graft q a}, G.Adj v w → G.dist v w ≤ 1 := by
    intro v w h
    have := SimpleGraph.dist_le (Walk.cons h Walk.nil)
    simpa using this
  have dist_edge_H : ∀ {v w : Graft q a}, H.Adj v w → H.dist v w ≤ 1 := by
    intro v w h
    have := SimpleGraph.dist_le (Walk.cons h Walk.nil)
    simpa using this
  -- potentials for distance lower bounds in G
  set f2 : Graft q a → ℤ := fun y => match y with
    | Sum.inl z => (Q.dist u z : ℤ)
    | Sum.inr none => -1
    | Sum.inr (some _) => -2 with hf2def
  have hf2 : ∀ p r, G.Adj p r → |f2 p - f2 r| ≤ 1 := by
    intro p r hadj
    cases p with
    | inl x =>
      cases r with
      | inl y =>
        have hxy : Q.Adj x y := (adjG_inl_inl x y).mp hadj
        simpa [hf2def] using adj_dist_le_one hQconn hxy (x := u)
      | inr t =>
        cases t with
        | none =>
          have hx : x = u := (adjG_inl_nd x).mp hadj
          subst hx
          simp [hf2def]
        | some i => exact absurd hadj (by simp [adjG_inl_leaf])
    | inr t =>
      cases t with
      | none =>
        cases r with
        | inl y =>
          have hy : y = u := (adjG_nd_inl y).mp hadj
          subst hy
          simp [hf2def]
        | inr s =>
          cases s with
          | none => exact absurd hadj (by simp [adjG_nd_nd])
          | some i => simp [hf2def]
      | some i =>
        cases r with
        | inl y => exact absurd hadj (by simp [adjG_leaf_inl])
        | inr s =>
          cases s with
          | none => simp [hf2def]
          | some j => exact absurd hadj (by simp [adjG_leaf_leaf])
  have distG_ge_f2 : ∀ p r, |f2 p - f2 r| ≤ (G.dist p r : ℤ) :=
    fun p r => pot_le_dist connG f2 hf2 p r
  -- eccentricity bounds
  have ecc_le_of : ∀ (F : SimpleGraph (Graft q a)) (v : Graft q a) (B : ℕ),
      (∀ y, F.dist v y ≤ B) → ecc F v ≤ B := by
    intro F v B hB
    unfold ecc
    exact Finset.sup_le (fun y _ => hB y)
  have ecc_ge_of : ∀ (F : SimpleGraph (Graft q a)) (v y : Graft q a) (B : ℕ),
      B ≤ F.dist v y → B ≤ ecc F v := by
    intro F v y B hB
    unfold ecc
    exact le_trans hB (Finset.le_sup (Finset.mem_univ y))
  have eccH_nd : ecc H (Sum.inr none) ≤ D + 1 := by
    apply ecc_le_of
    intro y
    cases y with
    | inl z =>
      calc H.dist (Sum.inr none) (Sum.inl z)
          ≤ H.dist (Sum.inr none) (Sum.inl u) +
            H.dist (Sum.inl u) (Sum.inl z) := connH.dist_triangle
        _ ≤ 1 + D := by
          have h1 := dist_edge_H ((adjH_nd_inl u).mpr rfl)
          have h2 := le_trans (dist_inl_le_H u z) (hdist_le_D z)
          omega
        _ = D + 1 := by omega
    | inr t =>
      cases t with
      | none => simp [hD1]
      | some i =>
        calc H.dist (Sum.inr none) (Sum.inr (some i))
            ≤ H.dist (Sum.inr none) (Sum.inl u) +
              H.dist (Sum.inl u) (Sum.inr (some i)) := connH.dist_triangle
          _ ≤ D + 1 := by
            have h1 := dist_edge_H ((adjH_nd_inl u).mpr rfl)
            have h2 := dist_edge_H ((adjH_inl_leaf u i).mpr rfl)
            omega
  have eccH_leaf : ∀ i : Fin a, ecc H (Sum.inr (some i)) ≤ D + 1 := by
    intro i
    apply ecc_le_of
    intro y
    cases y with
    | inl z =>
      calc H.dist (Sum.inr (some i)) (Sum.inl z)
          ≤ H.dist (Sum.inr (some i)) (Sum.inl u) +
            H.dist (Sum.inl u) (Sum.inl z) := connH.dist_triangle
        _ ≤ D + 1 := by
          have h1 := dist_edge_H ((adjH_leaf_inl i u).mpr rfl)
          have h2 := le_trans (dist_inl_le_H u z) (hdist_le_D z)
          omega
    | inr t =>
      cases t with
      | none =>
        calc H.dist (Sum.inr (some i)) (Sum.inr none)
            ≤ H.dist (Sum.inr (some i)) (Sum.inl u) +
              H.dist (Sum.inl u) (Sum.inr none) := connH.dist_triangle
          _ ≤ D + 1 := by
            have h1 := dist_edge_H ((adjH_leaf_inl i u).mpr rfl)
            have h2 := dist_edge_H ((adjH_inl_nd u).mpr rfl)
            omega
      | some j =>
        calc H.dist (Sum.inr (some i)) (Sum.inr (some j))
            ≤ H.dist (Sum.inr (some i)) (Sum.inl u) +
              H.dist (Sum.inl u) (Sum.inr (some j)) := connH.dist_triangle
          _ ≤ D + 1 := by
            have h1 := dist_edge_H ((adjH_leaf_inl i u).mpr rfl)
            have h2 := dist_edge_H ((adjH_inl_leaf u j).mpr rfl)
            omega
  have eccH_u : ecc H (Sum.inl u) ≤ D := by
    apply ecc_le_of
    intro y
    cases y with
    | inl z => exact le_trans (dist_inl_le_H u z) (hdist_le_D z)
    | inr t =>
      cases t with
      | none =>
        have h1 := dist_edge_H ((adjH_inl_nd u).mpr rfl)
        omega
      | some i =>
        have h1 := dist_edge_H ((adjH_inl_leaf u i).mpr rfl)
        omega
  have eccG_nd : D + 1 ≤ ecc G (Sum.inr none) := by
    apply ecc_ge_of G (Sum.inr none) (Sum.inl zfar)
    have h := distG_ge_f2 (Sum.inr none) (Sum.inl zfar)
    have hv : f2 (Sum.inl zfar) = (D : ℤ) := by simp [hf2def, hzfarD]
    rw [hv] at h
    have habs : |(f2 (Sum.inr none) : ℤ) - (D : ℤ)| = (D : ℤ) + 1 := by
      simp only [hf2def]
      rw [abs_of_nonpos (by omega : (-1 : ℤ) - (D : ℤ) ≤ 0)]
      ring
    rw [habs] at h
    omega
  have eccG_leaf : ∀ i : Fin a, D + 2 ≤ ecc G (Sum.inr (some i)) := by
    intro i
    apply ecc_ge_of G (Sum.inr (some i)) (Sum.inl zfar)
    have h := distG_ge_f2 (Sum.inr (some i)) (Sum.inl zfar)
    have hv : f2 (Sum.inl zfar) = (D : ℤ) := by simp [hf2def, hzfarD]
    rw [hv] at h
    have habs : |(f2 (Sum.inr (some i)) : ℤ) - (D : ℤ)| = (D : ℤ) + 2 := by
      simp only [hf2def]
      rw [abs_of_nonpos (by omega : (-2 : ℤ) - (D : ℤ) ≤ 0)]
      ring
    rw [habs] at h
    omega
  have eccG_u_D : D ≤ ecc G (Sum.inl u) := by
    apply ecc_ge_of G (Sum.inl u) (Sum.inl zfar)
    have h := distG_ge_f2 (Sum.inl u) (Sum.inl zfar)
    simp [hf2def, hzfarD] at h
    omega
  have eccG_u_2 : 2 ≤ ecc G (Sum.inl u) := by
    obtain ⟨i⟩ : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
    apply ecc_ge_of G (Sum.inl u) (Sum.inr (some i))
    have h := distG_ge_f2 (Sum.inl u) (Sum.inr (some i))
    simp [hf2def] at h
    omega
  have eccH_inl_le : ∀ x : Fin q, ecc H (Sum.inl x) ≤ ecc G (Sum.inl x) := by
    intro x
    -- potential based at x
    set f1 : Graft q a → ℤ := fun y => match y with
      | Sum.inl z => (Q.dist x z : ℤ)
      | Sum.inr none => (Q.dist x u : ℤ) + 1
      | Sum.inr (some _) => (Q.dist x u : ℤ) + 2 with hf1def
    have hf1 : ∀ p r, G.Adj p r → |f1 p - f1 r| ≤ 1 := by
      intro p r hadj
      cases p with
      | inl y =>
        cases r with
        | inl z =>
          have hyz : Q.Adj y z := (adjG_inl_inl y z).mp hadj
          simpa [hf1def] using adj_dist_le_one hQconn hyz (x := x)
        | inr t =>
          cases t with
          | none =>
            have hy : y = u := (adjG_inl_nd y).mp hadj
            subst hy
            simp [hf1def]
          | some i => exact absurd hadj (by simp [adjG_inl_leaf])
      | inr t =>
        cases t with
        | none =>
          cases r with
          | inl z =>
            have hz : z = u := (adjG_nd_inl z).mp hadj
            subst hz
            simp [hf1def]
          | inr s =>
            cases s with
            | none => exact absurd hadj (by simp [adjG_nd_nd])
            | some i => simp [hf1def]
        | some i =>
          cases r with
          | inl z => exact absurd hadj (by simp [adjG_leaf_inl])
          | inr s =>
            cases s with
            | none => simp [hf1def]
            | some j => exact absurd hadj (by simp [adjG_leaf_leaf])
    have hdistG : ∀ y, |f1 (Sum.inl x) - f1 y| ≤ (G.dist (Sum.inl x) y : ℤ) :=
      fun y => pot_le_dist connG f1 hf1 (Sum.inl x) y
    have hfx : f1 (Sum.inl x) = 0 := by simp [hf1def]
    apply ecc_le_of
    intro y
    apply ecc_ge_of G (Sum.inl x) y
    cases y with
    | inl z =>
      have hlow := hdistG (Sum.inl z)
      rw [hfx] at hlow
      have hv : f1 (Sum.inl z) = (Q.dist x z : ℤ) := by simp [hf1def]
      rw [hv] at hlow
      simp at hlow
      exact le_trans (dist_inl_le_H x z) (by omega)
    | inr t =>
      cases t with
      | none =>
        have hlow := hdistG (Sum.inr none)
        rw [hfx] at hlow
        have hv : f1 (Sum.inr none) = (Q.dist x u : ℤ) + 1 := by simp [hf1def]
        rw [hv] at hlow
        have hup : H.dist (Sum.inl x) (Sum.inr none) ≤ Q.dist x u + 1 := by
          calc H.dist (Sum.inl x) (Sum.inr none)
              ≤ H.dist (Sum.inl x) (Sum.inl u) +
                H.dist (Sum.inl u) (Sum.inr none) := connH.dist_triangle
            _ ≤ Q.dist x u + 1 := by
              have h1 := dist_inl_le_H x u
              have h2 := dist_edge_H ((adjH_inl_nd u).mpr rfl)
              omega
        have habs : |(0 : ℤ) - ((Q.dist x u : ℤ) + 1)| = (Q.dist x u : ℤ) + 1 := by
          rw [abs_of_nonpos (by omega)]; ring
        rw [habs] at hlow
        omega
      | some i =>
        have hlow := hdistG (Sum.inr (some i))
        rw [hfx] at hlow
        have hv : f1 (Sum.inr (some i)) = (Q.dist x u : ℤ) + 2 := by
          simp [hf1def]
        rw [hv] at hlow
        have hup : H.dist (Sum.inl x) (Sum.inr (some i)) ≤ Q.dist x u + 1 := by
          calc H.dist (Sum.inl x) (Sum.inr (some i))
              ≤ H.dist (Sum.inl x) (Sum.inl u) +
                H.dist (Sum.inl u) (Sum.inr (some i)) := connH.dist_triangle
            _ ≤ Q.dist x u + 1 := by
              have h1 := dist_inl_le_H x u
              have h2 := dist_edge_H ((adjH_inl_leaf u i).mpr rfl)
              omega
        have habs : |(0 : ℤ) - ((Q.dist x u : ℤ) + 2)| = (Q.dist x u : ℤ) + 2 := by
          rw [abs_of_nonpos (by omega)]; ring
        rw [habs] at hlow
        omega
  -- degrees
  have degG_inl : ∀ x : Fin q,
      G.degree (Sum.inl x) = Q.degree x + (if x = u then 1 else 0) := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl x) =
        (Q.neighborFinset x).image Sum.inl ∪
          (if x = u then {Sum.inr none} else ∅) := by
      ext y
      cases y with
      | inl z =>
        simp only [mem_neighborFinset, adjG_inl_inl, mem_union, mem_image]
        constructor
        · intro h; exact Or.inl ⟨z, h, rfl⟩
        · rintro (⟨z', hz', hzz⟩ | h)
          · injection hzz with hzz
            subst hzz
            exact hz'
          · by_cases hx : x = u <;> simp [hx] at h
      | inr t =>
        cases t with
        | none =>
          by_cases hx : x = u <;> simp [hx, adjG_inl_nd]
        | some i =>
          by_cases hx : x = u <;> simp [hx, adjG_inl_leaf]
    rw [hset, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
      card_neighborFinset_eq_degree]
    · by_cases hx : x = u <;> simp [hx]
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy1
      by_cases hx : x = u <;> simp [hx] at hy2
  have degH_inl : ∀ x : Fin q,
      H.degree (Sum.inl x) = Q.degree x + (if x = u then a + 1 else 0) := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (Sum.inl x) =
        (Q.neighborFinset x).image Sum.inl ∪
          (if x = u then Finset.univ.image Sum.inr else ∅) := by
      ext y
      cases y with
      | inl z =>
        simp only [mem_neighborFinset, adjH_inl_inl, mem_union, mem_image]
        constructor
        · intro h; exact Or.inl ⟨z, h, rfl⟩
        · rintro (⟨z', hz', hzz⟩ | h)
          · injection hzz with hzz
            subst hzz
            exact hz'
          · by_cases hx : x = u <;> simp [hx] at h
      | inr t =>
        by_cases hx : x = u
        · cases t with
          | none => simp [hx, adjH_inl_nd]
          | some i => simp [hx, adjH_inl_leaf]
        · cases t with
          | none => simp [hx, adjH_inl_nd]
          | some i => simp [hx, adjH_inl_leaf]
    rw [hset, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
      card_neighborFinset_eq_degree]
    · by_cases hx : x = u
      · simp [hx, card_image_of_injective _ Sum.inr_injective]
      · simp [hx]
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy1
      by_cases hx : x = u <;> simp [hx] at hy2
  have degG_nd : G.degree (Sum.inr none) = a + 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inr none) =
        {Sum.inl u} ∪ Finset.univ.image (fun i : Fin a => Sum.inr (some i)) := by
      ext y
      cases y with
      | inl z => simp [adjG_nd_inl]
      | inr t =>
        cases t with
        | none => simp [adjG_nd_nd]
        | some i => simp [adjG_nd_leaf]
    rw [hset, card_union_of_disjoint]
    · have hinj : Function.Injective (fun i : Fin a => (Sum.inr (some i) : Graft q a)) := by
        intro i j h
        simpa using h
      simp only [card_singleton, card_image_of_injective _ hinj, card_univ,
        Fintype.card_fin]
      omega
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp at hy1
      subst hy1
      simp at hy2
  have degH_nd : H.degree (Sum.inr none) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (Sum.inr none) = {Sum.inl u} := by
      ext y
      cases y with
      | inl z => simp [adjH_nd_inl]
      | inr t =>
        cases t with
        | none => simp [adjH_nd_nd]
        | some i => simp [adjH_nd_leaf]
    rw [hset]
    simp
  have degG_leaf : ∀ i : Fin a, G.degree (Sum.inr (some i)) = 1 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inr (some i)) = {Sum.inr none} := by
      ext y
      cases y with
      | inl z => simp [adjG_leaf_inl]
      | inr t =>
        cases t with
        | none => simp [adjG_leaf_nd]
        | some j => simp [adjG_leaf_leaf]
    rw [hset]
    simp
  have degH_leaf : ∀ i : Fin a, H.degree (Sum.inr (some i)) = 1 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (Sum.inr (some i)) = {Sum.inl u} := by
      ext y
      cases y with
      | inl z => simp [adjH_leaf_inl]
      | inr t =>
        cases t with
        | none => simp [adjH_leaf_nd]
        | some j => simp [adjH_leaf_leaf]
    rw [hset]
    simp
    -- term bounds
  have hdegQu : 1 ≤ Q.degree u := by
    obtain ⟨z, hz⟩ : ∃ z : Fin q, z ≠ u := by
      by_cases hu : u.val = 0
      · exact ⟨⟨1, by omega⟩, by
          intro hcontra
          have hval := congrArg Fin.val hcontra
          simp [hu] at hval⟩
      · exact ⟨⟨0, by omega⟩, by
          intro hcontra
          have hval := congrArg Fin.val hcontra
          simp at hval
          exact hu hval.symm⟩
    obtain ⟨p, hp⟩ := hQconn.exists_walk_length_eq_dist u z
    obtain ⟨w, hw⟩ : ∃ w, Q.Adj u w := by
      cases p with
      | nil => exact absurd rfl hz
      | cons h p => exact ⟨_, h⟩
    have hmem : w ∈ Q.neighborFinset u := by
      rw [mem_neighborFinset]
      exact hw
    have hcard := Finset.card_pos.mpr ⟨w, hmem⟩
    rwa [card_neighborFinset_eq_degree] at hcard
  have hterm_inl_ne : ∀ x : Fin q, x ≠ u →
      ecc H (Sum.inl x) * H.degree (Sum.inl x) ≤
        ecc G (Sum.inl x) * G.degree (Sum.inl x) := by
    intro x hx
    rw [degG_inl x, degH_inl x]
    simp [hx]
    exact Nat.mul_le_mul_right _ (eccH_inl_le x)
  have hterm_u : ecc H (Sum.inl u) * H.degree (Sum.inl u) ≤
      ecc G (Sum.inl u) * G.degree (Sum.inl u) + a * D := by
    rw [degG_inl u, degH_inl u]
    simp only [eq_self_iff_true, if_true]
    by_cases hDcase : 2 ≤ D
    · have h1 : ecc H (Sum.inl u) * (Q.degree u + (a + 1)) ≤
          D * (Q.degree u + (a + 1)) :=
        Nat.mul_le_mul_right _ eccH_u
      have h2 : D * (Q.degree u + 1) ≤
          ecc G (Sum.inl u) * (Q.degree u + 1) :=
        Nat.mul_le_mul_right _ eccG_u_D
      have hexp1 : D * (Q.degree u + (a + 1)) =
          D * (Q.degree u + 1) + D * a := by ring
      have hcomm : a * D = D * a := Nat.mul_comm a D
      omega
    · have hDeq : D = 1 := by omega
      have haD : a * D = a := by rw [hDeq]; ring
      have eccH_u1 : ecc H (Sum.inl u) ≤ 1 := by omega
      have h1 : ecc H (Sum.inl u) * (Q.degree u + (a + 1)) ≤
          1 * (Q.degree u + (a + 1)) :=
        Nat.mul_le_mul_right _ eccH_u1
      have h2 : 2 * (Q.degree u + 1) ≤
          ecc G (Sum.inl u) * (Q.degree u + 1) :=
        Nat.mul_le_mul_right _ eccG_u_2
      nlinarith [h1, h2, hdegQu, ha, haD]
  have hterm_nd : ecc H (Sum.inr none) * H.degree (Sum.inr none) +
        a * (D + 1) ≤
      ecc G (Sum.inr none) * G.degree (Sum.inr none) := by
    rw [degG_nd, degH_nd]
    have h1 : ecc H (Sum.inr none) * 1 ≤ (D + 1) * 1 :=
      Nat.mul_le_mul_right _ eccH_nd
    have h2 : (D + 1) * (a + 1) ≤ ecc G (Sum.inr none) * (a + 1) :=
      Nat.mul_le_mul_right _ eccG_nd
    have hexp : (D + 1) * (a + 1) = (D + 1) * 1 + a * (D + 1) := by ring
    omega
  have hterm_leaf : ∀ i : Fin a,
      ecc H (Sum.inr (some i)) * H.degree (Sum.inr (some i)) + 1 ≤
        ecc G (Sum.inr (some i)) * G.degree (Sum.inr (some i)) := by
    intro i
    rw [degG_leaf i, degH_leaf i]
    have h1 := eccH_leaf i
    have h2 := eccG_leaf i
    nlinarith [h1, h2]
  -- assemble the sums
  have hsplit : ∀ F : SimpleGraph (Graft q a),
      xi F = (∑ x : Fin q, ecc F (Sum.inl x) * F.degree (Sum.inl x)) +
        ecc F (Sum.inr none) * F.degree (Sum.inr none) +
        ∑ i : Fin a, ecc F (Sum.inr (some i)) * F.degree (Sum.inr (some i)) := by
    intro F
    calc xi F = ∑ v : Graft q a, ecc F v * F.degree v :=
          Finset.sum_congr rfl (fun v _ => Nat.mul_comm _ _)
      _ = (∑ x : Fin q, ecc F (Sum.inl x) * F.degree (Sum.inl x)) +
            ecc F (Sum.inr none) * F.degree (Sum.inr none) +
            ∑ i : Fin a, ecc F (Sum.inr (some i)) * F.degree (Sum.inr (some i)) := by
          rw [Fintype.sum_sum_type, Fintype.sum_option]
          ring
  rw [hsplit H, hsplit G]
  have hsum_inl : (∑ x : Fin q, ecc H (Sum.inl x) * H.degree (Sum.inl x)) ≤
      (∑ x : Fin q, ecc G (Sum.inl x) * G.degree (Sum.inl x)) + a * D := by
    have h1 := Finset.sum_le_sum (s := Finset.univ \ {u})
      (fun x hx => hterm_inl_ne x (by
        have hx2 : x ∉ ({u} : Finset (Fin q)) := (Finset.mem_sdiff.mp hx).2
        simpa using hx2))
    have hsplitH := Finset.sum_eq_sum_sdiff_singleton_add (s := Finset.univ)
      (i := u) (Finset.mem_univ u)
      (f := fun x => ecc H (Sum.inl x) * H.degree (Sum.inl x))
    have hsplitG := Finset.sum_eq_sum_sdiff_singleton_add (s := Finset.univ)
      (i := u) (Finset.mem_univ u)
      (f := fun x => ecc G (Sum.inl x) * G.degree (Sum.inl x))
    omega
  have hsum_leaf : (∑ i : Fin a,
        ecc H (Sum.inr (some i)) * H.degree (Sum.inr (some i))) + a ≤
      ∑ i : Fin a, ecc G (Sum.inr (some i)) * G.degree (Sum.inr (some i)) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hterm_leaf i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hrel : a * (D + 1) = a * D + a := by ring
  omega

end Sub.S9357
