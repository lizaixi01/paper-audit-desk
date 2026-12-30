import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11123

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

abbrev LuSide (m : ℕ) := Fin 2 ⊕ (Fin 6 × Fin m)

-- A vertex on the large side has only two neighbors.
theorem luTwo {m r : ℕ} (n : 3 ≤ r) (x : Fin 6 × Fin m)
    (g : Fin r → LuSide m) (hg : Function.Injective g)
    (all : ∀ i, (completeBipartiteGraph (Fin 2) (Fin 6 × Fin m)).Adj (Sum.inr x) (g i)) :
    False := by
  have left (i) : ∃ j, g i = Sum.inl j := by
    have h := all i
    cases e : g i with
    | inl j => exact ⟨j,rfl⟩
    | inr y => simp [e] at h
  choose j hj using left
  have inj : Function.Injective j := by
    intro a b eq
    apply hg
    rw [hj,hj,eq]
  have c := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at c
  omega

theorem luFree (m : ℕ) :
    (Bip 3 7).Free (completeBipartiteGraph (Fin 2) (Fin 6 × Fin m)) := by
  rintro ⟨f⟩
  have e : (completeBipartiteGraph (Fin 2) (Fin 6 × Fin m)).Adj
      (f (Sum.inl 0)) (f (Sum.inr 0)) := f.toHom.map_adj (by simp [Bip])
  cases hl : f (Sum.inl 0) with
  | inr x =>
    apply luTwo (r := 7) (by decide) x (fun i => f (Sum.inr i))
      (f.injective.comp Sum.inr_injective)
    intro i
    rw [← hl]
    exact f.toHom.map_adj (by simp [Bip])
  | inl y =>
    cases hr : f (Sum.inr 0) with
    | inl z => simp [hl,hr] at e
    | inr x =>
      apply luTwo (r := 3) (by decide) x (fun i => f (Sum.inl i))
        (f.injective.comp Sum.inl_injective)
      intro i
      rw [← hr]
      exact f.toHom.map_adj (by simp [Bip])

-- Each function picks one right vertex from each of six disjoint groups.
def luSelect {m : ℕ} (f : Fin 6 → Fin m) : Fin 2 ⊕ Fin 6 → LuSide m :=
  Sum.map id (fun i => (i,f i))

def luCopy {m n : ℕ} (e : LuSide m ≃ Fin n) (f : Fin 6 → Fin m) :
    (Bip 2 6).Copy ((completeBipartiteGraph (Fin 2) (Fin 6 × Fin m)).comap e.symm) :=
  ⟨⟨fun i => e (luSelect f i),by
      intro i j h
      cases i <;> cases j <;> simp [Bip,luSelect] at h ⊢⟩,
    by
      intro i j eq
      have h := e.injective eq
      cases i <;> cases j <;> simp [luSelect] at h ⊢
      · exact h
      · exact h.1⟩

theorem luMany {m n : ℕ} (e : LuSide m ≃ Fin n) :
    m^6 ≤ ((completeBipartiteGraph (Fin 2) (Fin 6 × Fin m)).comap e.symm).copyCount (Bip 2 6) := by
  have inj : Function.Injective (fun f => (luCopy e f).toSubgraph) := by
    intro f g eq
    have im : Set.range (fun i => e (luSelect f i)) = Set.range (fun i => e (luSelect g i)) := by
      simpa [Copy.toSubgraph,Subgraph.map_verts,luCopy] using congrArg Subgraph.verts eq
    funext i
    have mem : e (luSelect f (Sum.inr i)) ∈ Set.range (fun j => e (luSelect g j)) := by
      rw [← im]
      exact Set.mem_range_self _
    obtain ⟨j,hj⟩ := mem
    have h := e.injective hj
    cases j with
    | inl a => simp [luSelect] at h
    | inr b =>
      obtain ⟨rfl,he⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact he.symm
  have size : Fintype.card (Fin 6 → Fin m) = m ^ 6 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [copyCount_eq_card_image_copyToSubgraph,← size,← card_univ]
  apply card_le_card_of_injOn _ _ inj.injOn
  intro f _
  exact mem_image.mpr ⟨luCopy e f,mem_univ _,rfl⟩

theorem luHost (m : ℕ) : (m:ℝ)^6 ≤ extremal (Bip 2 6) (Bip 3 7) (2+6*m) := by
  let e : LuSide m ≃ Fin (2+6*m) := Fintype.equivFinOfCardEq (by simp [LuSide])
  let K := (completeBipartiteGraph (Fin 2) (Fin 6 × Fin m)).comap e.symm
  have fr : (Bip 3 7).Free K := by
    rintro ⟨f⟩
    apply luFree m
    exact ⟨⟨⟨fun i => e.symm (f i),fun h => f.toHom.map_adj h⟩,
      e.symm.injective.comp f.injective⟩⟩
  let S := {u : ℕ | ∃ G : Gr (2+6*m), (Bip 3 7).Free G ∧ G.copyCount (Bip 2 6) = u}
  have ub : BddAbove S := by
    have sub : S ⊆ Set.range (fun G : Gr (2+6*m) => G.copyCount (Bip 2 6)) := by
      rintro u ⟨G,_,rfl⟩
      exact ⟨G,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have w := le_csSup ub (show K.copyCount (Bip 2 6) ∈ S from ⟨_,fr,rfl⟩)
  unfold extremal
  exact_mod_cast ((luMany e).trans w)


-- Proposition 4.7(i) allows b>s. Set (a,b,s,t)=(2,6,3,7).
-- Each six-subset of the large part has two common neighbors, but
-- no three common neighbors. Bounding the third moment by counting
-- three distinct neighbors therefore misses all of these terms.
-- This does not address part (ii), which has a different range.
theorem refute_claim_17 : ¬ Audit.A7734.claim_17 := by
  intro h
  have up := h.1 2 6 3 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ex : bipPower 2 6 3 = (4:ℝ) := by norm_num [bipPower]
  rw [ex,ite_eq_right (by decide : (2:ℕ) ≠ 6)] at up
  obtain ⟨N,u⟩ := Filter.eventually_atTop.1 (up 1 (by norm_num))
  let C := bipFactor 2 6 3 7 + 1
  obtain ⟨b,hb⟩ := exists_nat_gt (C*8^4)
  let m := N + b + 1
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by unfold m; omega)
  have ub := u (2+6*m) (by unfold m; omega)
  have cmp := (luHost m).trans ub
  rw [Real.rpow_ofNat] at cmp
  push_cast at cmp
  have pos : 0 < (m:ℝ)^4 := by positivity
  have ne : C*8^4 < (m:ℝ)^2 := calc
    _ < (b:ℝ) := hb
    _ ≤ (m:ℝ) := by exact_mod_cast (show b ≤ m by unfold m; omega)
    _ ≤ (m:ℝ)^2 := by nlinarith
  have nn : 0 ≤ C := by
    by_contra! neg
    exact (mul_neg_of_neg_of_pos neg (by positivity : 0 < (2+6*(m:ℝ))^4)).not_ge
      ((by positivity : (0:ℝ) ≤ (m:ℝ)^6).trans cmp)
  have lt : C * (2+6*(m:ℝ))^4 < (m:ℝ)^6 := calc
    _ ≤ C * (8*(m:ℝ))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) nn
    _ = (C*8^4)*(m:ℝ)^4 := by ring
    _ < (m:ℝ)^2*(m:ℝ)^4 := mul_lt_mul_of_pos_right ne pos
    _ = (m:ℝ)^6 := by ring
  exact lt.not_ge cmp

end Sub.S11123
