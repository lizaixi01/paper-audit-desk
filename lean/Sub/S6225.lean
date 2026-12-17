import Mathlib
import Audit.A3276

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6225

open Finset

private lemma mem_nbIn_univ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v u : V} :
    u ∈ Audit.A3276.nbIn G Finset.univ v ↔ G.Adj v u := by
  rw [Audit.A3276.mem_nbIn]
  simp

private lemma deg_pos_of_reachable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : ∀ u v : V, G.Reachable u v) (h2 : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ Audit.A3276.deg G v := by
  classical
  have hne : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset V) ⊆ {v} := fun w _ => Finset.mem_singleton.mpr (h w)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_univ, Finset.card_singleton] at hc
    omega
  obtain ⟨w, hne⟩ := hne
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hne.symm
  | @cons _ u _ hvu _ =>
    unfold Audit.A3276.deg
    exact Finset.card_pos.mpr ⟨u, mem_nbIn_univ.mpr hvu⟩

private lemma exists_other_nbr {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v a : V} (hd : Audit.A3276.deg G v = 2) (hva : G.Adj v a) :
    ∃ b : V, G.Adj v b ∧ b ≠ a ∧ ∀ w : V, G.Adj v w → w = a ∨ w = b := by
  classical
  have hcard : (Audit.A3276.nbIn G Finset.univ v).card = 2 := hd
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ ({x, y} : Finset V) := by
    rw [← hEq]; exact mem_nbIn_univ.mpr hva
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with hax | hay
  · subst hax
    refine ⟨y, mem_nbIn_univ.mp (by rw [hEq]; simp), hxy.symm, ?_⟩
    intro w hw
    have hw' : w ∈ ({a, y} : Finset V) := by rw [← hEq]; exact mem_nbIn_univ.mpr hw
    simpa using hw'
  · subst hay
    refine ⟨x, mem_nbIn_univ.mp (by rw [hEq]; simp), hxy, ?_⟩
    intro w hw
    have hw' : w ∈ ({x, a} : Finset V) := by rw [← hEq]; exact mem_nbIn_univ.mpr hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    exact hw'.symm

private lemma cycle5_decomp {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : ∀ u v : W, H.Reachable u v)
    (hcard : Fintype.card W = 5) (hdeg2 : ∀ v : W, Audit.A3276.deg H v = 2)
    {x₁ x₂ : W} (h12 : H.Adj x₁ x₂) :
    ∃ x₃ x₄ x₅ : W,
      (∀ w : W, w = x₁ ∨ w = x₂ ∨ w = x₃ ∨ w = x₄ ∨ w = x₅) ∧
      H.Adj x₂ x₃ ∧ H.Adj x₃ x₄ ∧ H.Adj x₄ x₅ ∧ H.Adj x₅ x₁ := by
  classical
  have hne12 : x₁ ≠ x₂ := H.ne_of_adj h12
  obtain ⟨x₃, h23, h31, hx2_all⟩ := exists_other_nbr (hdeg2 x₂) h12.symm
  have hne23 : x₂ ≠ x₃ := H.ne_of_adj h23
  obtain ⟨x₅, h15, h52, hx1_all⟩ := exists_other_nbr (hdeg2 x₁) h12
  have hne15 : x₁ ≠ x₅ := H.ne_of_adj h15
  have hne53 : x₅ ≠ x₃ := by
    intro hEq
    subst hEq
    have htri_closed : ∀ a b : W, a ∈ ({x₁, x₂, x₅} : Finset W) → H.Adj a b →
        b ∈ ({x₁, x₂, x₅} : Finset W) := by
      intro a b ha hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · rcases hx1_all b hab with rfl | rfl <;> simp
      · rcases hx2_all b hab with rfl | rfl <;> simp
      · obtain ⟨y, _, _, hx5_all⟩ := exists_other_nbr (hdeg2 a) h15.symm
        have h52' : H.Adj a x₂ := h23.symm
        have hy : y = x₂ := by
          rcases hx5_all x₂ h52' with h21 | h2y
          · exact absurd h21.symm hne12
          · exact h2y.symm
        subst hy
        rcases hx5_all b hab with rfl | rfl <;> simp
    have hsub : (Finset.univ : Finset W) ⊆ {x₁, x₂, x₅} := by
      intro w _
      obtain ⟨p⟩ := hconn x₁ w
      have hwalk : ∀ {a b : W}, H.Walk a b → a ∈ ({x₁, x₂, x₅} : Finset W) →
          b ∈ ({x₁, x₂, x₅} : Finset W) := by
        intro a b q
        induction q with
        | nil => intro ha; exact ha
        | @cons a b c hab _ ih => intro ha; exact ih (htri_closed a b ha hab)
      exact hwalk p (by simp)
    have hc := Finset.card_le_card hsub
    have hc3 : ({x₁, x₂, x₅} : Finset W).card ≤ 3 := by
      calc
        ({x₁, x₂, x₅} : Finset W).card ≤ ({x₂, x₅} : Finset W).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({x₅} : Finset W).card + 1 + 1 := by
          have := Finset.card_insert_le x₂ ({x₅} : Finset W); omega
        _ = 3 := by simp
    rw [Finset.card_univ, hcard] at hc
    omega
  have h4lt : ({x₁, x₂, x₃, x₅} : Finset W).card < (Finset.univ : Finset W).card := by
    have hc4 : ({x₁, x₂, x₃, x₅} : Finset W).card ≤ 4 := by
      have h1 := Finset.card_insert_le x₁ ({x₂, x₃, x₅} : Finset W)
      have h2 := Finset.card_insert_le x₂ ({x₃, x₅} : Finset W)
      have h3 := Finset.card_insert_le x₃ ({x₅} : Finset W)
      simp only [Finset.card_singleton] at h3
      omega
    rw [Finset.card_univ, hcard]
    omega
  have hex4 : ∃ x₄ : W, x₄ ∉ ({x₁, x₂, x₃, x₅} : Finset W) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset W) ⊆ {x₁, x₂, x₃, x₅} := fun w _ => h w
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x₄, hx4⟩ := hex4
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4
  rcases hx4 with ⟨h41, h42, h43, h45⟩
  have hall : ∀ w : W, w = x₁ ∨ w = x₂ ∨ w = x₃ ∨ w = x₄ ∨ w = x₅ := by
    have hcard5 : ({x₁, x₂, x₃, x₄, x₅} : Finset W).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h45]
      · simp [Ne.symm h43, hne53.symm]
      · simp [hne23, Ne.symm h42, h52.symm]
      · simp [hne12, h31.symm, Ne.symm h41, hne15]
    have hEq : ({x₁, x₂, x₃, x₄, x₅} : Finset W) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard5, hcard])
    intro w
    have hw : w ∈ ({x₁, x₂, x₃, x₄, x₅} : Finset W) := by rw [hEq]; exact Finset.mem_univ w
    simpa [or_assoc] using hw
  have hnb4 : Audit.A3276.nbIn H Finset.univ x₄ ⊆ {x₃, x₅} := by
    intro w hw
    have hadj : H.Adj x₄ w := mem_nbIn_univ.mp hw
    have hwne : w ≠ x₄ := (H.ne_of_adj hadj).symm
    rcases hall w with rfl | rfl | rfl | rfl | rfl
    · rcases hx1_all x₄ hadj.symm with h | h
      · exact absurd h h42
      · exact absurd h h45
    · rcases hx2_all x₄ hadj.symm with h | h
      · exact absurd h h41
      · exact absurd h h43
    · simp
    · exact absurd rfl hwne
    · simp
  have hnb4_eq : Audit.A3276.nbIn H Finset.univ x₄ = {x₃, x₅} := by
    refine Finset.eq_of_subset_of_card_le hnb4 ?_
    rw [Finset.card_pair hne53.symm]
    exact le_of_eq (hdeg2 x₄).symm
  have h43_adj : H.Adj x₄ x₃ := mem_nbIn_univ.mp (by rw [hnb4_eq]; simp)
  have h45_adj : H.Adj x₄ x₅ := mem_nbIn_univ.mp (by rw [hnb4_eq]; simp)
  exact ⟨x₃, x₄, x₅, hall, h23, h43_adj.symm, h45_adj, h15.symm⟩

private lemma cycle5_decomp_from_vertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : ∀ u v : W, H.Reachable u v)
    (hcard : Fintype.card W = 5) (hdeg2 : ∀ v : W, Audit.A3276.deg H v = 2) (x₁ : W) :
    ∃ x₂ x₃ x₄ x₅ : W,
      (∀ w : W, w = x₁ ∨ w = x₂ ∨ w = x₃ ∨ w = x₄ ∨ w = x₅) ∧
      H.Adj x₁ x₂ ∧ H.Adj x₂ x₃ ∧ H.Adj x₃ x₄ ∧ H.Adj x₄ x₅ ∧ H.Adj x₅ x₁ := by
  classical
  have hpos : 0 < (Audit.A3276.nbIn H Finset.univ x₁).card := by
    change 0 < Audit.A3276.deg H x₁
    rw [hdeg2 x₁]
    omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hpos
  have h12 : H.Adj x₁ x₂ := mem_nbIn_univ.mp hx₂
  obtain ⟨x₃, x₄, x₅, hall, h23, h34, h45, h51⟩ := cycle5_decomp hconn hcard hdeg2 h12
  exact ⟨x₂, x₃, x₄, x₅, hall, h12, h23, h34, h45, h51⟩

private lemma isolSet_of_rem_card_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (h : (Audit.A3276.rem G S).card ≤ 1) :
    Audit.A3276.IsolSet G S := by
  intro u hu v hv huv
  have hne : u ≠ v := G.ne_of_adj huv
  have hpair : ({u, v} : Finset V) ⊆ Audit.A3276.rem G S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hc := Finset.card_le_card hpair
  rw [Finset.card_pair hne] at hc
  omega

private lemma iota_le_one_of_deg_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (h : Fintype.card V ≤ Audit.A3276.deg G v + 2) :
    Audit.A3276.iota G ≤ 1 := by
  classical
  have hnbh : Audit.A3276.nbh G {v} = insert v (Audit.A3276.nbIn G Finset.univ v) := by
    ext u
    rw [Audit.A3276.mem_nbh, Finset.mem_insert, mem_nbIn_univ]
    simp [SimpleGraph.adj_comm]
  have hnotmem : v ∉ Audit.A3276.nbIn G Finset.univ v := by
    intro hv
    exact G.loopless.irrefl v (mem_nbIn_univ.mp hv)
  have hcard_nbh : (Audit.A3276.nbh G {v}).card = Audit.A3276.deg G v + 1 := by
    rw [hnbh, Finset.card_insert_of_notMem hnotmem]
    rfl
  have hcard_rem : (Audit.A3276.rem G {v}).card ≤ 1 := by
    unfold Audit.A3276.rem
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_nbh]
    omega
  have hiso := isolSet_of_rem_card_le_one hcard_rem
  have hle := Audit.A3276.iota_le G hiso
  simpa using hle

private lemma base_card_3_4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : ∀ u v : V, G.Reachable u v)
    (hge : 3 ≤ Fintype.card V) (hle : Fintype.card V ≤ 4) :
    3 * Audit.A3276.iota G ≤ Fintype.card V := by
  classical
  have hex : ∃ v : V, 2 ≤ Audit.A3276.deg G v := by
    by_contra h
    push Not at h
    have h1 : ∀ v : V, Audit.A3276.deg G v = 1 := by
      intro v
      have hpos := deg_pos_of_reachable hconn (by omega) v
      have hlt := h v
      omega
    have hnonempty : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨v₀, _⟩ := hnonempty
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (show 0 < (Audit.A3276.nbIn G Finset.univ v₀).card by
      change 0 < Audit.A3276.deg G v₀; rw [h1 v₀]; omega)
    have h01 : G.Adj v₀ v₁ := mem_nbIn_univ.mp hv₁
    have hclosed : ∀ a b : V, a ∈ ({v₀, v₁} : Finset V) → G.Adj a b → b ∈ ({v₀, v₁} : Finset V) := by
      intro a b ha hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · have hEq : Audit.A3276.nbIn G Finset.univ a = {v₁} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_nbIn_univ.mpr h01, fun x hx => by
            have hc1 : (Audit.A3276.nbIn G Finset.univ a).card = 1 := h1 a
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
            have h1y : v₁ = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr h01)
            have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx)
            rw [hxy, h1y]⟩
        have hb : b ∈ ({v₁} : Finset V) := hEq ▸ mem_nbIn_univ.mpr hab
        exact Or.inr (Finset.mem_singleton.mp hb)
      · have hEq : Audit.A3276.nbIn G Finset.univ a = {v₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_nbIn_univ.mpr h01.symm, fun x hx => by
            have hc1 : (Audit.A3276.nbIn G Finset.univ a).card = 1 := h1 a
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
            have h0y : v₀ = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr h01.symm)
            have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx)
            rw [hxy, h0y]⟩
        have hb : b ∈ ({v₀} : Finset V) := hEq ▸ mem_nbIn_univ.mpr hab
        exact Or.inl (Finset.mem_singleton.mp hb)
    have hsub : (Finset.univ : Finset V) ⊆ {v₀, v₁} := by
      intro w _
      obtain ⟨p⟩ := hconn v₀ w
      have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ ({v₀, v₁} : Finset V) → b ∈ ({v₀, v₁} : Finset V) := by
        intro a b q
        induction q with
        | nil => intro ha; exact ha
        | @cons a b c hab _ ih => intro ha; exact ih (hclosed a b ha hab)
      exact hwalk p (by simp)
    have hc := Finset.card_le_card hsub
    have hc2 : ({v₀, v₁} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨v, hv⟩ := hex
  have hi := iota_le_one_of_deg_ge (G := G) (v := v) (by omega)
  omega

private lemma base_card_5 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : ∀ u v : V, G.Reachable u v)
    (hcard : Fintype.card V = 5) (hnotc5 : ¬ (Fintype.card V = 5 ∧ ∀ v, Audit.A3276.deg G v = 2)) :
    3 * Audit.A3276.iota G ≤ Fintype.card V := by
  classical
  by_cases h3 : ∃ v : V, 3 ≤ Audit.A3276.deg G v
  · obtain ⟨v, hv⟩ := h3
    have hi := iota_le_one_of_deg_ge (G := G) (v := v) (by omega)
    omega
  · push Not at h3
    have hdeg_le2 : ∀ v : V, Audit.A3276.deg G v ≤ 2 := fun v => by have := h3 v; omega
    have hnot2 : ∃ u₀ : V, Audit.A3276.deg G u₀ ≠ 2 := by
      by_contra h
      push Not at h
      exact hnotc5 ⟨hcard, h⟩
    obtain ⟨u₀, hu₀_ne2⟩ := hnot2
    have hu₀_deg1 : Audit.A3276.deg G u₀ = 1 := by
      have := deg_pos_of_reachable hconn (by omega) u₀
      have := hdeg_le2 u₀
      omega
    obtain ⟨u₁, hu₁_mem⟩ := Finset.card_pos.mp (show 0 < (Audit.A3276.nbIn G Finset.univ u₀).card by
      change 0 < Audit.A3276.deg G u₀; omega)
    have h01 : G.Adj u₀ u₁ := mem_nbIn_univ.mp hu₁_mem
    have hne01 : u₀ ≠ u₁ := G.ne_of_adj h01
    have hu₀_only : ∀ w : V, G.Adj u₀ w → w = u₁ := by
      intro w hw
      have hc1 : (Audit.A3276.nbIn G Finset.univ u₀).card = 1 := hu₀_deg1
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
      have h1y : u₁ = y := Finset.mem_singleton.mp (hy ▸ hu₁_mem)
      have hwy : w = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr hw)
      rw [hwy, h1y]
    have hu₁_deg2 : Audit.A3276.deg G u₁ = 2 := by
      by_contra hne
      have hd1 : Audit.A3276.deg G u₁ = 1 := by
        have := deg_pos_of_reachable hconn (by omega) u₁
        have := hdeg_le2 u₁
        omega
      have hu₁_only : ∀ w : V, G.Adj u₁ w → w = u₀ := by
        intro w hw
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd1
        have h0y : u₀ = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr h01.symm)
        have hwy : w = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr hw)
        rw [hwy, h0y]
      have hsub : (Finset.univ : Finset V) ⊆ {u₀, u₁} := by
        intro w _
        obtain ⟨p⟩ := hconn u₀ w
        have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ ({u₀, u₁} : Finset V) → b ∈ ({u₀, u₁} : Finset V) := by
          intro a b q
          induction q with
          | nil => intro ha; exact ha
          | @cons a b c hab _ ih =>
            intro ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact ih (by rw [hu₀_only b hab]; simp)
            · exact ih (by rw [hu₁_only b hab]; simp)
        exact hwalk p (by simp)
      have hc := Finset.card_le_card hsub
      have hc2 : ({u₀, u₁} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, hcard] at hc
      omega
    obtain ⟨u₂, h12, h20, hu₁_all⟩ := exists_other_nbr hu₁_deg2 h01.symm
    have hne12 : u₁ ≠ u₂ := G.ne_of_adj h12
    have hu₂_deg2 : Audit.A3276.deg G u₂ = 2 := by
      by_contra hne
      have hd1 : Audit.A3276.deg G u₂ = 1 := by
        have := deg_pos_of_reachable hconn (by omega) u₂
        have := hdeg_le2 u₂
        omega
      have hu₂_only : ∀ w : V, G.Adj u₂ w → w = u₁ := by
        intro w hw
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd1
        have h1y : u₁ = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr h12.symm)
        have hwy : w = y := Finset.mem_singleton.mp (hy ▸ mem_nbIn_univ.mpr hw)
        rw [hwy, h1y]
      have hsub : (Finset.univ : Finset V) ⊆ {u₀, u₁, u₂} := by
        intro w _
        obtain ⟨p⟩ := hconn u₀ w
        have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ ({u₀, u₁, u₂} : Finset V) →
            b ∈ ({u₀, u₁, u₂} : Finset V) := by
          intro a b q
          induction q with
          | nil => intro ha; exact ha
          | @cons a b c hab _ ih =>
            intro ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact ih (by rw [hu₀_only b hab]; simp)
            · rcases hu₁_all b hab with rfl | rfl <;> exact ih (by simp)
            · exact ih (by rw [hu₂_only b hab]; simp)
        exact hwalk p (by simp)
      have hc := Finset.card_le_card hsub
      have hc3 : ({u₀, u₁, u₂} : Finset V).card ≤ 3 := by
        have := Finset.card_insert_le u₀ ({u₁, u₂} : Finset V)
        have := Finset.card_le_two (a := u₁) (b := u₂)
        omega
      rw [Finset.card_univ, hcard] at hc
      omega
    obtain ⟨u₃, h23, h31, _⟩ := exists_other_nbr hu₂_deg2 h12.symm
    have hne23 : u₂ ≠ u₃ := G.ne_of_adj h23
    have hne30 : u₃ ≠ u₀ := by
      intro hEq
      subst hEq
      exact hne12 (hu₀_only u₂ h23.symm).symm
    have hnbh2 : ({u₁, u₂, u₃} : Finset V) ⊆ Audit.A3276.nbh G {u₂} := by
      intro w hw
      rw [Audit.A3276.mem_nbh]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inr ⟨u₂, Finset.mem_singleton_self _, h12⟩
      · exact Or.inl (Finset.mem_singleton_self _)
      · exact Or.inr ⟨u₂, Finset.mem_singleton_self _, h23.symm⟩
    have hcard_nbh2 : 3 ≤ (Audit.A3276.nbh G {u₂}).card := by
      have hc := Finset.card_le_card hnbh2
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hc
      · exact hc
      · simp [hne23]
      · simp [hne12, h31.symm]
    have hcard_rem2 : (Audit.A3276.rem G {u₂}).card ≤ 2 := by
      unfold Audit.A3276.rem
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
      omega
    have hu₀_rem : u₀ ∈ Audit.A3276.rem G {u₂} := by
      rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh]
      rintro (h | ⟨x, hx, hax⟩)
      · exact h20.symm (Finset.mem_singleton.mp h)
      · rw [Finset.mem_singleton.mp hx] at hax
        exact hne12 (hu₀_only u₂ hax).symm
    have hiso2 : Audit.A3276.IsolSet G {u₂} := by
      intro a ha b hb hab
      have ha1 : a ≠ u₁ := fun h => by
        rw [h, Audit.A3276.mem_rem] at ha
        exact ha (hnbh2 (by simp))
      have hb1 : b ≠ u₁ := fun h => by
        rw [h, Audit.A3276.mem_rem] at hb
        exact hb (hnbh2 (by simp))
      by_cases ha0 : a = u₀
      · subst ha0
        exact hb1 (hu₀_only b hab)
      · by_cases hb0 : b = u₀
        · subst hb0
          exact ha1 (hu₀_only a hab.symm)
        · have htriple : ({u₀, a, b} : Finset V) ⊆ Audit.A3276.rem G {u₂} := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hc := Finset.card_le_card htriple
          have hne_ab : a ≠ b := G.ne_of_adj hab
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hc
          · omega
          · simp [hne_ab]
          · simp [Ne.symm ha0, Ne.symm hb0]
    have hi := Audit.A3276.iota_le G hiso2
    simp only [Finset.card_singleton] at hi
    omega

private lemma dist_eq_zero_iff_eq {V : Type} {G : SimpleGraph V}
    (hconn : ∀ u v : V, G.Reachable u v) (v r : V) :
    G.dist v r = 0 ↔ v = r := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  simp [hconn v r]

private lemma exists_parent {V : Type} {G : SimpleGraph V}
    (hconn : ∀ u v : V, G.Reachable u v) {r v : V} (hvr : v ≠ r) :
    ∃ w : V, G.Adj w v ∧ G.dist w r + 1 = G.dist v r := by
  obtain ⟨p, hp⟩ := (hconn v r).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hvr
  | @cons _ w _ hvw p' =>
    have hle1 : G.dist w r ≤ p'.length := G.dist_le p'
    obtain ⟨q, hq⟩ := (hconn w r).exists_walk_length_eq_dist
    have hle2 : G.dist v r ≤ (SimpleGraph.Walk.cons hvw q).length := G.dist_le _
    simp only [SimpleGraph.Walk.length_cons] at hp hle2
    exact ⟨w, hvw.symm, by omega⟩

private lemma dist_le_one_adj {V : Type} {G : SimpleGraph V}
    (hconn : ∀ u v : V, G.Reachable u v) {r v : V} (hd : G.dist v r ≤ 1) :
    v = r ∨ G.Adj r v := by
  by_cases hvr : v = r
  · exact Or.inl hvr
  · obtain ⟨w, hwv, hwd⟩ := exists_parent hconn hvr
    have hw0 : G.dist w r = 0 := by omega
    have hwr : w = r := (dist_eq_zero_iff_eq hconn w r).mp hw0
    subst hwr
    exact Or.inr hwv

private lemma induce_reachable_of_closed {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : ∀ u v : V, G.Reachable u v)
    (r : V) (parent : V → V)
    (hpar_adj : ∀ v : V, v ≠ r → G.Adj (parent v) v)
    (hpar_dist : ∀ v : V, v ≠ r → G.dist (parent v) r + 1 = G.dist v r)
    (X : Finset V) (hrX : r ∈ X) (hclosed : ∀ v ∈ X, v ≠ r → parent v ∈ X) :
    ∀ a b : {v : V // v ∈ X}, (G.induce (X : Set V)).Reachable a b := by
  have hto_r : ∀ n : ℕ, ∀ a : {v : V // v ∈ X}, G.dist a.1 r = n →
      (G.induce (X : Set V)).Reachable a ⟨r, hrX⟩ := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have har : a.1 = r := (dist_eq_zero_iff_eq hconn a.1 r).mp ha
      have hEq : a = ⟨r, hrX⟩ := Subtype.ext har
      rw [hEq]
    | succ n ih =>
      intro a ha
      have har : a.1 ≠ r := by
        intro hEq
        have := (dist_eq_zero_iff_eq hconn a.1 r).mpr hEq
        omega
      have hpX : parent a.1 ∈ X := hclosed a.1 a.2 har
      have hadj : (G.induce (X : Set V)).Adj a ⟨parent a.1, hpX⟩ := (hpar_adj a.1 har).symm
      have hpdist : G.dist (parent a.1) r = n := by
        have := hpar_dist a.1 har
        omega
      exact (SimpleGraph.Adj.reachable hadj).trans (ih ⟨parent a.1, hpX⟩ hpdist)
  intro a b
  exact (hto_r (G.dist a.1 r) a rfl).trans (hto_r (G.dist b.1 r) b rfl).symm

private lemma lift_isolSet {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X B₁ : Finset V} {u : V}
    (hcov : ∀ w : V, w ∉ X → w ∈ Audit.A3276.nbh G {u} ∨ w ∈ B₁)
    (hB1_indep : ∀ a ∈ B₁, ∀ b ∈ B₁, ¬ G.Adj a b)
    (hB1_noX : ∀ a ∈ B₁, ∀ b ∈ X, ¬ G.Adj a b)
    (S' : Finset {v : V // v ∈ X}) (hiso' : Audit.A3276.IsolSet (G.induce (X : Set V)) S') :
    Audit.A3276.iota G ≤ S'.card + 1 := by
  classical
  let S : Finset V := insert u (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hiso : Audit.A3276.IsolSet G S := by
    intro a ha b hb hab
    rw [Audit.A3276.mem_rem] at ha hb
    have hna : a ∉ Audit.A3276.nbh G {u} := fun h =>
      ha (Audit.A3276.nbh_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u _)) h)
    have hnb : b ∉ Audit.A3276.nbh G {u} := fun h =>
      hb (Audit.A3276.nbh_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u _)) h)
    by_cases haX : a ∈ X
    · by_cases hbX : b ∈ X
      · have ha' : (⟨a, haX⟩ : {v : V // v ∈ X}) ∈ Audit.A3276.rem (G.induce (X : Set V)) S' := by
          rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh]
          rintro (h | ⟨x, hx, hax⟩)
          · apply ha
            rw [Audit.A3276.mem_nbh]
            exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨a, haX⟩, h, rfl⟩))
          · apply ha
            rw [Audit.A3276.mem_nbh]
            exact Or.inr ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩), hax⟩
        have hb' : (⟨b, hbX⟩ : {v : V // v ∈ X}) ∈ Audit.A3276.rem (G.induce (X : Set V)) S' := by
          rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh]
          rintro (h | ⟨x, hx, hbx⟩)
          · apply hb
            rw [Audit.A3276.mem_nbh]
            exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨b, hbX⟩, h, rfl⟩))
          · apply hb
            rw [Audit.A3276.mem_nbh]
            exact Or.inr ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩), hbx⟩
        exact hiso' ⟨a, haX⟩ ha' ⟨b, hbX⟩ hb' hab
      · have hbB : b ∈ B₁ := (hcov b hbX).resolve_left hnb
        exact hB1_noX b hbB a haX hab.symm
    · have haB : a ∈ B₁ := (hcov a haX).resolve_left hna
      by_cases hbX : b ∈ X
      · exact hB1_noX a haB b hbX hab
      · have hbB : b ∈ B₁ := (hcov b hbX).resolve_left hnb
        exact hB1_indep a haB b hbB hab
  have hle := Audit.A3276.iota_le G hiso
  have hcard : S.card ≤ S'.card + 1 := by
    calc
      S.card ≤ (S'.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 := Finset.card_insert_le _ _
      _ = S'.card + 1 := by rw [Finset.card_map]
  omega

private lemma iota_bound_strong (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (_hcard : Fintype.card V = n) (G : SimpleGraph V),
      (∀ u v : V, G.Reachable u v) → 3 ≤ Fintype.card V →
      ¬ (Fintype.card V = 5 ∧ ∀ v, Audit.A3276.deg G v = 2) →
      3 * Audit.A3276.iota G ≤ Fintype.card V := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro V _ _ hcard G hconn hge3 hnotc5
    by_cases hle4 : Fintype.card V ≤ 4
    · exact base_card_3_4 hconn hge3 hle4
    by_cases heq5 : Fintype.card V = 5
    · exact base_card_5 hconn heq5 hnotc5
    have hn6 : 6 ≤ Fintype.card V := by omega
    have hnonempty : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨r, _⟩ := id hnonempty
    let d : V → ℕ := fun v => G.dist v r
    let parent : V → V := fun v =>
      if h : v = r then r else Classical.choose (exists_parent hconn h)
    have hpar_adj : ∀ v : V, v ≠ r → G.Adj (parent v) v := by
      intro v hvr
      simp only [parent, hvr, ↓reduceDIte]
      exact (Classical.choose_spec (exists_parent hconn hvr)).1
    have hpar_dist : ∀ v : V, v ≠ r → d (parent v) + 1 = d v := by
      intro v hvr
      simp only [parent, hvr, ↓reduceDIte, d]
      exact (Classical.choose_spec (exists_parent hconn hvr)).2
    let children : V → Finset V := fun u => Finset.univ.filter fun v => v ≠ r ∧ parent v = u
    have mem_children : ∀ {u v : V}, v ∈ children u ↔ v ≠ r ∧ parent v = u := by
      intro u v; simp [children]
    have hchild_adj : ∀ {u v : V}, v ∈ children u → G.Adj u v := by
      intro u v hv
      rcases mem_children.mp hv with ⟨hvr, rfl⟩
      exact hpar_adj v hvr
    have hchild_dist : ∀ {u v : V}, v ∈ children u → d u + 1 = d v := by
      intro u v hv
      rcases mem_children.mp hv with ⟨hvr, rfl⟩
      exact hpar_dist v hvr
    let ℓ : ℕ := Finset.univ.sup d
    have hd_le : ∀ v : V, d v ≤ ℓ := fun v => Finset.le_sup (f := d) (Finset.mem_univ v)
    by_cases hℓ1 : ℓ ≤ 1
    · have hdom : Audit.A3276.rem G {r} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hv
        rcases dist_le_one_adj hconn (le_trans (hd_le v) hℓ1) with rfl | hadj
        · exact hv (Or.inl (Finset.mem_singleton_self _))
        · exact hv (Or.inr ⟨r, Finset.mem_singleton_self _, hadj.symm⟩)
      have hiso : Audit.A3276.IsolSet G {r} := by
        intro u hu; rw [hdom] at hu; exact absurd hu (Finset.notMem_empty _)
      have hi := Audit.A3276.iota_le G hiso
      simp only [Finset.card_singleton] at hi
      omega
    have hℓ2 : 2 ≤ ℓ := by omega
    -- Pre-reduction: some vertex u has >= 2 children, all leaves
    by_cases hpre : ∃ u : V, 2 ≤ (children u).card ∧ ∀ v ∈ children u, children v = ∅
    · obtain ⟨u, hu_card, hu_leaves⟩ := hpre
      have hur : u ≠ r := by
        intro hEq
        obtain ⟨w, _, hwℓ⟩ := Finset.exists_mem_eq_sup Finset.univ hnonempty d
        have hstep : ∀ k : ℕ, ∀ z : V, d z = k → 2 ≤ k → ∃ y : V, d y = 2 := by
          intro k
          induction k with
          | zero => intro z _ hk; omega
          | succ k ihk =>
            intro z hz hk
            by_cases hk2 : k + 1 = 2
            · exact ⟨z, by omega⟩
            · have hzr : z ≠ r := by
                intro hzr; have := (dist_eq_zero_iff_eq hconn z r).mpr hzr; change d z = 0 at this; omega
              exact ihk (parent z) (by have := hpar_dist z hzr; omega) (by omega)
        obtain ⟨y, hy2⟩ := hstep ℓ w hwℓ.symm hℓ2
        have hyr : y ≠ r := by
          intro h; have := (dist_eq_zero_iff_eq hconn y r).mpr h; change d y = 0 at this; omega
        have hpy_d1 : d (parent y) = 1 := by have := hpar_dist y hyr; omega
        have hpy_ne : parent y ≠ r := by
          intro h; have := (dist_eq_zero_iff_eq hconn (parent y) r).mpr h; change d (parent y) = 0 at this; omega
        have hppy_d0 : d (parent (parent y)) = 0 := by have := hpar_dist (parent y) hpy_ne; omega
        have hppy_r : parent (parent y) = r := (dist_eq_zero_iff_eq hconn _ r).mp hppy_d0
        have hpy_ch : parent y ∈ children u := mem_children.mpr ⟨hpy_ne, hppy_r.trans hEq.symm⟩
        have hy_ch : y ∈ children (parent y) := mem_children.mpr ⟨hyr, rfl⟩
        rw [hu_leaves (parent y) hpy_ch] at hy_ch
        exact Finset.notMem_empty _ hy_ch
      let U : Finset V := insert u (children u)
      let X : Finset V := Finset.univ \ U
      have hu_not_ch : u ∉ children u := fun h => by
        have := hchild_dist h; omega
      have hU_card : 3 ≤ U.card := by
        rw [Finset.card_insert_of_notMem hu_not_ch]; omega
      have hrX : r ∈ X := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [U, Finset.mem_insert, not_or]
        exact ⟨hur.symm, fun h => (mem_children.mp h).1 rfl⟩
      have hX_closed : ∀ v ∈ X, v ≠ r → parent v ∈ X := by
        intro v hvX hvr
        rw [Finset.mem_sdiff] at hvX ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [U, Finset.mem_insert, not_or]
        refine ⟨fun hEq => hvX.2 (Finset.mem_insert_of_mem (mem_children.mpr ⟨hvr, hEq⟩)), ?_⟩
        intro hpch
        have hv_in : v ∈ children (parent v) := mem_children.mpr ⟨hvr, rfl⟩
        rw [hu_leaves (parent v) hpch] at hv_in
        exact Finset.notMem_empty _ hv_in
      have hX_conn := induce_reachable_of_closed hconn r parent hpar_adj hpar_dist X hrX hX_closed
      have hpu_X : parent u ∈ X := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [U, Finset.mem_insert, not_or]
        refine ⟨fun hEq => by have := hpar_dist u hur; rw [hEq] at this; omega, ?_⟩
        intro hch
        have := hchild_dist hch
        have := hpar_dist u hur
        omega
      have hU_nbh : ∀ w : V, w ∈ U → w ∈ Audit.A3276.nbh G {u} := by
        intro w hw
        rw [Audit.A3276.mem_nbh]
        simp only [U, Finset.mem_insert] at hw
        rcases hw with rfl | hch
        · exact Or.inl (Finset.mem_singleton_self _)
        · exact Or.inr ⟨u, Finset.mem_singleton_self _, (hchild_adj hch).symm⟩
      have hX_sum : X.card + U.card = Fintype.card V := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) U
        rw [Finset.inter_comm, Finset.inter_univ, Finset.card_univ] at this
        exact this
      by_cases hX2 : X.card ≤ 2
      · have hrem_sub : Audit.A3276.rem G {u} ⊆ X.erase (parent u) := by
          intro w hw
          rw [Audit.A3276.mem_rem] at hw
          have hwX : w ∈ X := by
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, fun hwU => hw (hU_nbh w hwU)⟩
          have hwne : w ≠ parent u := by
            intro hEq
            subst hEq
            exact hw (Audit.A3276.mem_nbh.mpr (Or.inr ⟨u, Finset.mem_singleton_self _, hpar_adj u hur⟩))
          exact Finset.mem_erase.mpr ⟨hwne, hwX⟩
        have hrem_card : (Audit.A3276.rem G {u}).card ≤ 1 := by
          have hc := Finset.card_le_card hrem_sub
          rw [Finset.card_erase_of_mem hpu_X] at hc
          omega
        have hi := Audit.A3276.iota_le G (isolSet_of_rem_card_le_one hrem_card)
        simp only [Finset.card_singleton] at hi
        omega
      have hX3 : 3 ≤ X.card := by omega
      let W : Type := {v : V // v ∈ X}
      let G' : SimpleGraph W := G.induce (X : Set V)
      have hWcard : Fintype.card W = X.card := Fintype.card_coe X
      by_cases hC5 : Fintype.card W = 5 ∧ ∀ v : W, Audit.A3276.deg G' v = 2
      · obtain ⟨x₂, x₃, x₄, x₅, hall, h12, h23, h34, h45, h51⟩ :=
          cycle5_decomp_from_vertex hX_conn hC5.1 hC5.2 ⟨parent u, hpu_X⟩
        let S : Finset V := {u, x₃.1}
        have hrem_sub : Audit.A3276.rem G S ⊆ {x₅.1} := by
          intro w hw
          rw [Audit.A3276.mem_rem] at hw
          have hwX : w ∈ X := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hwU => hw (Audit.A3276.nbh_mono ?_ (hU_nbh w hwU))⟩
            simp [S]
          rcases hall ⟨w, hwX⟩ with h | h | h | h | h
          · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
            have hwEq : w = parent u := congrArg Subtype.val h
            exact Or.inr ⟨u, by simp [S], hwEq ▸ hpar_adj u hur⟩
          · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
            have hwEq : w = x₂.1 := congrArg Subtype.val h
            exact Or.inr ⟨x₃.1, by simp [S], hwEq ▸ h23⟩
          · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
            have hwEq : w = x₃.1 := congrArg Subtype.val h
            exact Or.inl (by simp [S, hwEq])
          · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
            have hwEq : w = x₄.1 := congrArg Subtype.val h
            exact Or.inr ⟨x₃.1, by simp [S], hwEq ▸ h34.symm⟩
          · exact Finset.mem_singleton.mpr (congrArg Subtype.val h)
        have hrem_card : (Audit.A3276.rem G S).card ≤ 1 := by
          have := Finset.card_le_card hrem_sub; simpa using this
        have hi := Audit.A3276.iota_le G (isolSet_of_rem_card_le_one hrem_card)
        have hSc : S.card ≤ 2 := Finset.card_le_two
        omega
      · have hIH := ih (Fintype.card W) (by omega) W rfl G' hX_conn (by omega) hC5
        obtain ⟨S', hS'card, hS'iso⟩ := Audit.A3276.iota_spec G'
        have hi := lift_isolSet (G := G) (X := X) (B₁ := ∅) (u := u)
          (fun w hwX => Or.inl (hU_nbh w (by
            by_contra hwU; exact hwX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩))))
          (fun _ ha => absurd ha (Finset.notMem_empty _))
          (fun _ ha => absurd ha (Finset.notMem_empty _))
          S' hS'iso
        omega
    -- Leaf-child invariant: every vertex whose children are all leaves has <= 1 child
    push Not at hpre
    have hleaf_le1 : ∀ v : V, (∀ w ∈ children v, children w = ∅) → (children v).card ≤ 1 := by
      intro v hv
      by_contra h
      have h2 : 2 ≤ (children v).card := by omega
      obtain ⟨w, hw, hne⟩ := hpre v h2
      rw [hv w hw] at hne
      exact Finset.not_nonempty_empty hne
    have hmax_leaf : ∀ w : V, d w = ℓ → children w = ∅ := by
      intro w hw
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h1 := hchild_dist hz
      have h2 := hd_le z
      omega
    have hpenult_le1 : ∀ v : V, d v = ℓ - 1 → (children v).card ≤ 1 := by
      intro v hv
      exact hleaf_le1 v fun w hw => hmax_leaf w (by have := hchild_dist hw; omega)
    -- Pick w0 at max distance ℓ, v0 = parent w0, u = parent v0
    obtain ⟨w₀, _, hw₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hnonempty d
    have hw₀_d : d w₀ = ℓ := hw₀_eq.symm
    have hw₀_ne : w₀ ≠ r := by
      intro h; have := (dist_eq_zero_iff_eq hconn w₀ r).mpr h; change d w₀ = 0 at this; omega
    let v₀ : V := parent w₀
    have hv₀_d : d v₀ = ℓ - 1 := by have := hpar_dist w₀ hw₀_ne; dsimp only [v₀]; omega
    have hv₀_ne : v₀ ≠ r := by
      intro h; have := (dist_eq_zero_iff_eq hconn v₀ r).mpr h; change d v₀ = 0 at this; omega
    let u : V := parent v₀
    have hu_d : d u = ℓ - 2 := by have := hpar_dist v₀ hv₀_ne; dsimp only [u]; omega
    have hw₀_ch : w₀ ∈ children v₀ := mem_children.mpr ⟨hw₀_ne, rfl⟩
    have hv₀_ch : v₀ ∈ children u := mem_children.mpr ⟨hv₀_ne, rfl⟩
    have hch_v₀ : children v₀ = {w₀} := by
      have hc1 : (children v₀).card = 1 := by
        have h1 := hpenult_le1 v₀ hv₀_d
        have h2 : 1 ≤ (children v₀).card := Finset.card_pos.mpr ⟨w₀, hw₀_ch⟩
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
      have hwy : w₀ = y := Finset.mem_singleton.mp (hy ▸ hw₀_ch)
      rw [hy, hwy]
    -- Case 1: u has only one child v₀
    by_cases hcase1 : (children u).card = 1
    · have hch_u : children u = {v₀} := by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcase1
        have hvy : v₀ = y := Finset.mem_singleton.mp (hy ▸ hv₀_ch)
        rw [hy, hvy]
      have hur : u ≠ r := by
        intro hEq
        have hℓeq2 : ℓ = 2 := by
          have : d u = 0 := (dist_eq_zero_iff_eq hconn u r).mpr hEq
          omega
        have hsub : (Finset.univ : Finset V) ⊆ {r, v₀, w₀} := by
          intro z _
          have hdz := hd_le z
          by_cases hz0 : d z = 0
          · have hzr := (dist_eq_zero_iff_eq hconn z r).mp hz0
            simp [hzr]
          · have hzr : z ≠ r := fun h => hz0 ((dist_eq_zero_iff_eq hconn z r).mpr h)
            by_cases hz1 : d z = 1
            · have hp0 : d (parent z) = 0 := by have := hpar_dist z hzr; omega
              have hpr : parent z = r := (dist_eq_zero_iff_eq hconn _ r).mp hp0
              have hz_in : z ∈ children u := mem_children.mpr ⟨hzr, hpr.trans hEq.symm⟩
              rw [hch_u] at hz_in
              simp [Finset.mem_singleton.mp hz_in]
            · have hz2 : d z = 2 := by omega
              have hp1 : d (parent z) = 1 := by have := hpar_dist z hzr; omega
              have hpr_ne : parent z ≠ r := by
                intro h; have := (dist_eq_zero_iff_eq hconn (parent z) r).mpr h; change d (parent z) = 0 at this; omega
              have hpp0 : d (parent (parent z)) = 0 := by have := hpar_dist (parent z) hpr_ne; omega
              have hppr : parent (parent z) = r := (dist_eq_zero_iff_eq hconn _ r).mp hpp0
              have hp_in : parent z ∈ children u := mem_children.mpr ⟨hpr_ne, hppr.trans hEq.symm⟩
              rw [hch_u] at hp_in
              have hpv₀ : parent z = v₀ := Finset.mem_singleton.mp hp_in
              have hz_in : z ∈ children v₀ := mem_children.mpr ⟨hzr, hpv₀⟩
              rw [hch_v₀] at hz_in
              simp [Finset.mem_singleton.mp hz_in]
        have hc := Finset.card_le_card hsub
        have hc3 : ({r, v₀, w₀} : Finset V).card ≤ 3 := by
          have := Finset.card_insert_le r ({v₀, w₀} : Finset V)
          have := Finset.card_le_two (a := v₀) (b := w₀)
          omega
        rw [Finset.card_univ] at hc
        omega
      let U : Finset V := {u, v₀, w₀}
      let X : Finset V := Finset.univ \ U
      have hne_uv : u ≠ v₀ := fun h => by rw [h] at hu_d; omega
      have hne_uw : u ≠ w₀ := fun h => by rw [h] at hu_d; omega
      have hne_vw : v₀ ≠ w₀ := fun h => by rw [h] at hv₀_d; omega
      have hU_card : U.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_vw]
        · simp [hne_uv, hne_uw]
      have hX_card : X.card + 3 = Fintype.card V := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) U
        rw [Finset.inter_comm, Finset.inter_univ, Finset.card_univ, hU_card] at this
        exact this
      have hrX : r ∈ X := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simp [U, hur.symm, hv₀_ne.symm, hw₀_ne.symm]⟩
      have hX_closed : ∀ z ∈ X, z ≠ r → parent z ∈ X := by
        intro z hzX hzr
        rw [Finset.mem_sdiff] at hzX ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro hEq
          have hz_in : z ∈ children u := mem_children.mpr ⟨hzr, hEq⟩
          rw [hch_u] at hz_in
          exact hzX.2 (by simp [U, Finset.mem_singleton.mp hz_in])
        · intro hEq
          have hz_in : z ∈ children v₀ := mem_children.mpr ⟨hzr, hEq⟩
          rw [hch_v₀] at hz_in
          exact hzX.2 (by simp [U, Finset.mem_singleton.mp hz_in])
        · intro hEq
          have hz_in : z ∈ children w₀ := mem_children.mpr ⟨hzr, hEq⟩
          rw [hmax_leaf w₀ hw₀_d] at hz_in
          exact Finset.notMem_empty _ hz_in
      have hX_conn := induce_reachable_of_closed hconn r parent hpar_adj hpar_dist X hrX hX_closed
      have hpu_X : parent u ∈ X := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hpd := hpar_dist u hur
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by rw [h] at hpd; omega, fun h => by rw [h] at hpd; omega,
          fun h => by rw [h] at hpd; omega⟩
      let W : Type := {v : V // v ∈ X}
      let G' : SimpleGraph W := G.induce (X : Set V)
      have hWcard : Fintype.card W = X.card := Fintype.card_coe X
      by_cases hC5 : Fintype.card W = 5 ∧ ∀ v : W, Audit.A3276.deg G' v = 2
      · obtain ⟨x₂, x₃, x₄, x₅, hall, h12, h23, h34, h45, h51⟩ :=
          cycle5_decomp_from_vertex hX_conn hC5.1 hC5.2 ⟨parent u, hpu_X⟩
        have hpu_u : G.Adj (parent u) u := hpar_adj u hur
        have huv₀ : G.Adj u v₀ := hpar_adj v₀ hv₀_ne
        have hv₀w₀ : G.Adj v₀ w₀ := hpar_adj w₀ hw₀_ne
        have h_allV : ∀ z : V, z = u ∨ z = v₀ ∨ z = w₀ ∨
            z = parent u ∨ z = x₂.1 ∨ z = x₃.1 ∨ z = x₄.1 ∨ z = x₅.1 := by
          intro z
          by_cases hzU : z ∈ U
          · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU
            rcases hzU with rfl | rfl | rfl <;> tauto
          · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩
            rcases hall ⟨z, hzX⟩ with h | h | h | h | h <;>
              [exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))))))]
        have hi2 : Audit.A3276.iota G ≤ 2 := by
          by_cases hx5w : G.Adj x₅.1 w₀
          · by_cases hx2w : G.Adj x₂.1 w₀
            · by_cases hx4u : G.Adj x₄.1 u
              · -- S = {u, x₂} leaves only {x₅}
                let S : Finset V := {u, x₂.1}
                have hrem : Audit.A3276.rem G S ⊆ {x₅.1} := by
                  intro z hz
                  rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hz
                  rcases h_allV z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl (by simp [S])) hz
                  · exact absurd (Or.inr ⟨u, by simp [S], huv₀.symm⟩) hz
                  · exact absurd (Or.inr ⟨x₂.1, by simp [S], hx2w.symm⟩) hz
                  · exact absurd (Or.inr ⟨u, by simp [S], hpu_u⟩) hz
                  · exact absurd (Or.inl (by simp [S])) hz
                  · exact absurd (Or.inr ⟨x₂.1, by simp [S], h23.symm⟩) hz
                  · exact absurd (Or.inr ⟨u, by simp [S], hx4u⟩) hz
                  · simp
                have hi := Audit.A3276.iota_le G (isolSet_of_rem_card_le_one (by
                  have := Finset.card_le_card hrem; simpa using this))
                have hSc : S.card ≤ 2 := Finset.card_le_two
                omega
              · -- S = {w₀, x₂} leaves ⊆ {u, x₄}, nonadjacent
                let S : Finset V := {w₀, x₂.1}
                have hiso : Audit.A3276.IsolSet G S := by
                  have hsub : ∀ z ∈ Audit.A3276.rem G S, z = u ∨ z = x₄.1 := by
                    intro z hz
                    rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hz
                    rcases h_allV z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact absurd (Or.inr ⟨w₀, by simp [S], hv₀w₀⟩) hz
                    · exact absurd (Or.inl (by simp [S])) hz
                    · exact absurd (Or.inr ⟨x₂.1, by simp [S], h12⟩) hz
                    · exact absurd (Or.inl (by simp [S])) hz
                    · exact absurd (Or.inr ⟨x₂.1, by simp [S], h23.symm⟩) hz
                    · exact Or.inr rfl
                    · exact absurd (Or.inr ⟨w₀, by simp [S], hx5w⟩) hz
                  intro a ha b hb hab
                  rcases hsub a ha with rfl | rfl <;> rcases hsub b hb with rfl | rfl
                  · exact G.loopless.irrefl _ hab
                  · exact hx4u hab.symm
                  · exact hx4u hab
                  · exact G.loopless.irrefl _ hab
                have hi := Audit.A3276.iota_le G hiso
                have hSc : S.card ≤ 2 := Finset.card_le_two
                omega
            · -- ¬ G.Adj x₂ w₀: S = {u, x₄} leaves ⊆ {x₂, w₀}
              let S : Finset V := {u, x₄.1}
              have hiso : Audit.A3276.IsolSet G S := by
                have hsub : ∀ z ∈ Audit.A3276.rem G S, z = x₂.1 ∨ z = w₀ := by
                  intro z hz
                  rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hz
                  rcases h_allV z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl (by simp [S])) hz
                  · exact absurd (Or.inr ⟨u, by simp [S], huv₀.symm⟩) hz
                  · exact Or.inr rfl
                  · exact absurd (Or.inr ⟨u, by simp [S], hpu_u⟩) hz
                  · exact Or.inl rfl
                  · exact absurd (Or.inr ⟨x₄.1, by simp [S], h34⟩) hz
                  · exact absurd (Or.inl (by simp [S])) hz
                  · exact absurd (Or.inr ⟨x₄.1, by simp [S], h45.symm⟩) hz
                intro a ha b hb hab
                rcases hsub a ha with rfl | rfl <;> rcases hsub b hb with rfl | rfl
                · exact G.loopless.irrefl _ hab
                · exact hx2w hab
                · exact hx2w hab.symm
                · exact G.loopless.irrefl _ hab
              have hi := Audit.A3276.iota_le G hiso
              have hSc : S.card ≤ 2 := Finset.card_le_two
              omega
          · -- ¬ G.Adj x₅ w₀: S = {u, x₃} leaves ⊆ {x₅, w₀}
            let S : Finset V := {u, x₃.1}
            have hiso : Audit.A3276.IsolSet G S := by
              have hsub : ∀ z ∈ Audit.A3276.rem G S, z = x₅.1 ∨ z = w₀ := by
                intro z hz
                rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hz
                rcases h_allV z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd (Or.inl (by simp [S])) hz
                · exact absurd (Or.inr ⟨u, by simp [S], huv₀.symm⟩) hz
                · exact Or.inr rfl
                · exact absurd (Or.inr ⟨u, by simp [S], hpu_u⟩) hz
                · exact absurd (Or.inr ⟨x₃.1, by simp [S], h23⟩) hz
                · exact absurd (Or.inl (by simp [S])) hz
                · exact absurd (Or.inr ⟨x₃.1, by simp [S], h34.symm⟩) hz
                · exact Or.inl rfl
              intro a ha b hb hab
              rcases hsub a ha with rfl | rfl <;> rcases hsub b hb with rfl | rfl
              · exact G.loopless.irrefl _ hab
              · exact hx5w hab
              · exact hx5w hab.symm
              · exact G.loopless.irrefl _ hab
            have hi := Audit.A3276.iota_le G hiso
            have hSc : S.card ≤ 2 := Finset.card_le_two
            omega
        omega
      · have hIH := ih (Fintype.card W) (by omega) W rfl G' hX_conn (by omega) hC5
        obtain ⟨S', hS'card, hS'iso⟩ := Audit.A3276.iota_spec G'
        have hi := lift_isolSet (G := G) (X := X) (B₁ := ∅) (u := v₀)
          (fun w hwX => Or.inl (by
            have hwU : w ∈ U := by
              by_contra h; exact hwX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            rw [Audit.A3276.mem_nbh]
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl
            · exact Or.inr ⟨v₀, Finset.mem_singleton_self _, hpar_adj v₀ hv₀_ne⟩
            · exact Or.inl (Finset.mem_singleton_self _)
            · exact Or.inr ⟨v₀, Finset.mem_singleton_self _, (hpar_adj w hw₀_ne).symm⟩))
          (fun _ ha => absurd ha (Finset.notMem_empty _))
          (fun _ ha => absurd ha (Finset.notMem_empty _))
          S' hS'iso
        omega
    -- Case 2: u has >= 2 children
    have hu_ge2 : 2 ≤ (children u).card := by
      have : 1 ≤ (children u).card := Finset.card_pos.mpr ⟨v₀, hv₀_ch⟩
      omega
    let A : Finset V := children u
    let B : Finset V := A.biUnion children
    have hA_d : ∀ a ∈ A, d a = ℓ - 1 := fun a ha => by have := hchild_dist ha; omega
    have hB_d : ∀ b ∈ B, d b = ℓ := by
      intro b hb
      obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
      have := hA_d a ha
      have := hchild_dist hba
      omega
    have hB_par : ∀ b ∈ B, parent b ∈ A := by
      intro b hb
      obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
      rcases mem_children.mp hba with ⟨_, rfl⟩
      exact ha
    have hB_ne_r : ∀ b ∈ B, b ≠ r := fun b hb h => by
      have h1 := (dist_eq_zero_iff_eq hconn b r).mpr h
      have h2 := hB_d b hb
      change d b = 0 at h1
      omega
    -- Subcase 2.2: there is an edge inside B
    by_cases hB_edge : ∃ y ∈ B, ∃ z ∈ B, G.Adj y z
    · obtain ⟨y, hyB, z, hzB, hyz⟩ := hB_edge
      let x : V := parent y
      have hxA : x ∈ A := hB_par y hyB
      have hxd : d x = ℓ - 1 := hA_d x hxA
      have hxr : x ≠ r := (mem_children.mp hxA).1
      have hyr : y ≠ r := hB_ne_r y hyB
      have hzr : z ≠ r := hB_ne_r z hzB
      have hch_x : children x = {y} := by
        have hy_ch : y ∈ children x := mem_children.mpr ⟨hyr, rfl⟩
        have hc1 : (children x).card = 1 := by
          have h1 := hpenult_le1 x hxd
          have h2 : 1 ≤ (children x).card := Finset.card_pos.mpr ⟨y, hy_ch⟩
          omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
        have hwy : y = w := Finset.mem_singleton.mp (hw ▸ hy_ch)
        rw [hw, hwy]
      let U₃ : Finset V := {x, y, z}
      let X : Finset V := Finset.univ \ U₃
      have hne_yz : y ≠ z := G.ne_of_adj hyz
      have hne_xy : x ≠ y := fun h => by have := hB_d y hyB; rw [← h] at this; omega
      have hne_xz : x ≠ z := fun h => by have := hB_d z hzB; rw [← h] at this; omega
      have hU3_card : U₃.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_yz]
        · simp [hne_xy, hne_xz]
      have hX_card : X.card + 3 = Fintype.card V := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) U₃
        rw [Finset.inter_comm, Finset.inter_univ, Finset.card_univ, hU3_card] at this
        exact this
      have hrX : r ∈ X := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simp [U₃, hxr.symm, hyr.symm, hzr.symm]⟩
      have hX_closed : ∀ w ∈ X, w ≠ r → parent w ∈ X := by
        intro w hwX hwr
        rw [Finset.mem_sdiff] at hwX ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [U₃, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro hEq
          have hw_in : w ∈ children x := mem_children.mpr ⟨hwr, hEq⟩
          rw [hch_x] at hw_in
          exact hwX.2 (by simp [U₃, Finset.mem_singleton.mp hw_in])
        · intro hEq
          have hw_in : w ∈ children y := mem_children.mpr ⟨hwr, hEq⟩
          rw [hmax_leaf y (hB_d y hyB)] at hw_in
          exact Finset.notMem_empty _ hw_in
        · intro hEq
          have hw_in : w ∈ children z := mem_children.mpr ⟨hwr, hEq⟩
          rw [hmax_leaf z (hB_d z hzB)] at hw_in
          exact Finset.notMem_empty _ hw_in
      have hX_conn := induce_reachable_of_closed hconn r parent hpar_adj hpar_dist X hrX hX_closed
      let W : Type := {v : V // v ∈ X}
      let G' : SimpleGraph W := G.induce (X : Set V)
      have hWcard : Fintype.card W = X.card := Fintype.card_coe X
      by_cases hC5 : Fintype.card W = 5 ∧ ∀ v : W, Audit.A3276.deg G' v = 2
      · have huX : u ∈ X := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [U₃, Finset.mem_insert, Finset.mem_singleton, not_or]
          have hyd := hB_d y hyB
          have hzd := hB_d z hzB
          exact ⟨fun h => by rw [h] at hu_d; omega, fun h => by rw [h] at hu_d; omega,
            fun h => by rw [h] at hu_d; omega⟩
        let v : V := parent z
        have hvA : v ∈ A := hB_par z hzB
        have hvx : v ≠ x := by
          intro hEq
          have hz_in : z ∈ children x := mem_children.mpr ⟨hzr, hEq⟩
          rw [hch_x] at hz_in
          exact hne_yz (Finset.mem_singleton.mp hz_in).symm
        have hvX : v ∈ X := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hvd := hA_d v hvA
          have hyd := hB_d y hyB
          have hzd := hB_d z hzB
          simp only [U₃, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hvx, fun h => by rw [h] at hvd; omega, fun h => by rw [h] at hvd; omega⟩
        have huv : G'.Adj ⟨u, huX⟩ ⟨v, hvX⟩ := hchild_adj hvA
        obtain ⟨u₂, u₃, u₄, hall, h12, h23, h34, h40⟩ :=
          cycle5_decomp hX_conn hC5.1 hC5.2 huv
        have hux : G.Adj u x := hchild_adj hxA
        have hxy : G.Adj x y := hpar_adj y hyr
        have hvz : G.Adj v z := hpar_adj z hzr
        have h_allV : ∀ w : V, w = x ∨ w = y ∨ w = z ∨
            w = u ∨ w = v ∨ w = u₂.1 ∨ w = u₃.1 ∨ w = u₄.1 := by
          intro w
          by_cases hwU : w ∈ U₃
          · simp only [U₃, Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl <;> tauto
          · have hwX : w ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩
            rcases hall ⟨w, hwX⟩ with h | h | h | h | h <;>
              [exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))))));
               exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))))))]
        have hi2 : Audit.A3276.iota G ≤ 2 := by
          by_cases hu3y : G.Adj u₃.1 y
          · -- S = {v, y} leaves ⊆ {u₄}
            let S : Finset V := {v, y}
            have hrem : Audit.A3276.rem G S ⊆ {u₄.1} := by
              intro w hw
              rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hw
              rcases h_allV w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd (Or.inr ⟨y, by simp [S], hxy⟩) hw
              · exact absurd (Or.inl (by simp [S])) hw
              · exact absurd (Or.inr ⟨y, by simp [S], hyz.symm⟩) hw
              · exact absurd (Or.inr ⟨v, by simp [S], huv⟩) hw
              · exact absurd (Or.inl (by simp [S])) hw
              · exact absurd (Or.inr ⟨v, by simp [S], h12.symm⟩) hw
              · exact absurd (Or.inr ⟨y, by simp [S], hu3y⟩) hw
              · simp
            have hi := Audit.A3276.iota_le G (isolSet_of_rem_card_le_one (by
              have := Finset.card_le_card hrem; simpa using this))
            have hSc : S.card ≤ 2 := Finset.card_le_two
            omega
          · -- ¬ G.Adj u₃ y: S = {u, v} leaves ⊆ {u₃, y}
            let S : Finset V := {u, v}
            have hiso : Audit.A3276.IsolSet G S := by
              have hsub : ∀ w ∈ Audit.A3276.rem G S, w = u₃.1 ∨ w = y := by
                intro w hw
                rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hw
                rcases h_allV w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd (Or.inr ⟨u, by simp [S], hux.symm⟩) hw
                · exact Or.inr rfl
                · exact absurd (Or.inr ⟨v, by simp [S], hvz.symm⟩) hw
                · exact absurd (Or.inl (by simp [S])) hw
                · exact absurd (Or.inl (by simp [S])) hw
                · exact absurd (Or.inr ⟨v, by simp [S], h12.symm⟩) hw
                · exact Or.inl rfl
                · exact absurd (Or.inr ⟨u, by simp [S], h40⟩) hw
              intro a ha b hb hab
              rcases hsub a ha with rfl | rfl <;> rcases hsub b hb with rfl | rfl
              · exact G.loopless.irrefl _ hab
              · exact hu3y hab
              · exact hu3y hab.symm
              · exact G.loopless.irrefl _ hab
            have hi := Audit.A3276.iota_le G hiso
            have hSc : S.card ≤ 2 := Finset.card_le_two
            omega
        omega
      · have hIH := ih (Fintype.card W) (by omega) W rfl G' hX_conn (by omega) hC5
        obtain ⟨S', hS'card, hS'iso⟩ := Audit.A3276.iota_spec G'
        have hi := lift_isolSet (G := G) (X := X) (B₁ := ∅) (u := y)
          (fun w hwX => Or.inl (by
            have hwU : w ∈ U₃ := by
              by_contra h; exact hwX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            rw [Audit.A3276.mem_nbh]
            simp only [U₃, Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl
            · exact Or.inr ⟨y, Finset.mem_singleton_self _, hpar_adj y hyr⟩
            · exact Or.inl (Finset.mem_singleton_self _)
            · exact Or.inr ⟨y, Finset.mem_singleton_self _, hyz.symm⟩))
          (fun _ ha => absurd ha (Finset.notMem_empty _))
          (fun _ ha => absurd ha (Finset.notMem_empty _))
          S' hS'iso
        omega
    -- Subcase 2.1: B is an independent set
    push Not at hB_edge
    let U : Finset V := insert u (A ∪ B)
    let B₁ : Finset V := B.filter fun y => ∀ w ∈ Finset.univ \ U, ¬ G.Adj y w
    let B₂ : Finset V := B \ B₁
    let U' : Finset V := insert u (A ∪ B₁)
    let X : Finset V := Finset.univ \ U'
    have hB1_indep : ∀ a ∈ B₁, ∀ b ∈ B₁, ¬ G.Adj a b := fun a ha b hb =>
      hB_edge a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    have hX_eq : X = (Finset.univ \ U) ∪ B₂ := by
      ext w
      simp only [X, U', U, B₂, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_insert, not_or]
      constructor
      · intro ⟨hwu, hwA, hwB1⟩
        by_cases hwB : w ∈ B
        · exact Or.inr ⟨hwB, hwB1⟩
        · exact Or.inl ⟨hwu, hwA, hwB⟩
      · rintro (⟨hwu, hwA, hwB⟩ | ⟨hwB, hwB1⟩)
        · exact ⟨hwu, hwA, fun h => hwB (Finset.mem_filter.mp h).1⟩
        · refine ⟨?_, ?_, hwB1⟩
          · intro hEq; subst hEq; have := hB_d u hwB; omega
          · intro hwA; have := hA_d w hwA; have := hB_d w hwB; omega
    have hB1_noX : ∀ a ∈ B₁, ∀ b ∈ X, ¬ G.Adj a b := by
      intro a ha b hb
      rw [hX_eq, Finset.mem_union] at hb
      rcases hb with hb_out | hb2
      · exact (Finset.mem_filter.mp ha).2 b hb_out
      · exact hB_edge a (Finset.mem_filter.mp ha).1 b (Finset.mem_sdiff.mp hb2).1
    have hU'_cov : ∀ w : V, w ∉ X → w ∈ Audit.A3276.nbh G {u} ∨ w ∈ B₁ := by
      intro w hwX
      have hwU' : w ∈ U' := by
        by_contra h; exact hwX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [U', Finset.mem_insert, Finset.mem_union] at hwU'
      rcases hwU' with rfl | hwA | hwB1
      · exact Or.inl (Audit.A3276.mem_nbh.mpr (Or.inl (Finset.mem_singleton_self _)))
      · exact Or.inl (Audit.A3276.mem_nbh.mpr (Or.inr ⟨u, Finset.mem_singleton_self _, (hchild_adj hwA).symm⟩))
      · exact Or.inr hwB1
    have hU'_card : 3 ≤ U'.card := by
      have hsub : insert u A ⊆ U' := by
        intro w hw
        simp only [U', Finset.mem_insert, Finset.mem_union] at hw ⊢
        tauto
      have hc := Finset.card_le_card hsub
      have huA : u ∉ A := fun h => by have := hA_d u h; omega
      rw [Finset.card_insert_of_notMem huA] at hc
      change 2 ≤ A.card at hu_ge2
      omega
    have hX_sum : X.card + U'.card = Fintype.card V := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) U'
      rw [Finset.inter_comm, Finset.inter_univ, Finset.card_univ] at this
      exact this
    by_cases hX0 : X = ∅
    · have hiso : Audit.A3276.IsolSet G {u} := by
        intro a ha b hb
        rw [Audit.A3276.mem_rem] at ha hb
        have haB : a ∈ B₁ := (hU'_cov a (by rw [hX0]; exact Finset.notMem_empty _)).resolve_left ha
        have hbB : b ∈ B₁ := (hU'_cov b (by rw [hX0]; exact Finset.notMem_empty _)).resolve_left hb
        exact hB1_indep a haB b hbB
      have hi := Audit.A3276.iota_le G hiso
      simp only [Finset.card_singleton] at hi
      omega
    have hur : u ≠ r := by
      intro hEq
      have hℓeq2 : ℓ = 2 := by
        have : d u = 0 := (dist_eq_zero_iff_eq hconn u r).mpr hEq
        omega
      have hU_univ : Finset.univ \ U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_sdiff] at hz
        apply hz.2
        simp only [U, Finset.mem_insert, Finset.mem_union]
        have hdz := hd_le z
        by_cases hz0 : d z = 0
        · exact Or.inl (((dist_eq_zero_iff_eq hconn z r).mp hz0).trans hEq.symm)
        · have hzr : z ≠ r := fun h => hz0 ((dist_eq_zero_iff_eq hconn z r).mpr h)
          by_cases hz1 : d z = 1
          · have hp0 : d (parent z) = 0 := by have := hpar_dist z hzr; omega
            have hpr : parent z = r := (dist_eq_zero_iff_eq hconn _ r).mp hp0
            exact Or.inr (Or.inl (mem_children.mpr ⟨hzr, hpr.trans hEq.symm⟩))
          · have hz2 : d z = 2 := by omega
            have hp1 : d (parent z) = 1 := by have := hpar_dist z hzr; omega
            have hpr_ne : parent z ≠ r := by
              intro h; have := (dist_eq_zero_iff_eq hconn (parent z) r).mpr h; change d (parent z) = 0 at this; omega
            have hpp0 : d (parent (parent z)) = 0 := by have := hpar_dist (parent z) hpr_ne; omega
            have hppr : parent (parent z) = r := (dist_eq_zero_iff_eq hconn _ r).mp hpp0
            have hpA : parent z ∈ A := mem_children.mpr ⟨hpr_ne, hppr.trans hEq.symm⟩
            exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨parent z, hpA, mem_children.mpr ⟨hzr, rfl⟩⟩))
      have hB2_empty : B₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have h1 := Finset.mem_sdiff.mp hy
        apply h1.2
        refine Finset.mem_filter.mpr ⟨h1.1, fun w hw => ?_⟩
        rw [hU_univ] at hw
        exact absurd hw (Finset.notMem_empty _)
      rw [hX_eq, hU_univ, hB2_empty, Finset.empty_union] at hX0
      exact hX0 rfl
    have hr_out : r ∈ Finset.univ \ U := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [U, Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨hur.symm, fun h => (mem_children.mp h).1 rfl, fun h => hB_ne_r r h rfl⟩
    have hrX : r ∈ X := by rw [hX_eq]; exact Finset.mem_union_left _ hr_out
    have hpu_out : parent u ∈ Finset.univ \ U := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpd := hpar_dist u hur
      simp only [U, Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨fun h => by rw [h] at hpd; omega,
        fun h => by have := hA_d _ h; omega,
        fun h => by have := hB_d _ h; omega⟩
    have hpu_X : parent u ∈ X := by rw [hX_eq]; exact Finset.mem_union_left _ hpu_out
    have hout_closed : ∀ w ∈ Finset.univ \ U, w ≠ r → parent w ∈ Finset.univ \ U := by
      intro w hw hwr
      rw [Finset.mem_sdiff] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [U, Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        exact hw.2 (by
          simp only [U, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl (mem_children.mpr ⟨hwr, hEq⟩)))
      · intro hpA
        exact hw.2 (by
          simp only [U, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨parent w, hpA, mem_children.mpr ⟨hwr, rfl⟩⟩)))
      · intro hpB
        have hw_ch : w ∈ children (parent w) := mem_children.mpr ⟨hwr, rfl⟩
        rw [hmax_leaf (parent w) (hB_d _ hpB)] at hw_ch
        exact Finset.notMem_empty _ hw_ch
    have hout_conn := induce_reachable_of_closed hconn r parent hpar_adj hpar_dist
      (Finset.univ \ U) hr_out hout_closed
    have hX_conn : ∀ a b : {v : V // v ∈ X}, (G.induce (X : Set V)).Reachable a b := by
      have hto_r : ∀ a : {v : V // v ∈ X}, (G.induce (X : Set V)).Reachable a ⟨r, hrX⟩ := by
        intro a
        have ha_mem : a.1 ∈ (Finset.univ \ U) ∪ B₂ := hX_eq ▸ a.2
        rcases Finset.mem_union.mp ha_mem with ha_out | ha2
        · obtain ⟨p⟩ := hout_conn ⟨a.1, ha_out⟩ ⟨r, hr_out⟩
          let emb : G.induce ((Finset.univ \ U : Finset V) : Set V) →g G.induce (X : Set V) :=
            ⟨fun x => ⟨x.1, hX_eq.symm ▸ Finset.mem_union_left _ x.2⟩, fun h => h⟩
          exact ⟨p.map emb⟩
        · have hnot : ¬ ∀ w ∈ Finset.univ \ U, ¬ G.Adj a.1 w := by
            intro h
            exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha2).1, h⟩)
          push Not at hnot
          obtain ⟨w, hw_out, haw⟩ := hnot
          have hwX : w ∈ X := hX_eq.symm ▸ Finset.mem_union_left _ hw_out
          have hadj : (G.induce (X : Set V)).Adj a ⟨w, hwX⟩ := haw
          obtain ⟨p⟩ := hout_conn ⟨w, hw_out⟩ ⟨r, hr_out⟩
          let emb : G.induce ((Finset.univ \ U : Finset V) : Set V) →g G.induce (X : Set V) :=
            ⟨fun x => ⟨x.1, hX_eq.symm ▸ Finset.mem_union_left _ x.2⟩, fun h => h⟩
          exact (SimpleGraph.Adj.reachable hadj).trans ⟨p.map emb⟩
      intro a b
      exact (hto_r a).trans (hto_r b).symm
    by_cases hX2 : X.card ≤ 2
    · have hiso : Audit.A3276.IsolSet G {u} := by
        intro a ha b hb hab
        rw [Audit.A3276.mem_rem] at ha hb
        by_cases haX : a ∈ X
        · by_cases hbX : b ∈ X
          · have ha_ne : a ≠ parent u := fun h => by
              subst h
              exact ha (Audit.A3276.mem_nbh.mpr (Or.inr ⟨u, Finset.mem_singleton_self _, hpar_adj u hur⟩))
            have hb_ne : b ≠ parent u := fun h => by
              subst h
              exact hb (Audit.A3276.mem_nbh.mpr (Or.inr ⟨u, Finset.mem_singleton_self _, hpar_adj u hur⟩))
            have hne_ab : a ≠ b := G.ne_of_adj hab
            have hsub : ({parent u, a, b} : Finset V) ⊆ X := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hc
            · omega
            · simp [hne_ab]
            · simp [ha_ne.symm, hb_ne.symm]
          · exact hB1_noX b ((hU'_cov b hbX).resolve_left hb) a haX hab.symm
        · have haB : a ∈ B₁ := (hU'_cov a haX).resolve_left ha
          by_cases hbX : b ∈ X
          · exact hB1_noX a haB b hbX hab
          · exact hB1_indep a haB b ((hU'_cov b hbX).resolve_left hb) hab
      have hi := Audit.A3276.iota_le G hiso
      simp only [Finset.card_singleton] at hi
      omega
    have hX3 : 3 ≤ X.card := by omega
    let W : Type := {v : V // v ∈ X}
    let G' : SimpleGraph W := G.induce (X : Set V)
    have hWcard : Fintype.card W = X.card := Fintype.card_coe X
    by_cases hC5 : Fintype.card W = 5 ∧ ∀ v : W, Audit.A3276.deg G' v = 2
    · obtain ⟨x₂, x₃, x₄, x₅, hall, h12, h23, h34, h45, h51⟩ :=
        cycle5_decomp_from_vertex hX_conn hC5.1 hC5.2 ⟨parent u, hpu_X⟩
      let S : Finset V := {u, x₃.1}
      have hiso : Audit.A3276.IsolSet G S := by
        have hrem_mem : ∀ w ∈ Audit.A3276.rem G S, w ∈ B₁ ∨ w = x₅.1 := by
          intro w hw
          rw [Audit.A3276.mem_rem] at hw
          by_cases hwX : w ∈ X
          · rcases hall ⟨w, hwX⟩ with h | h | h | h | h
            · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
              have hwEq : w = parent u := congrArg Subtype.val h
              exact Or.inr ⟨u, by simp [S], hwEq ▸ hpar_adj u hur⟩
            · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
              have hwEq : w = x₂.1 := congrArg Subtype.val h
              exact Or.inr ⟨x₃.1, by simp [S], hwEq ▸ h23⟩
            · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
              have hwEq : w = x₃.1 := congrArg Subtype.val h
              exact Or.inl (by simp [S, hwEq])
            · exfalso; apply hw; rw [Audit.A3276.mem_nbh]
              have hwEq : w = x₄.1 := congrArg Subtype.val h
              exact Or.inr ⟨x₃.1, by simp [S], hwEq ▸ h34.symm⟩
            · exact Or.inr (congrArg Subtype.val h)
          · have hnu : w ∉ Audit.A3276.nbh G {u} := fun h =>
              hw (Audit.A3276.nbh_mono (by simp [S]) h)
            exact Or.inl ((hU'_cov w hwX).resolve_left hnu)
        intro a ha b hb hab
        rcases hrem_mem a ha with haB | rfl <;> rcases hrem_mem b hb with hbB | rfl
        · exact hB1_indep a haB b hbB hab
        · exact hB1_noX a haB x₅.1 x₅.2 hab
        · exact hB1_noX b hbB x₅.1 x₅.2 hab.symm
        · exact G.loopless.irrefl _ hab
      have hi := Audit.A3276.iota_le G hiso
      have hSc : S.card ≤ 2 := Finset.card_le_two
      omega
    · have hIH := ih (Fintype.card W) (by omega) W rfl G' hX_conn (by omega) hC5
      obtain ⟨S', hS'card, hS'iso⟩ := Audit.A3276.iota_spec G'
      have hi := lift_isolSet (G := G) (X := X) (B₁ := B₁) (u := u) hU'_cov hB1_indep hB1_noX S' hS'iso
      omega

private def tightGraph (m : ℕ) : SimpleGraph (Fin (3 * m)) where
  Adj u v :=
    (u.1 / 3 = v.1 / 3 ∧ ((u.1 % 3 = 0 ∧ v.1 % 3 = 1) ∨ (u.1 % 3 = 1 ∧ v.1 % 3 = 0) ∨
      (u.1 % 3 = 1 ∧ v.1 % 3 = 2) ∨ (u.1 % 3 = 2 ∧ v.1 % 3 = 1))) ∨
    (u.1 % 3 = 0 ∧ v.1 % 3 = 0 ∧ (u.1 / 3 + 1 = v.1 / 3 ∨ v.1 / 3 + 1 = u.1 / 3))
  symm := ⟨by
    intro u v h
    rcases h with ⟨hd, h1 | h2 | h3 | h4⟩ | ⟨hu, hv, h1 | h2⟩
    · exact Or.inl ⟨hd.symm, Or.inr (Or.inl ⟨h1.2, h1.1⟩)⟩
    · exact Or.inl ⟨hd.symm, Or.inl ⟨h2.2, h2.1⟩⟩
    · exact Or.inl ⟨hd.symm, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩
    · exact Or.inl ⟨hd.symm, Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩
    · exact Or.inr ⟨hv, hu, Or.inr h1⟩
    · exact Or.inr ⟨hv, hu, Or.inl h2⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, h1 | h2⟩ <;> omega⟩

private lemma tightGraph_connected (m : ℕ) (hm : 1 ≤ m) :
    ∀ u v : Fin (3 * m), (tightGraph m).Reachable u v := by
  let v0 : Fin (3 * m) := ⟨0, by omega⟩
  have hspine : ∀ k : ℕ, (hk : 3 * k < 3 * m) →
      (tightGraph m).Reachable ⟨3 * k, hk⟩ v0 := by
    intro k
    induction k with
    | zero => intro hk; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : 3 * k < 3 * m := by omega
      have hadj : (tightGraph m).Adj ⟨3 * (k + 1), hk⟩ ⟨3 * k, hk'⟩ :=
        Or.inr ⟨by dsimp only; omega, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hk')
  have hto0 : ∀ u : Fin (3 * m), (tightGraph m).Reachable u v0 := by
    intro u
    have hbase : 3 * (u.1 / 3) < 3 * m := by omega
    have hmid : 3 * (u.1 / 3) + 1 < 3 * m := by omega
    have h1 : (tightGraph m).Reachable u ⟨3 * (u.1 / 3), hbase⟩ := by
      have hmod : u.1 % 3 = 0 ∨ u.1 % 3 = 1 ∨ u.1 % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hEq : u = ⟨3 * (u.1 / 3), hbase⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl hEq⟩
      · have hadj : (tightGraph m).Adj u ⟨3 * (u.1 / 3), hbase⟩ :=
          Or.inl ⟨by dsimp only; omega, Or.inr (Or.inl ⟨h1, by dsimp only; omega⟩)⟩
        exact SimpleGraph.Adj.reachable hadj
      · have ha1 : (tightGraph m).Adj u ⟨3 * (u.1 / 3) + 1, hmid⟩ :=
          Or.inl ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inr ⟨h2, by dsimp only; omega⟩))⟩
        have ha2 : (tightGraph m).Adj ⟨3 * (u.1 / 3) + 1, hmid⟩ ⟨3 * (u.1 / 3), hbase⟩ :=
          Or.inl ⟨by dsimp only; omega, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
        exact (SimpleGraph.Adj.reachable ha1).trans (SimpleGraph.Adj.reachable ha2)
    exact h1.trans (hspine (u.1 / 3) hbase)
  intro u v
  exact (hto0 u).trans (hto0 v).symm

private lemma tightGraph_iota (m : ℕ) (_hm : 1 ≤ m) :
    Audit.A3276.iota (tightGraph m) = m := by
  classical
  have hle : Audit.A3276.iota (tightGraph m) ≤ m := by
    let f : Fin m → Fin (3 * m) := fun i => ⟨3 * i.1 + 1, by omega⟩
    let S : Finset (Fin (3 * m)) := Finset.univ.image f
    have hrem : Audit.A3276.rem (tightGraph m) S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh] at hv
      let i : Fin m := ⟨v.1 / 3, by omega⟩
      have hfi : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
      have hmod : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact hv (Or.inr ⟨f i, hfi, Or.inl ⟨by dsimp [f, i]; omega,
          Or.inl ⟨h0, by dsimp [f, i]; omega⟩⟩⟩)
      · have hEq : v = f i := Fin.ext (by dsimp [f, i]; omega)
        exact hv (Or.inl (hEq ▸ hfi))
      · exact hv (Or.inr ⟨f i, hfi, Or.inl ⟨by dsimp [f, i]; omega,
          Or.inr (Or.inr (Or.inr ⟨h2, by dsimp [f, i]; omega⟩))⟩⟩)
    have hiso : Audit.A3276.IsolSet (tightGraph m) S := by
      intro u hu; rw [hrem] at hu; exact absurd hu (Finset.notMem_empty _)
    have hi := Audit.A3276.iota_le (tightGraph m) hiso
    have hSc : S.card ≤ m := by
      calc
        S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
    omega
  have hge : m ≤ Audit.A3276.iota (tightGraph m) := by
    obtain ⟨S, hScard, hSiso⟩ := Audit.A3276.iota_spec (tightGraph m)
    let proj : Fin (3 * m) → Fin m := fun x => ⟨x.1 / 3, by omega⟩
    have hsurj : (Finset.univ : Finset (Fin m)) ⊆ S.image proj := by
      intro i _
      by_contra hnot
      have hno : ∀ x ∈ S, x.1 / 3 ≠ i.1 := by
        intro x hx hEq
        exact hnot (Finset.mem_image.mpr ⟨x, hx, Fin.ext hEq⟩)
      let a : Fin (3 * m) := ⟨3 * i.1 + 1, by omega⟩
      let b : Fin (3 * m) := ⟨3 * i.1 + 2, by omega⟩
      have ha_rem : a ∈ Audit.A3276.rem (tightGraph m) S := by
        rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh]
        rintro (h | ⟨x, hx, hax⟩)
        · exact hno a h (by dsimp [a]; omega)
        · rcases hax with ⟨hd, _⟩ | ⟨ha0, _, _⟩
          · exact hno x hx (by dsimp [a] at hd; omega)
          · dsimp [a] at ha0; omega
      have hb_rem : b ∈ Audit.A3276.rem (tightGraph m) S := by
        rw [Audit.A3276.mem_rem, Audit.A3276.mem_nbh]
        rintro (h | ⟨x, hx, hbx⟩)
        · exact hno b h (by dsimp [b]; omega)
        · rcases hbx with ⟨hd, _⟩ | ⟨hb0, _, _⟩
          · exact hno x hx (by dsimp [b] at hd; omega)
          · dsimp [b] at hb0; omega
      have hab : (tightGraph m).Adj a b :=
        Or.inl ⟨by dsimp [a, b]; omega, Or.inr (Or.inr (Or.inl ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩))⟩
      exact hSiso a ha_rem b hb_rem hab
    have hc := Finset.card_le_card hsurj
    have hle' : (S.image proj).card ≤ S.card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  omega

theorem solution : Audit.A3276.claim_5 := by
  constructor
  · intro α _ _ G hconn hge3 hnotc5
    exact iota_bound_strong (Fintype.card α) α rfl G hconn hge3 hnotc5
  · intro m hm
    exact ⟨tightGraph m, tightGraph_connected m hm, tightGraph_iota m hm⟩

end Sub.S6225
