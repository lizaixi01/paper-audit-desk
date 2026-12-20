import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8875

open SimpleGraph

abbrev Vtx (α : Type*) (p q : ℕ) := α ⊕ (Fin p ⊕ Fin q)

noncomputable def attach {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) : SimpleGraph (Vtx α p q) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr (Sum.inl i) => x = w ∧ i.val = 0
    | Sum.inr (Sum.inl i), Sum.inl x => x = w ∧ i.val = 0
    | Sum.inl x, Sum.inr (Sum.inr j) => x = w ∧ j.val = 0
    | Sum.inr (Sum.inr j), Sum.inl x => x = w ∧ j.val = 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl i') => i.val + 1 = i'.val ∨ i'.val + 1 = i.val
    | Sum.inr (Sum.inr j), Sum.inr (Sum.inr j') => j.val + 1 = j'.val ∨ j'.val + 1 = j.val
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u with
    | inl x =>
      cases v with
      | inl y => simpa using h.symm
      | inr b =>
        cases b with
        | inl i => simpa [and_comm] using h.symm
        | inr j => simpa [and_comm] using h.symm
    | inr a =>
      cases a with
      | inl i =>
        cases v with
        | inl x => simpa [and_comm] using h.symm
        | inr b =>
          cases b with
          | inl i' => simpa [or_comm] using h.symm
          | inr j => exact h
      | inr j =>
        cases v with
        | inl x => simpa [and_comm] using h.symm
        | inr b =>
          cases b with
          | inl i => exact h
          | inr j' => simpa [or_comm] using h.symm⟩
  loopless := ⟨by
    intro u
    cases u with
    | inl x => simp
    | inr a =>
      cases a with
      | inl i => simp
      | inr j => simp⟩

@[simp] lemma attach_adj_core {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {x y : α} :
    (attach G w p q).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by
  simp [attach]

@[simp] lemma attach_adj_P0 {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {x : α} {i : Fin p} :
    (attach G w p q).Adj (Sum.inl x) (Sum.inr (Sum.inl i)) ↔ x = w ∧ i.val = 0 := by
  simp [attach]

@[simp] lemma attach_adj_P0' {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {x : α} {i : Fin p} :
    (attach G w p q).Adj (Sum.inr (Sum.inl i)) (Sum.inl x) ↔ x = w ∧ i.val = 0 := by
  simp [attach]

@[simp] lemma attach_adj_Q0 {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {x : α} {j : Fin q} :
    (attach G w p q).Adj (Sum.inl x) (Sum.inr (Sum.inr j)) ↔ x = w ∧ j.val = 0 := by
  simp [attach]

@[simp] lemma attach_adj_Q0' {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {x : α} {j : Fin q} :
    (attach G w p q).Adj (Sum.inr (Sum.inr j)) (Sum.inl x) ↔ x = w ∧ j.val = 0 := by
  simp [attach]

@[simp] lemma attach_adj_PP {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {i i' : Fin p} :
    (attach G w p q).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) ↔
      i.val + 1 = i'.val ∨ i'.val + 1 = i.val := by
  simp [attach]

@[simp] lemma attach_adj_QQ {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {j j' : Fin q} :
    (attach G w p q).Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j')) ↔
      j.val + 1 = j'.val ∨ j'.val + 1 = j.val := by
  simp [attach]

@[simp] lemma attach_adj_PQ {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {i : Fin p} {j : Fin q} :
    ¬ (attach G w p q).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by
  simp [attach]

@[simp] lemma attach_adj_QP {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {i : Fin p} {j : Fin q} :
    ¬ (attach G w p q).Adj (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) := by
  simp [attach]

theorem walk_pot_le {β : Type*} {H : SimpleGraph β} {φ : β → ℤ}
    (hφ : ∀ {u v : β}, H.Adj u v → φ v ≤ φ u + 1)
    {u v : β} (p : H.Walk u v) : φ v ≤ φ u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons hadj p' ih =>
      rename_i u v w
      have h1 : φ v ≤ φ u + 1 := hφ hadj
      have h2 : φ w ≤ φ v + (p'.length : ℤ) := ih
      calc φ w ≤ φ v + (p'.length : ℤ) := h2
        _ ≤ (φ u + 1) + (p'.length : ℤ) := by linarith
        _ = φ u + ((p'.length + 1 : ℕ) : ℤ) := by push_cast; ring

theorem pot_dist_le {β : Type*} {H : SimpleGraph β} {φ : β → ℤ}
    (hφ : ∀ {u v : β}, H.Adj u v → φ v ≤ φ u + 1)
    {u v : β} {d : ℕ} (h : (d : ℤ) = φ v - φ u) :
    (d : ℕ∞) ≤ H.edist u v := by
  unfold SimpleGraph.edist
  refine le_iInf fun p => ?_
  have hp := walk_pot_le hφ p
  have hle : (d : ℤ) ≤ (p.length : ℤ) := by linarith
  have hle' : d ≤ p.length := by exact_mod_cast hle
  exact_mod_cast hle'

theorem pot_dist_le_abs {β : Type*} {H : SimpleGraph β} {φ : β → ℤ}
    (hφ : ∀ {u v : β}, H.Adj u v → φ v ≤ φ u + 1)
    {u v : β} {d : ℕ} (h : (d : ℤ) = |φ v - φ u|) :
    (d : ℕ∞) ≤ H.edist u v := by
  rcases le_total (φ v) (φ u) with hle | hle
  · have h' : (d : ℤ) = φ u - φ v := by
      rw [h, abs_of_nonpos (by linarith)]
      ring
    have := pot_dist_le (u := v) (v := u) hφ h'
    rwa [SimpleGraph.edist_comm] at this
  · have h' : (d : ℤ) = φ v - φ u := by
      rw [h, abs_of_nonneg (by linarith)]
    exact pot_dist_le hφ h'

/-- 把底图嵌入附加路径后的图 -/
def attachHom {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) : G →g attach G w p q where
  toFun := Sum.inl
  map_rel' := by intro x y h; exact attach_adj_core.mpr h

/-- 从 w 沿第一条路走到深度 n+1 的顶点 -/
noncomputable def walkP {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) :
    (n : ℕ) → (hn : n < p) → (attach G w p q).Walk (Sum.inl w) (Sum.inr (Sum.inl ⟨n, hn⟩))
  | 0, _ => Walk.cons (by rw [attach_adj_P0]; exact ⟨rfl, rfl⟩) Walk.nil
  | k + 1, hn =>
      (walkP G w p q k (by omega)).append
        (Walk.cons (by rw [attach_adj_PP]; left; rfl) Walk.nil)

theorem walkP_len {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) :
    ∀ (n : ℕ) (hn : n < p), (walkP G w p q n hn).length = n + 1
  | 0, _ => by simp [walkP]
  | k + 1, hn => by
      simp only [walkP, Walk.length_append, Walk.length_cons, Walk.length_nil]
      rw [walkP_len G w p q k (by omega)]

/-- 从 w 沿第二条路走到深度 n+1 的顶点 -/
noncomputable def walkQ {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) :
    (n : ℕ) → (hn : n < q) → (attach G w p q).Walk (Sum.inl w) (Sum.inr (Sum.inr ⟨n, hn⟩))
  | 0, _ => Walk.cons (by rw [attach_adj_Q0]; exact ⟨rfl, rfl⟩) Walk.nil
  | k + 1, hn =>
      (walkQ G w p q k (by omega)).append
        (Walk.cons (by rw [attach_adj_QQ]; left; rfl) Walk.nil)

theorem walkQ_len {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) :
    ∀ (n : ℕ) (hn : n < q), (walkQ G w p q n hn).length = n + 1
  | 0, _ => by simp [walkQ]
  | k + 1, hn => by
      simp only [walkQ, Walk.length_append, Walk.length_cons, Walk.length_nil]
      rw [walkQ_len G w p q k (by omega)]

/-- 第一条路上向前走 d 步 -/
noncomputable def walkPfwd {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) (a : ℕ) (ha : a < p) :
    (d : ℕ) → (hd : a + d < p) →
      (attach G w p q).Walk (Sum.inr (Sum.inl ⟨a, ha⟩)) (Sum.inr (Sum.inl ⟨a + d, hd⟩))
  | 0, _ => Walk.nil
  | d + 1, hd =>
      (walkPfwd G w p q a ha d (by omega)).append
        (Walk.cons (by rw [attach_adj_PP]; left; simp; omega) Walk.nil)

theorem walkPfwd_len {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) (a : ℕ) (ha : a < p) :
    ∀ (d : ℕ) (hd : a + d < p), (walkPfwd G w p q a ha d hd).length = d
  | 0, _ => by simp [walkPfwd]
  | d + 1, hd => by
      simp only [walkPfwd, Walk.length_append, Walk.length_cons, Walk.length_nil]
      rw [walkPfwd_len G w p q a ha d (by omega)]

/-- 第二条路上向前走 d 步 -/
noncomputable def walkQfwd {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) (a : ℕ) (ha : a < q) :
    (d : ℕ) → (hd : a + d < q) →
      (attach G w p q).Walk (Sum.inr (Sum.inr ⟨a, ha⟩)) (Sum.inr (Sum.inr ⟨a + d, hd⟩))
  | 0, _ => Walk.nil
  | d + 1, hd =>
      (walkQfwd G w p q a ha d (by omega)).append
        (Walk.cons (by rw [attach_adj_QQ]; left; simp; omega) Walk.nil)

theorem walkQfwd_len {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) (a : ℕ) (ha : a < q) :
    ∀ (d : ℕ) (hd : a + d < q), (walkQfwd G w p q a ha d hd).length = d
  | 0, _ => by simp [walkQfwd]
  | d + 1, hd => by
      simp only [walkQfwd, Walk.length_append, Walk.length_cons, Walk.length_nil]
      rw [walkQfwd_len G w p q a ha d (by omega)]

/-! ### 势函数 -/

noncomputable def potA {α : Type*} (G : SimpleGraph α) (x w : α) (p q : ℕ) : Vtx α p q → ℤ
  | Sum.inl z => (G.dist x z : ℤ)
  | Sum.inr (Sum.inl i) => (G.dist x w : ℤ) + ((i.val + 1 : ℕ) : ℤ)
  | Sum.inr (Sum.inr j) => (G.dist x w : ℤ) + ((j.val + 1 : ℕ) : ℤ)

theorem potA_adj {α : Type*} {G : SimpleGraph α} {w x : α} {p q : ℕ} {u v : Vtx α p q}
    (h : (attach G w p q).Adj u v) :
    |potA G x w p q v - potA G x w p q u| ≤ 1 := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
        simp only [attach_adj_core] at h
        simp only [potA]
        rw [abs_le]
        rcases h.diff_dist_adj (u := x) with h1 | h1 | h1 <;> omega
    | inr b =>
        cases b with
        | inl i =>
            simp only [attach_adj_P0] at h
            obtain ⟨rfl, hi⟩ := h
            simp only [potA, hi]
            rw [abs_le]
            omega
        | inr j =>
            simp only [attach_adj_Q0] at h
            obtain ⟨rfl, hj⟩ := h
            simp only [potA, hj]
            rw [abs_le]
            omega
  | inr a =>
    cases a with
    | inl i =>
        cases v with
        | inl b =>
            simp only [attach_adj_P0'] at h
            obtain ⟨rfl, hi⟩ := h
            simp only [potA, hi]
            rw [abs_le]
            omega
        | inr b =>
            cases b with
            | inl i' =>
                simp only [attach_adj_PP] at h
                simp only [potA]
                rw [abs_le]
                omega
            | inr j =>
                simp only [attach_adj_PQ] at h
    | inr j =>
        cases v with
        | inl b =>
            simp only [attach_adj_Q0'] at h
            obtain ⟨rfl, hj⟩ := h
            simp only [potA, hj]
            rw [abs_le]
            omega
        | inr b =>
            cases b with
            | inl i =>
                simp only [attach_adj_QP] at h
            | inr j' =>
                simp only [attach_adj_QQ] at h
                simp only [potA]
                rw [abs_le]
                omega

noncomputable def potB {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) : Vtx α p q → ℤ
  | Sum.inl z => -(G.dist w z : ℤ)
  | Sum.inr (Sum.inl i) => ((i.val + 1 : ℕ) : ℤ)
  | Sum.inr (Sum.inr j) => ((j.val + 1 : ℕ) : ℤ)

theorem potB_adj {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {u v : Vtx α p q}
    (h : (attach G w p q).Adj u v) :
    |potB G w p q v - potB G w p q u| ≤ 1 := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
        simp only [attach_adj_core] at h
        simp only [potB]
        rw [abs_le]
        rcases h.diff_dist_adj (u := w) with h1 | h1 | h1 <;> omega
    | inr b =>
        cases b with
        | inl i =>
            simp only [attach_adj_P0] at h
            obtain ⟨rfl, hi⟩ := h
            simp [potB, hi]
        | inr j =>
            simp only [attach_adj_Q0] at h
            obtain ⟨rfl, hj⟩ := h
            simp [potB, hj]
  | inr a =>
    cases a with
    | inl i =>
        cases v with
        | inl b =>
            simp only [attach_adj_P0'] at h
            obtain ⟨rfl, hi⟩ := h
            simp [potB, hi]
        | inr b =>
            cases b with
            | inl i' =>
                simp only [attach_adj_PP] at h
                simp only [potB]
                rw [abs_le]
                omega
            | inr j =>
                simp only [attach_adj_PQ] at h
    | inr j =>
        cases v with
        | inl b =>
            simp only [attach_adj_Q0'] at h
            obtain ⟨rfl, hj⟩ := h
            simp [potB, hj]
        | inr b =>
            cases b with
            | inl i =>
                simp only [attach_adj_QP] at h
            | inr j' =>
                simp only [attach_adj_QQ] at h
                simp only [potB]
                rw [abs_le]
                omega

noncomputable def potC (α : Type*) (p q : ℕ) : Vtx α p q → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => -((i.val + 1 : ℕ) : ℤ)
  | Sum.inr (Sum.inr j) => ((j.val + 1 : ℕ) : ℤ)

theorem potC_adj {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} {u v : Vtx α p q}
    (h : (attach G w p q).Adj u v) :
    |potC α p q v - potC α p q u| ≤ 1 := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
        simp only [attach_adj_core] at h
        simp only [potC]
        rw [abs_le]
        omega
    | inr b =>
        cases b with
        | inl i =>
            simp only [attach_adj_P0] at h
            obtain ⟨rfl, hi⟩ := h
            simp only [potC, hi]
            rw [abs_le]
            omega
        | inr j =>
            simp only [attach_adj_Q0] at h
            obtain ⟨rfl, hj⟩ := h
            simp only [potC, hj]
            rw [abs_le]
            omega
  | inr a =>
    cases a with
    | inl i =>
        cases v with
        | inl b =>
            simp only [attach_adj_P0'] at h
            obtain ⟨rfl, hi⟩ := h
            simp only [potC, hi]
            rw [abs_le]
            omega
        | inr b =>
            cases b with
            | inl i' =>
                simp only [attach_adj_PP] at h
                simp only [potC]
                rw [abs_le]
                omega
            | inr j =>
                simp only [attach_adj_PQ] at h
    | inr j =>
        cases v with
        | inl b =>
            simp only [attach_adj_Q0'] at h
            obtain ⟨rfl, hj⟩ := h
            simp only [potC, hj]
            rw [abs_le]
            omega
        | inr b =>
            cases b with
            | inl i =>
                simp only [attach_adj_QP] at h
            | inr j' =>
                simp only [attach_adj_QQ] at h
                simp only [potC]
                rw [abs_le]
                omega



theorem abs_le_one {a b : ℤ} (h : |b - a| ≤ 1) : b ≤ a + 1 := by
  rw [abs_le] at h
  omega


theorem vtx_P_eq {α : Type*} {p q : ℕ} {a b : Fin p} (h : a = b) :
    (Sum.inr (Sum.inl a) : Vtx α p q) = Sum.inr (Sum.inl b) := by
  rw [h]

theorem vtx_Q_eq {α : Type*} {p q : ℕ} {a b : Fin q} (h : a = b) :
    (Sum.inr (Sum.inr a) : Vtx α p q) = Sum.inr (Sum.inr b) := by
  rw [h]


noncomputable def mapCore {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) {x y : α} :
    G.Walk x y → (attach G w p q).Walk (Sum.inl x) (Sum.inl y)
  | Walk.nil => Walk.nil
  | Walk.cons h p' => Walk.cons (attach_adj_core.mpr h) (mapCore G w p q p')

theorem mapCore_len {α : Type*} (G : SimpleGraph α) (w : α) (p q : ℕ) {x y : α} :
    ∀ (pth : G.Walk x y), (mapCore G w p q pth).length = pth.length
  | Walk.nil => rfl
  | Walk.cons h p' => by simp [mapCore, mapCore_len G w p q p']

theorem attach_core_core_ge {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (x z : α) :
    G.edist x z ≤ (attach G w p q).edist (Sum.inl x) (Sum.inl z) := by
  have hφ : ∀ {u v : Vtx α p q}, (attach G w p q).Adj u v →
      potA G x w p q v ≤ potA G x w p q u + 1 := fun h => abs_le_one (potA_adj h)
  have hd : ((G.dist x z : ℕ) : ℤ) =
      potA G x w p q (Sum.inl z) - potA G x w p q (Sum.inl x) := by
    simp [potA]
  have h := pot_dist_le hφ hd
  rwa [Reachable.coe_dist_eq_edist (hconn x z)] at h

theorem attach_edist_core_core {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (x z : α) :
    (attach G w p q).edist (Sum.inl x) (Sum.inl z) = G.edist x z :=
  le_antisymm ((attachHom G w p q).edist_le x z) (attach_core_core_ge hconn x z)

theorem attach_core_P_ge {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (x : α) (i : Fin p) :
    ((G.dist x w + (i.val + 1) : ℕ) : ℕ∞) ≤
      (attach G w p q).edist (Sum.inl x) (Sum.inr (Sum.inl i)) := by
  have hφ : ∀ {u v : Vtx α p q}, (attach G w p q).Adj u v →
      potB G w p q v ≤ potB G w p q u + 1 := fun h => abs_le_one (potB_adj h)
  have hd : ((G.dist x w + (i.val + 1) : ℕ) : ℤ) =
      potB G w p q (Sum.inr (Sum.inl i)) - potB G w p q (Sum.inl x) := by
    simp only [potB]
    rw [SimpleGraph.dist_comm (u := w) (v := x)]
    push_cast
    ring
  exact pot_dist_le hφ hd

theorem attach_core_P_le {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (x : α) (i : Fin p) :
    (attach G w p q).edist (Sum.inl x) (Sum.inr (Sum.inl i)) ≤
      ((G.dist x w + (i.val + 1) : ℕ) : ℕ∞) := by
  obtain ⟨pth, hpth⟩ := (hconn x w).exists_walk_length_eq_dist
  let p1 : (attach G w p q).Walk (Sum.inl x) (Sum.inl w) := mapCore G w p q pth
  let p2 : (attach G w p q).Walk (Sum.inl w) (Sum.inr (Sum.inl i)) :=
    (walkP G w p q i.val i.isLt).copy rfl (vtx_P_eq (Fin.ext rfl))
  let hwalk : (attach G w p q).Walk (Sum.inl x) (Sum.inr (Sum.inl i)) := p1.append p2
  have hlen : hwalk.length = G.dist x w + (i.val + 1) := by
    simp only [hwalk, p1, p2]
    rw [Walk.length_append, Walk.length_copy, mapCore_len, hpth, walkP_len]
  simpa [hlen] using edist_le hwalk

theorem attach_edist_core_P {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (x : α) (i : Fin p) :
    (attach G w p q).edist (Sum.inl x) (Sum.inr (Sum.inl i)) =
      ((G.dist x w + (i.val + 1) : ℕ) : ℕ∞) :=
  le_antisymm (attach_core_P_le hconn x i) (attach_core_P_ge x i)

theorem attach_core_Q_ge {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (x : α) (j : Fin q) :
    ((G.dist x w + (j.val + 1) : ℕ) : ℕ∞) ≤
      (attach G w p q).edist (Sum.inl x) (Sum.inr (Sum.inr j)) := by
  have hφ : ∀ {u v : Vtx α p q}, (attach G w p q).Adj u v →
      potB G w p q v ≤ potB G w p q u + 1 := fun h => abs_le_one (potB_adj h)
  have hd : ((G.dist x w + (j.val + 1) : ℕ) : ℤ) =
      potB G w p q (Sum.inr (Sum.inr j)) - potB G w p q (Sum.inl x) := by
    simp only [potB]
    rw [SimpleGraph.dist_comm (u := w) (v := x)]
    push_cast
    ring
  exact pot_dist_le hφ hd

theorem attach_core_Q_le {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (x : α) (j : Fin q) :
    (attach G w p q).edist (Sum.inl x) (Sum.inr (Sum.inr j)) ≤
      ((G.dist x w + (j.val + 1) : ℕ) : ℕ∞) := by
  obtain ⟨pth, hpth⟩ := (hconn x w).exists_walk_length_eq_dist
  let p1 : (attach G w p q).Walk (Sum.inl x) (Sum.inl w) := mapCore G w p q pth
  let p2 : (attach G w p q).Walk (Sum.inl w) (Sum.inr (Sum.inr j)) :=
    (walkQ G w p q j.val j.isLt).copy rfl (vtx_Q_eq (Fin.ext rfl))
  let hwalk : (attach G w p q).Walk (Sum.inl x) (Sum.inr (Sum.inr j)) := p1.append p2
  have hlen : hwalk.length = G.dist x w + (j.val + 1) := by
    simp only [hwalk, p1, p2]
    rw [Walk.length_append, Walk.length_copy, mapCore_len, hpth, walkQ_len]
  simpa [hlen] using edist_le hwalk

theorem attach_edist_core_Q {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (x : α) (j : Fin q) :
    (attach G w p q).edist (Sum.inl x) (Sum.inr (Sum.inr j)) =
      ((G.dist x w + (j.val + 1) : ℕ) : ℕ∞) :=
  le_antisymm (attach_core_Q_le hconn x j) (attach_core_Q_ge x j)

theorem attach_edist_P_core {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (i : Fin p) (z : α) :
    (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inl z) =
      ((G.dist w z + (i.val + 1) : ℕ) : ℕ∞) := by
  rw [SimpleGraph.edist_comm]
  rw [attach_edist_core_P hconn z i, SimpleGraph.dist_comm (u := z) (v := w)]

theorem attach_edist_Q_core {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (j : Fin q) (z : α) :
    (attach G w p q).edist (Sum.inr (Sum.inr j)) (Sum.inl z) =
      ((G.dist w z + (j.val + 1) : ℕ) : ℕ∞) := by
  rw [SimpleGraph.edist_comm]
  rw [attach_edist_core_Q hconn z j, SimpleGraph.dist_comm (u := z) (v := w)]

theorem attach_edist_P_w {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (i : Fin p) :
    (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inl w) =
      (((i.val + 1 : ℕ)) : ℕ∞) := by
  rw [attach_edist_P_core hconn i w]
  simp

theorem attach_edist_Q_w {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hconn : G.Connected)
    (j : Fin q) :
    (attach G w p q).edist (Sum.inr (Sum.inr j)) (Sum.inl w) =
      (((j.val + 1 : ℕ)) : ℕ∞) := by
  rw [attach_edist_Q_core hconn j w]
  simp

theorem attach_P_Q_ge {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (i : Fin p) (j : Fin q) :
    (((i.val + 1) + (j.val + 1) : ℕ) : ℕ∞) ≤
      (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by
  have hφ : ∀ {u v : Vtx α p q}, (attach G w p q).Adj u v →
      potC α p q v ≤ potC α p q u + 1 := fun h => abs_le_one (potC_adj h)
  have hd : (((i.val + 1) + (j.val + 1) : ℕ) : ℤ) =
      potC α p q (Sum.inr (Sum.inr j)) - potC α p q (Sum.inr (Sum.inl i)) := by
    simp only [potC]
    push_cast
    ring
  exact pot_dist_le hφ hd

theorem attach_P_Q_le {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (i : Fin p) (j : Fin q) :
    (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) ≤
      (((i.val + 1) + (j.val + 1) : ℕ) : ℕ∞) := by
  let w1 : (attach G w p q).Walk (Sum.inr (Sum.inl i)) (Sum.inl w) :=
    (walkP G w p q i.val i.isLt).reverse.copy (vtx_P_eq (Fin.ext rfl)) rfl
  let w2 : (attach G w p q).Walk (Sum.inl w) (Sum.inr (Sum.inr j)) :=
    (walkQ G w p q j.val j.isLt).copy rfl (vtx_Q_eq (Fin.ext rfl))
  let hwalk : (attach G w p q).Walk (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := w1.append w2
  have hlen : hwalk.length = (i.val + 1) + (j.val + 1) := by
    simp only [hwalk, w1, w2]
    rw [Walk.length_append, Walk.length_copy, Walk.length_copy, Walk.length_reverse, walkP_len, walkQ_len]
  simpa [hlen] using edist_le hwalk

theorem attach_edist_P_Q {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (i : Fin p) (j : Fin q) :
    (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) =
      (((i.val + 1) + (j.val + 1) : ℕ) : ℕ∞) :=
  le_antisymm (attach_P_Q_le i j) (attach_P_Q_ge i j)

theorem attach_edist_Q_P {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (j : Fin q) (i : Fin p) :
    (attach G w p q).edist (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) =
      (((i.val + 1) + (j.val + 1) : ℕ) : ℕ∞) := by
  rw [SimpleGraph.edist_comm]
  exact attach_edist_P_Q i j

theorem attach_PP_upper {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (i i' : Fin p) :
    (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) ≤
      ((max i.val (p - 1 - i.val) : ℕ) : ℕ∞) := by
  rcases le_total i.val i'.val with h | h
  · let hwalk : (attach G w p q).Walk (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) :=
      (walkPfwd G w p q i.val i.isLt (i'.val - i.val) (by omega)).copy
        (vtx_P_eq (Fin.ext rfl)) (vtx_P_eq (Fin.ext (by simp <;> omega)))
    have hlen : hwalk.length = i'.val - i.val := by
      simp [hwalk, Walk.length_copy, walkPfwd_len]
    have hd_le : i'.val - i.val ≤ max i.val (p - 1 - i.val) := by
      have h1 : i'.val ≤ p - 1 := by omega
      by_cases hc : i'.val - i.val ≤ i.val
      · exact le_trans hc (le_max_left _ _)
      · exact le_trans (by omega) (le_max_right _ _)
    calc (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i'))
        ≤ ((i'.val - i.val : ℕ) : ℕ∞) := by simpa [hlen] using edist_le hwalk
      _ ≤ _ := by exact_mod_cast hd_le
  · let hwalk : (attach G w p q).Walk (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) :=
      ((walkPfwd G w p q i'.val i'.isLt (i.val - i'.val) (by omega)).copy
        (vtx_P_eq (Fin.ext rfl)) (vtx_P_eq (Fin.ext (by simp <;> omega)))).reverse
    have hlen : hwalk.length = i.val - i'.val := by
      simp [hwalk, Walk.length_copy, walkPfwd_len, Walk.length_reverse]
    have hd_le : i.val - i'.val ≤ max i.val (p - 1 - i.val) := by
      have h1 : i'.val ≤ p - 1 := by omega
      have h2 : i.val - i'.val ≤ i.val := by omega
      exact le_trans h2 (le_max_left _ _)
    calc (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i'))
        ≤ ((i.val - i'.val : ℕ) : ℕ∞) := by simpa [hlen] using edist_le hwalk
      _ ≤ _ := by exact_mod_cast hd_le

theorem attach_QQ_upper {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (j j' : Fin q) :
    (attach G w p q).edist (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j')) ≤
      ((max j.val (q - 1 - j.val) : ℕ) : ℕ∞) := by
  rcases le_total j.val j'.val with h | h
  · let hwalk : (attach G w p q).Walk (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j')) :=
      (walkQfwd G w p q j.val j.isLt (j'.val - j.val) (by omega)).copy
        (vtx_Q_eq (Fin.ext rfl)) (vtx_Q_eq (Fin.ext (by simp <;> omega)))
    have hlen : hwalk.length = j'.val - j.val := by
      simp [hwalk, Walk.length_copy, walkQfwd_len]
    have hd_le : j'.val - j.val ≤ max j.val (q - 1 - j.val) := by
      have h1 : j'.val ≤ q - 1 := by omega
      by_cases hc : j'.val - j.val ≤ j.val
      · exact le_trans hc (le_max_left _ _)
      · exact le_trans (by omega) (le_max_right _ _)
    calc (attach G w p q).edist (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j'))
        ≤ ((j'.val - j.val : ℕ) : ℕ∞) := by simpa [hlen] using edist_le hwalk
      _ ≤ _ := by exact_mod_cast hd_le
  · let hwalk : (attach G w p q).Walk (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j')) :=
      ((walkQfwd G w p q j'.val j'.isLt (j.val - j'.val) (by omega)).copy
        (vtx_Q_eq (Fin.ext rfl)) (vtx_Q_eq (Fin.ext (by simp <;> omega)))).reverse
    have hlen : hwalk.length = j.val - j'.val := by
      simp [hwalk, Walk.length_copy, walkQfwd_len, Walk.length_reverse]
    have hd_le : j.val - j'.val ≤ max j.val (q - 1 - j.val) := by
      have h1 : j'.val ≤ q - 1 := by omega
      have h2 : j.val - j'.val ≤ j.val := by omega
      exact le_trans h2 (le_max_left _ _)
    calc (attach G w p q).edist (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j'))
        ≤ ((j.val - j'.val : ℕ) : ℕ∞) := by simpa [hlen] using edist_le hwalk
      _ ≤ _ := by exact_mod_cast hd_le

theorem attach_P_last_ge {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} (hp : 1 ≤ p) (i : Fin p) :
    ((p - (i.val + 1) : ℕ) : ℕ∞) ≤
      (attach G w p q).edist (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl ⟨p - 1, by omega⟩)) := by
  have hφ : ∀ {u v : Vtx α p q}, (attach G w p q).Adj u v →
      potB G w p q v ≤ potB G w p q u + 1 := fun h => abs_le_one (potB_adj h)
  have hd : ((p - (i.val + 1) : ℕ) : ℤ) =
      potB G w p q (Sum.inr (Sum.inl ⟨p - 1, by omega⟩)) - potB G w p q (Sum.inr (Sum.inl i)) := by
    simp only [potB]
    push_cast
    omega
  exact pot_dist_le hφ hd


/-! ### 离心率公式 -/

noncomputable def eccN {α : Type*} (G : SimpleGraph α) [Fintype α] (v : α) : ℕ := (G.eccent v).toNat

theorem toNat_max_fin {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (max a b).toNat = max a.toNat b.toNat := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (ENat.toNat_le_toNat h hb)]
  · rw [max_eq_left h, max_eq_left (ENat.toNat_le_toNat h ha)]

theorem eccent_ne_top_of_connected {α : Type*} {G : SimpleGraph α} [Finite α] (hconn : G.Connected) (v : α) :
    G.eccent v ≠ ⊤ := by
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite v
  rw [← hz]
  exact edist_ne_top_iff_reachable.mpr (hconn v z)

theorem dist_le_eccN {α : Type*} {G : SimpleGraph α} [Fintype α] (hconn : G.Connected) {w z : α} :
    G.dist w z ≤ eccN G w := by
  have h1 : G.edist w z ≤ G.eccent w := edist_le_eccent
  have h2 := ENat.toNat_le_toNat h1 (eccent_ne_top_of_connected hconn w)
  have h3 : G.dist w z = (G.edist w z).toNat := by
    rw [← Reachable.coe_dist_eq_edist (hconn w z)]
    simp
  rw [h3]
  exact h2

theorem exists_dist_eq_eccN {α : Type*} {G : SimpleGraph α} [Fintype α] (hconn : G.Connected) (w : α) :
    ∃ z, G.dist w z = eccN G w := by
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite w
  refine ⟨z, ?_⟩
  have h3 : G.dist w z = (G.edist w z).toNat := by
    rw [← Reachable.coe_dist_eq_edist (hconn w z)]
    simp
  rw [h3, hz, eccN]

noncomputable def eccPv (M q p e : ℕ) : ℕ := max (max (e + M) (e + q)) (p - e)

theorem le_eccPv_M (M q p e : ℕ) : e + M ≤ eccPv M q p e :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem le_eccPv_q (M q p e : ℕ) : e + q ≤ eccPv M q p e :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem le_eccPv_p (M q p e : ℕ) : p - e ≤ eccPv M q p e := le_max_right _ _

theorem attach_eccent_core {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) (x : α) :
    (attach G w p q).eccent (Sum.inl x) =
      max (G.eccent x) ((G.dist x w + p : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent]
    refine iSup_le fun y => ?_
    cases y with
    | inl z =>
        rw [attach_edist_core_core hconn x z]
        exact le_trans edist_le_eccent (le_max_left (G.eccent x) ((G.dist x w + p : ℕ) : ℕ∞))
    | inr b =>
        cases b with
        | inl i =>
            have h := attach_core_P_le (G := G) (w := w) (q := q) hconn x i
            have hi : i.val + 1 ≤ p := by omega
            have hle : G.dist x w + (i.val + 1) ≤ G.dist x w + p := by omega
            refine le_trans h ?_
            exact le_trans (by exact_mod_cast hle) (le_max_right (G.eccent x) ((G.dist x w + p : ℕ) : ℕ∞))
        | inr j =>
            have h := attach_core_Q_le (G := G) (w := w) (p := p) hconn x j
            have hj : j.val + 1 ≤ p := by omega
            have hle : G.dist x w + (j.val + 1) ≤ G.dist x w + p := by omega
            refine le_trans h ?_
            exact le_trans (by exact_mod_cast hle) (le_max_right (G.eccent x) ((G.dist x w + p : ℕ) : ℕ∞))
  · rw [max_le_iff]
    constructor
    · rw [SimpleGraph.eccent]
      refine iSup_le fun z => ?_
      rw [← attach_edist_core_core hconn x z]
      exact edist_le_eccent
    · let ilast : Fin p := ⟨p - 1, by omega⟩
      have h := attach_core_P_ge (G := G) (w := w) (q := q) x ilast
      have hval : ilast.val + 1 = p := by dsimp [ilast]; omega
      rw [hval] at h
      exact le_trans h edist_le_eccent

theorem attach_eccN_core {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) (x : α) :
    eccN (attach G w p q) (Sum.inl x) = max (eccN G x) (G.dist x w + p) := by
  unfold eccN
  rw [attach_eccent_core hconn hp hq x]
  rw [toNat_max_fin (eccent_ne_top_of_connected hconn x) (ENat.natCast_ne_top _)]
  simp only [ENat.toNat_natCast]

theorem attach_eccent_P {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) (i : Fin p) :
    (attach G w p q).eccent (Sum.inr (Sum.inl i)) =
      ((eccPv (eccN G w) q p (i.val + 1)) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent]
    refine iSup_le fun y => ?_
    cases y with
    | inl z =>
        rw [attach_edist_P_core hconn i z]
        rw [ENat.natCast_le_natCast]
        have hd := dist_le_eccN hconn (w := w) (z := z)
        have h1 := le_eccPv_M (eccN G w) q p (i.val + 1)
        omega
    | inr b =>
        cases b with
        | inl i' =>
            have h := attach_PP_upper (G := G) (w := w) (q := q) i i'
            refine le_trans h ?_
            rw [ENat.natCast_le_natCast]
            apply max_le
            · have h1 := le_eccPv_M (eccN G w) q p (i.val + 1)
              omega
            · have h1 := le_eccPv_p (eccN G w) q p (i.val + 1)
              omega
        | inr j =>
            rw [attach_edist_P_Q i j]
            rw [ENat.natCast_le_natCast]
            have h1 := le_eccPv_q (eccN G w) q p (i.val + 1)
            have hj : j.val + 1 ≤ q := by omega
            omega
  · have h1 : (((i.val + 1) + eccN G w : ℕ) : ℕ∞) ≤
        (attach G w p q).eccent (Sum.inr (Sum.inl i)) := by
      obtain ⟨z0, hz0⟩ := exists_dist_eq_eccN hconn w
      have h := attach_edist_P_core (G := G) (w := w) (q := q) hconn i z0
      rw [hz0] at h
      rw [Nat.add_comm (eccN G w) (i.val + 1)] at h
      rw [← h]
      exact edist_le_eccent
    have h2 : (((i.val + 1) + q : ℕ) : ℕ∞) ≤
        (attach G w p q).eccent (Sum.inr (Sum.inl i)) := by
      by_cases hqq : q = 0
      · subst hqq
        simp only [Nat.add_zero]
        exact le_trans (by rw [ENat.natCast_le_natCast]; omega) h1
      · let jlast : Fin q := ⟨q - 1, by omega⟩
        have h := attach_edist_P_Q (G := G) (w := w) i jlast
        have hval : jlast.val + 1 = q := by dsimp [jlast]; omega
        rw [hval] at h
        rw [← h]
        exact edist_le_eccent
    have h3 : ((p - (i.val + 1) : ℕ) : ℕ∞) ≤
        (attach G w p q).eccent (Sum.inr (Sum.inl i)) := by
      by_cases hlast : i.val = p - 1
      · have hzero : p - (i.val + 1) = 0 := by omega
        rw [hzero]
        simp
      · have h := attach_P_last_ge (G := G) (w := w) (q := q) hp i
        exact le_trans h edist_le_eccent
    have hcast : ((eccPv (eccN G w) q p (i.val + 1) : ℕ) : ℕ∞) =
        max (max (((i.val + 1) + eccN G w : ℕ) : ℕ∞) (((i.val + 1) + q : ℕ) : ℕ∞))
          ((p - (i.val + 1) : ℕ) : ℕ∞) := by
      unfold eccPv
      push_cast
      rfl
    rw [hcast]
    exact max_le (max_le h1 h2) h3

theorem attach_eccN_P {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) (i : Fin p) :
    eccN (attach G w p q) (Sum.inr (Sum.inl i)) =
      eccPv (eccN G w) q p (i.val + 1) := by
  unfold eccN
  rw [attach_eccent_P hconn hp hq i]
  simp [eccN]

theorem attach_eccent_Q {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) (j : Fin q) :
    (attach G w p q).eccent (Sum.inr (Sum.inr j)) =
      (((j.val + 1) + max (eccN G w) p : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent]
    refine iSup_le fun y => ?_
    cases y with
    | inl z =>
        rw [attach_edist_Q_core hconn j z]
        rw [ENat.natCast_le_natCast]
        have hd := dist_le_eccN hconn (w := w) (z := z)
        omega
    | inr b =>
        cases b with
        | inl i =>
            rw [attach_edist_Q_P j i]
            rw [ENat.natCast_le_natCast]
            have hi : i.val + 1 ≤ p := by omega
            omega
        | inr j' =>
            have h := attach_QQ_upper (G := G) (w := w) (p := p) j j'
            refine le_trans h ?_
            rw [ENat.natCast_le_natCast]
            apply max_le
            · omega
            · omega
  · have h1 : (((j.val + 1) + eccN G w : ℕ) : ℕ∞) ≤
        (attach G w p q).eccent (Sum.inr (Sum.inr j)) := by
      obtain ⟨z0, hz0⟩ := exists_dist_eq_eccN hconn w
      have h := attach_edist_Q_core (G := G) (w := w) (p := p) hconn j z0
      rw [hz0] at h
      rw [Nat.add_comm (eccN G w) (j.val + 1)] at h
      rw [← h]
      exact edist_le_eccent
    have h2 : (((j.val + 1) + p : ℕ) : ℕ∞) ≤
        (attach G w p q).eccent (Sum.inr (Sum.inr j)) := by
      let ilast : Fin p := ⟨p - 1, by omega⟩
      have h := attach_edist_Q_P (G := G) (w := w) j ilast
      have hval : ilast.val + 1 = p := by dsimp [ilast]; omega
      rw [hval] at h
      rw [Nat.add_comm p (j.val + 1)] at h
      rw [← h]
      exact edist_le_eccent
    have hcast : (((j.val + 1) + max (eccN G w) p : ℕ) : ℕ∞) =
        max (((j.val + 1) + eccN G w : ℕ) : ℕ∞) (((j.val + 1) + p : ℕ) : ℕ∞) := by
      rcases le_total (eccN G w) p with hle | hle
      · have hnat : j.val + 1 + eccN G w ≤ j.val + 1 + p := by omega
        rw [max_eq_right hle, max_eq_right (by exact_mod_cast hnat)]
      · have hnat : j.val + 1 + p ≤ j.val + 1 + eccN G w := by omega
        rw [max_eq_left hle, max_eq_left (by exact_mod_cast hnat)]
    rw [hcast]
    exact max_le h1 h2

theorem attach_eccN_Q {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) (j : Fin q) :
    eccN (attach G w p q) (Sum.inr (Sum.inr j)) = (j.val + 1) + max (eccN G w) p := by
  unfold eccN
  rw [attach_eccent_Q hconn hp hq j]
  simp [eccN]



/-! ### 求和与不等式 -/

theorem eccN_le_dist_add {α : Type*} {G : SimpleGraph α} [Fintype α] (hconn : G.Connected) (x w : α) :
    eccN G x ≤ G.dist x w + eccN G w := by
  have hecc_w : ((eccN G w : ℕ) : ℕ∞) = G.eccent w :=
    ENat.natCast_toNat_eq_self.mpr (eccent_ne_top_of_connected hconn w)
  have h : G.eccent x ≤ ((G.dist x w + eccN G w : ℕ) : ℕ∞) := by
    rw [SimpleGraph.eccent]
    refine iSup_le fun z => ?_
    have h1 : G.edist x z ≤ G.edist x w + G.edist w z := G.edist_triangle
    have h2 : G.edist x w = ((G.dist x w : ℕ) : ℕ∞) :=
      (Reachable.coe_dist_eq_edist (hconn x w)).symm
    have h3 : G.edist w z ≤ ((eccN G w : ℕ) : ℕ∞) := by
      rw [hecc_w]
      exact edist_le_eccent
    rw [ENat.natCast_add]
    exact le_trans h1 (add_le_add (le_of_eq h2) h3)
  exact ENat.toNat_le_of_le_natCast h

theorem one_le_eccN {α : Type*} {G : SimpleGraph α} [Fintype α] (hconn : G.Connected)
    (hnt : Nontrivial α) (w : α) : 1 ≤ eccN G w := by
  obtain ⟨z, hzw⟩ := exists_ne w
  have hpos : 0 < G.dist w z := by
    rw [G.dist_comm]
    exact hconn.pos_dist_of_ne hzw
  have hd := dist_le_eccN hconn (w := w) (z := z)
  omega

noncomputable def eccSum {α : Type*} (G : SimpleGraph α) [Fintype α] : ℕ := ∑ v, eccN G v

theorem eccSum_attach {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hp : 1 ≤ p) (hq : q ≤ p) :
    eccSum (attach G w p q) =
      (∑ x : α, max (eccN G x) (G.dist x w + p))
        + (∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1))
        + (∑ j ∈ Finset.range q, ((j + 1) + max (eccN G w) p)) := by
  unfold eccSum
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl
        (fun x _ => attach_eccN_core (G := G) (w := w) (p := p) (q := q) hconn hp hq x)
    · rw [← Fin.sum_univ_eq_sum_range (fun i => eccPv (eccN G w) q p (i + 1)) p]
      exact Finset.sum_congr rfl
        (fun i _ => attach_eccN_P (G := G) (w := w) (p := p) (q := q) hconn hp hq i)
  · rw [← Fin.sum_univ_eq_sum_range (fun j => ((j + 1) + max (eccN G w) p)) q]
    exact Finset.sum_congr rfl
      (fun j _ => attach_eccN_Q (G := G) (w := w) (p := p) (q := q) hconn hp hq j)

theorem sumP_le_add {M q p : ℕ} (hp : 1 ≤ p) (hqM : q ≤ M) (hqM' : q - 1 ≤ M) :
    (∑ i ∈ Finset.range p, eccPv M q p (i + 1)) + (p + 1 + M) ≤
      (∑ i ∈ Finset.range (p + 1), eccPv M (q - 1) (p + 1) (i + 1)) := by
  rw [Finset.sum_range_succ (fun i => eccPv M (q - 1) (p + 1) (i + 1))]
  have h1 : (∑ i ∈ Finset.range p, eccPv M q p (i + 1)) ≤
      (∑ i ∈ Finset.range p, eccPv M (q - 1) (p + 1) (i + 1)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i < p := Finset.mem_range.mp hi
    unfold eccPv
    apply max_le
    · apply max_le
      · exact le_trans (le_max_left ((i + 1) + M) ((i + 1) + (q - 1))) (le_max_left _ _)
      · exact le_trans (by omega : i + 1 + q ≤ i + 1 + M) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (by omega : p - (i + 1) ≤ p + 1 - (i + 1)) (le_max_right _ _)
  have h2 : eccPv M (q - 1) (p + 1) (p + 1) = p + 1 + M := by
    unfold eccPv
    rw [show p + 1 - (p + 1) = 0 by omega]
    rw [max_eq_left (by omega : (p + 1) + (q - 1) ≤ (p + 1) + M)]
    rw [max_eq_left (by omega : (0 : ℕ) ≤ (p + 1) + M)]
  rw [h2]
  exact add_le_add h1 (le_refl _)

theorem sumP_stepB {M q p : ℕ} (hMq : M < q) (hq : 1 ≤ q) (hqp : q ≤ p) :
    (∑ i ∈ Finset.range (p + 1), eccPv M (q - 1) (p + 1) (i + 1)) =
      (∑ i ∈ Finset.range p, eccPv M q p (i + 1)) + p := by
  rw [Finset.sum_range_succ' (fun i => eccPv M (q - 1) (p + 1) (i + 1))]
  have h0 : eccPv M (q - 1) (p + 1) 1 = p := by
    unfold eccPv
    rw [show 1 + (q - 1) = q by omega, show p + 1 - 1 = p by omega,
        max_eq_right (by omega : 1 + M ≤ q), max_eq_right (by omega : q ≤ p)]
  have hsucc : ∀ i ∈ Finset.range p, eccPv M (q - 1) (p + 1) (i + 1 + 1) =
      eccPv M q p (i + 1) := by
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    unfold eccPv
    rw [show i + 1 + 1 + (q - 1) = i + 1 + q by omega,
        show p + 1 - (i + 1 + 1) = p - (i + 1) by omega]
    rw [max_eq_right (by omega : i + 1 + 1 + M ≤ i + 1 + q),
        max_eq_right (by omega : i + 1 + M ≤ i + 1 + q)]
  rw [h0, Finset.sum_congr rfl (fun i hi => hsucc i hi), add_comm]

theorem sumQ_stepP {q p : ℕ} (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range q, ((j + 1) + p)) =
      (∑ j ∈ Finset.range (q - 1), ((j + 1) + (p + 1))) + (p + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hsub : Nat.succ m - 1 = m := by omega
  rw [hsub]
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_succ (fun j => (j + 1) + p)]
  have hsum : (∑ j ∈ Finset.range m, ((j + 1) + (p + 1))) =
      (∑ j ∈ Finset.range m, ((j + 1) + p)) + m := by
    have hshift : ∀ j, ((j + 1) + (p + 1)) = (((j + 1) + p) + 1) := by
      intro j; omega
    rw [Finset.sum_congr rfl (fun j _ => hshift j), Finset.sum_add_distrib]
    simp
  rw [hsum]
  omega

theorem sumQ_stepM {q M : ℕ} (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range q, ((j + 1) + M)) =
      (∑ j ∈ Finset.range (q - 1), ((j + 1) + M)) + (q + M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hsub : Nat.succ m - 1 = m := by omega
  rw [hsub]
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_succ (fun j => (j + 1) + M)]

theorem attach_eccSum_lt {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hnt : Nontrivial α) (hpq : q ≤ p) (hq1 : 1 ≤ q) :
    eccSum (attach G w p q) < eccSum (attach G w (p + 1) (q - 1)) := by
  have hp1 : 1 ≤ p := by omega
  have hp' : 1 ≤ p + 1 := by omega
  have hq' : q - 1 ≤ p + 1 := by omega
  have hM1 : 1 ≤ eccN G w := one_le_eccN hconn hnt w
  have hcard2 : 2 ≤ Fintype.card α := by
    obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
    have h2 : 1 < (Finset.univ : Finset α).card :=
      Finset.one_lt_card.mpr ⟨a, Finset.mem_univ a, b, Finset.mem_univ b, hab⟩
    rw [← Finset.card_univ]
    omega
  rw [eccSum_attach (G := G) (w := w) (p := p) (q := q) hconn hp1 hpq,
      eccSum_attach (G := G) (w := w) (p := p + 1) (q := q - 1) hconn hp' hq']
  by_cases hMq : q ≤ eccN G w
  · by_cases hMp : eccN G w ≤ p
    · -- 情形一：q ≤ M ≤ p
      rw [max_eq_right hMp, max_eq_right (by omega : eccN G w ≤ p + 1)]
      have hcore : (∑ x : α, max (eccN G x) (G.dist x w + p)) ≤
          (∑ x : α, max (eccN G x) (G.dist x w + (p + 1))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        apply max_le
        · exact le_max_left _ _
        · exact le_trans (by omega : G.dist x w + p ≤ G.dist x w + (p + 1)) (le_max_right _ _)
      have hP := sumP_le_add (M := eccN G w) (q := q) (p := p) hp1 hMq (by omega : q - 1 ≤ eccN G w)
      have hQ := sumQ_stepP (q := q) (p := p) hq1
      have hmain : (∑ x : α, max (eccN G x) (G.dist x w + p))
          + (∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1))
          + (∑ j ∈ Finset.range q, ((j + 1) + p)) + eccN G w ≤
          (∑ x : α, max (eccN G x) (G.dist x w + (p + 1)))
          + (∑ i ∈ Finset.range (p + 1), eccPv (eccN G w) (q - 1) (p + 1) (i + 1))
          + (∑ j ∈ Finset.range (q - 1), ((j + 1) + (p + 1))) := by
        rw [hQ]
        calc (∑ x : α, max (eccN G x) (G.dist x w + p))
              + (∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1))
              + ((∑ j ∈ Finset.range (q - 1), ((j + 1) + (p + 1))) + (p + 1))
              + eccN G w
            = (∑ x : α, max (eccN G x) (G.dist x w + p))
              + ((∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1)) + (p + 1 + eccN G w))
              + (∑ j ∈ Finset.range (q - 1), ((j + 1) + (p + 1))) := by omega
          _ ≤ _ := add_le_add (add_le_add hcore hP) (le_refl _)
      omega
    · -- 情形二：p < M
      have hMq' : q ≤ eccN G w := by omega
      rw [max_eq_left (by omega : p ≤ eccN G w), max_eq_left (by omega : p + 1 ≤ eccN G w)]
      have hcore : (∑ x : α, max (eccN G x) (G.dist x w + p)) ≤
          (∑ x : α, max (eccN G x) (G.dist x w + (p + 1))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        apply max_le
        · exact le_max_left _ _
        · exact le_trans (by omega : G.dist x w + p ≤ G.dist x w + (p + 1)) (le_max_right _ _)
      have hP := sumP_le_add (M := eccN G w) (q := q) (p := p) hp1 hMq' (by omega : q - 1 ≤ eccN G w)
      have hQ := sumQ_stepM (q := q) (M := eccN G w) hq1
      have hmain : (∑ x : α, max (eccN G x) (G.dist x w + p))
          + (∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1))
          + (∑ j ∈ Finset.range q, ((j + 1) + eccN G w)) + (p + 1 - q) ≤
          (∑ x : α, max (eccN G x) (G.dist x w + (p + 1)))
          + (∑ i ∈ Finset.range (p + 1), eccPv (eccN G w) (q - 1) (p + 1) (i + 1))
          + (∑ j ∈ Finset.range (q - 1), ((j + 1) + eccN G w)) := by
        rw [hQ]
        calc (∑ x : α, max (eccN G x) (G.dist x w + p))
              + (∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1))
              + ((∑ j ∈ Finset.range (q - 1), ((j + 1) + eccN G w)) + (q + eccN G w))
              + (p + 1 - q)
            = (∑ x : α, max (eccN G x) (G.dist x w + p))
              + ((∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1)) + (p + 1 + eccN G w))
              + (∑ j ∈ Finset.range (q - 1), ((j + 1) + eccN G w)) := by omega
          _ ≤ _ := add_le_add (add_le_add hcore hP) (le_refl _)
      omega
  · -- 情形三：M < q
    have hMq' : eccN G w < q := by omega
    have hMp' : eccN G w ≤ p := by omega
    rw [max_eq_right hMp', max_eq_right (by omega : eccN G w ≤ p + 1)]
    have hcore : (∑ x : α, max (eccN G x) (G.dist x w + (p + 1))) =
        (∑ x : α, max (eccN G x) (G.dist x w + p)) + Fintype.card α := by
      have hterm : ∀ x : α, max (eccN G x) (G.dist x w + (p + 1)) =
          max (eccN G x) (G.dist x w + p) + 1 := by
        intro x
        have hx := eccN_le_dist_add hconn x w
        have hle : eccN G x ≤ G.dist x w + p := by omega
        rw [max_eq_right hle, max_eq_right (by omega : eccN G x ≤ G.dist x w + (p + 1))]
        omega
      rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib]
      simp
    have hP := sumP_stepB (M := eccN G w) (q := q) (p := p) hMq' hq1 hpq
    have hQ := sumQ_stepP (q := q) (p := p) hq1
    have hmain : (∑ x : α, max (eccN G x) (G.dist x w + p))
        + (∑ i ∈ Finset.range p, eccPv (eccN G w) q p (i + 1))
        + (∑ j ∈ Finset.range q, ((j + 1) + p)) + 1 ≤
        (∑ x : α, max (eccN G x) (G.dist x w + (p + 1)))
        + (∑ i ∈ Finset.range (p + 1), eccPv (eccN G w) (q - 1) (p + 1) (i + 1))
        + (∑ j ∈ Finset.range (q - 1), ((j + 1) + (p + 1))) := by
      rw [hQ, hP, hcore]
      omega
    omega

noncomputable def avgEcc {α : Type*} (G : SimpleGraph α) [Fintype α] : ℚ :=
  (eccSum G : ℚ) / (Fintype.card α : ℚ)

theorem attach_avg_lt {α : Type*} {G : SimpleGraph α} {w : α} {p q : ℕ} [Fintype α]
    (hconn : G.Connected) (hnt : Nontrivial α) (hpq : q ≤ p) (hq1 : 1 ≤ q) :
    avgEcc (attach G w p q) < avgEcc (attach G w (p + 1) (q - 1)) := by
  have hsum := attach_eccSum_lt (G := G) (w := w) hconn hnt hpq hq1
  have hc : Fintype.card (Vtx α p q) = Fintype.card (Vtx α (p + 1) (q - 1)) := by
    simp [Vtx]
    omega
  unfold avgEcc
  rw [hc]
  have hn : (0 : ℚ) < (Fintype.card (Vtx α (p + 1) (q - 1)) : ℚ) := by
    obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
    have hpos : 0 < Fintype.card (Vtx α (p + 1) (q - 1)) :=
      Fintype.card_pos_iff.mpr ⟨Sum.inl a⟩
    exact_mod_cast hpos
  exact div_lt_div_of_pos_right (by exact_mod_cast hsum) hn

def claim_1 : Prop :=
  ∀ {α : Type} [Fintype α] (G : SimpleGraph α) (w : α) (p q : ℕ),
    G.Connected → Nontrivial α → q ≤ p → 1 ≤ q →
      avgEcc (attach G w p q) < avgEcc (attach G w (p + 1) (q - 1))

theorem prove_claim_1 : claim_1 := by
  intro α _ G w p q hconn hnt hpq hq1
  exact attach_avg_lt (G := G) (w := w) hconn hnt hpq hq1

end Audit.A8875
