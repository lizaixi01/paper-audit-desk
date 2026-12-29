import Mathlib
import Audit.A2916
import Audit.A2916s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s23

open Audit.A2916 Finset
open scoped Classical

private def headAt {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (j : Fin k) : Fin n :=
  if h : j.val = 0 then i else f ⟨j.val-1,by omega⟩

private theorem atPos {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (a : Fin (k-1)) :
    headAt hk i f ⟨a.val+1,by omega⟩ = f a := by
  simp [headAt]


open Audit.A2916s23 hiding IsHEigenvalue idTensor adjTensor

private theorem fullIndex {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk T x i = tAct k n hk T x i := by
  unfold tAct
  rw [← Finset.sum_filter]
  change (∑ f, T (headAt hk i f) * ∏ j, x (f j)) = _
  refine sum_bij (fun f _ => headAt hk i f) ?_ ?_ ?_ ?_
  · intro f _
    simp [headAt]
  · intro a _ b _ eq
    funext j
    rw [← atPos hk i a j,eq,atPos]
  · intro f hf
    have h := (mem_filter.mp hf).2
    refine ⟨fun j => f ⟨j.val+1,by omega⟩,mem_univ _,?_⟩
    funext j
    unfold headAt
    split
    · rename_i z
      exact h.symm.trans (congrArg f (Fin.ext z.symm))
    · exact congrArg f (Fin.ext (by simp;omega))
  · intro a _
    apply congrArg (fun t => T (headAt hk i a) * t)
    refine prod_bij (fun j _ => (⟨j.val+1,by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro j _
      apply mem_erase.mpr
      exact ⟨fun he => by have := congrArg Fin.val he; simp at this,mem_univ _⟩
    · intro j _ u _ e
      exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    · intro b hb
      have z : b.val ≠ 0 := fun h => (mem_erase.mp hb).1 (Fin.ext h)
      exact ⟨⟨b.val-1,by omega⟩,mem_univ _,Fin.ext (by simp;omega)⟩
    · intro j _
      rw [atPos]

private theorem compareAct {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (b : ℝ) :
    IsHEigenvalue hk (laplacianTensor G) b ↔
      Audit.A2916s23.IsHEigenvalue k n hk (lapTensor k n hk G.edges) b := by
  have deg (i : Fin n) : vertexDegree n G.edges i = G.degree i := by
    apply congrArg card
    ext a
    simp [KUniformHypergraph.incidentEdges]
  have lap : lapTensor k n hk G.edges = laplacianTensor G := by
    funext f
    unfold lapTensor laplacianTensor diagTensor degTensor
    rw [deg]
    rfl
  rw [lap]
  apply exists_congr
  intro x
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [fullIndex]
  rfl

private theorem triangleShape {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 < k) : G.IsHypercycle 3 ↔ IsHypercycle3 k n hk G.edges := by
  have all3 : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  constructor
  · rintro ⟨_,f,he⟩
    refine ⟨fun i j => f (i,j),f.bijective,?_⟩
    simp only [he,all3,image_insert,image_singleton,union_singleton]
    rfl
  · rintro ⟨g,b,he⟩
    refine ⟨by decide,Equiv.ofBijective _ b,?_⟩
    simp only [he,all3,image_insert,image_singleton,union_singleton]
    rfl

private theorem rootDomain {k : ℕ} (hk : 3 ≤ k) (odd : Odd k)
    (t c : ℝ) :
    (0 < t ∧ t < 1 ∧ (t-2)^2 * (1-t)^(k-2) - c = 0 ∧
      ∀ a : ℝ, (a-2)^2 * (1-a)^(k-2) - c = 0 → a = t) ↔
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, (r-2)^2 * (1-r)^(k-2) - c = 0 ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, (a-2)^2 * (1-a)^(k-2) - c = 0 → a = r) ∧ t = r := by
  constructor
  · rintro ⟨p,q,e,u⟩
    exact ⟨t,⟨p,q⟩,e,fun a _ => u a,rfl⟩
  · rintro ⟨r,⟨p,q⟩,hr,u,rfl⟩
    refine ⟨p,q,hr,?_⟩
    intro a ha
    have op : Odd (k-2) := (Nat.odd_sub (by omega : 2 ≤ k)).mpr
      ⟨fun _ => by decide,fun _ => odd⟩
    have sq : 0 < (t-2)^2 := sq_pos_of_ne_zero (by linarith)
    have pw : 0 < (1-t)^(k-2) := pow_pos (by linarith) _
    have p0 : 0 < a := by
      by_contra! hz
      have lt : (t-2)^2 < (a-2)^2 := by
        nlinarith [sq_nonneg a,mul_pos p (by linarith : 0 < 4-t)]
      have le := pow_le_pow_left₀ (by linarith : 0 ≤ 1-t) (by linarith : 1-t ≤ 1-a) (k-2)
      have l := (mul_lt_mul_of_pos_right lt pw).trans_le
        (mul_le_mul_of_nonneg_left le (sq_nonneg _))
      linarith
    have p1 : a < 1 := by
      by_contra! hz
      have le := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a-2))
        (op.pow_nonpos (by linarith : 1-a ≤ 0))
      linarith [mul_pos sq pw]
    exact u a ⟨p0,p1⟩ ha

private theorem signs {k : ℕ} (t : ℝ) :
    (0 ≤ t ∧ t < 1 ∧
      (((t-2) + (Real.sqrt (1-t))^(k-2))*(2-t)+2 = 0 ∨
        ((t-2) + (-Real.sqrt (1-t))^(k-2))*(2-t)+2 = 0)) ↔
    (t ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ z : ℝ, (z = 1 ∨ z = -1) ∧
      ((t-2) + (z * Real.sqrt (1-t))^(k-2))*(2-t)+2 = 0) := by
  constructor
  · rintro ⟨p,q,a|a⟩
    · exact ⟨⟨p,q⟩,1,.inl rfl,by simpa using a⟩
    · exact ⟨⟨p,q⟩,-1,.inr rfl,by simpa using a⟩
  · rintro ⟨⟨p,q⟩,z,(rfl|rfl),a⟩
    · exact ⟨p,q,.inl (by simpa using a)⟩
    · exact ⟨p,q,.inr (by simpa using a)⟩

theorem solution : Audit.A2916.claim_23 ↔ Audit.A2916s23.claim_1 := by
  constructor
  · intro h k n hk odd hn E ne hu hs b hb
    let G : KUniformHypergraph k n := ⟨E,hk,hn,hu,ne⟩
    have v := h G odd ((triangleShape G (by omega)).mpr hs) b hb
    rw [compareAct,rootDomain hk odd,rootDomain hk odd,signs] at v
    exact v
  · intro h k n G odd hs b hb
    have hk := G.hk
    have v := h k n hk odd G.hn G.edges G.nonempty_edges G.uniform
      ((triangleShape G (by omega)).mp hs) b hb
    rw [compareAct,rootDomain hk odd,rootDomain hk odd,signs]
    exact v

end Sub.S2916s23
