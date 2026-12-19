import Mathlib
import Audit.A7118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7753

open Audit.A7118

open Matrix SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

noncomputable def realAdj (G : SimpleGraph V) : Matrix V V ℝ :=
  letI := Classical.decRel G.Adj
  G.adjMatrix ℝ

def RealEigen (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ realAdj G *ᵥ x = r • x

theorem first_val {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (List.ofFn f).headI = f ⟨0,hn⟩ := by
  cases n with
  | zero => omega
  | succ n => rw [List.ofFn_succ,List.headI_cons]; rfl

theorem top_spectrum [Nonempty V] (G : SimpleGraph V) :
    RealEigen G (lam1 G) ∧ ∀ μ, RealEigen G μ → μ ≤ lam1 G := by
  let := Classical.decEq V
  let := Classical.decRel G.Adj
  let h : (realAdj G).IsHermitian := G.isHermitian_adjMatrix ℝ
  let i : Fin (Fintype.card V) := ⟨0,Fintype.card_pos⟩
  have eq : lam1 G = h.eigenvalues₀ i := first_val Fintype.card_pos (eigVal G)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  constructor
  · let j := e i
    have z : lam1 G = h.eigenvalues j := by
      change lam1 G = h.eigenvalues₀ (e.symm (e i))
      rw [e.symm_apply_apply,eq]
    exact ⟨(h.eigenvectorBasis j).ofLp,(WithLp.ofLp_eq_zero 2).ne.mpr
      (h.eigenvectorBasis.orthonormal.ne_zero j),by rw [z]; exact h.mulVec_eigenvectorBasis j⟩
  rintro μ ⟨x,hx,hμ⟩
  have m : μ ∈ Set.range h.eigenvalues := by
    rw [← h.spectrum_real_eq_range_eigenvalues,← Matrix.spectrum_toLin',
        ← Module.End.hasEigenvalue_iff_mem_spectrum]
    intro z
    change Module.End.eigenspace (realAdj G).toLin' μ = ⊥ at z
    have mem : x ∈ Module.End.eigenspace (realAdj G).toLin' μ :=
      Module.End.mem_eigenspace_iff.mpr hμ
    rw [z] at mem
    exact hx mem
  obtain ⟨j,rfl⟩ := m
  rw [eq]
  exact h.eigenvalues₀_antitone (show i ≤ e.symm j from Nat.zero_le _)

abbrev SVertex (a b : ℕ) := Option (Fin (a+1) ⊕ Fin (b+1))
abbrev SGraph (a b : ℕ) := subdivGraph (a+1) (b+1)
variable {a b : ℕ}

def fiveVec (a b : ℕ) (z u v x y : ℝ) : SVertex a b → ℝ
  | none => z
  | some (.inl i) => if i.val = 0 then u else x
  | some (.inr j) => if j.val = 0 then v else y

omit [Fintype V] in
theorem realAdj_eq (G : SimpleGraph V) (i j : V) :
    realAdj G i j = if G.Adj i j then 1 else 0 := by
  let := Classical.decRel G.Adj
  change G.adjMatrix ℝ i j = _
  rw [SimpleGraph.adjMatrix_apply]

theorem five_action (f : SVertex a b → ℝ) :
    realAdj (SGraph a b) *ᵥ f =
      fiveVec a b (f (some (.inl 0)) + f (some (.inr 0)))
        (f none + ∑ j : Fin b, f (some (.inr j.succ)))
        (f none + ∑ i : Fin a, f (some (.inl i.succ)))
        (f (some (.inr 0)) + ∑ j : Fin b, f (some (.inr j.succ)))
        (f (some (.inl 0)) + ∑ i : Fin a, f (some (.inl i.succ))) := by
  funext i
  rw [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_sum_type,
    Fin.sum_univ_succ,Fin.sum_univ_succ (n := b)]
  simp only [realAdj_eq]
  rcases i with _|i|j
  · simp [SGraph,subdivGraph,
      SimpleGraph.fromRel_adj,subdivRel,fiveVec]
  · cases i using Fin.cases <;>
      simp [SGraph,subdivGraph,
        SimpleGraph.fromRel_adj,subdivRel,fiveVec]
  cases j using Fin.cases <;>
    simp [SGraph,subdivGraph,
      SimpleGraph.fromRel_adj,subdivRel,fiveVec]

theorem five_linear (z u v x y : ℝ) :
    realAdj (SGraph a b) *ᵥ fiveVec a b z u v x y =
      fiveVec a b (u+v) (z+b*y) (z+a*x) (v+b*y) (u+a*x) := by
  rw [five_action]
  simp [fiveVec]

theorem five_scale (a b : ℕ) (r z u v x y : ℝ) :
    r • fiveVec a b z u v x y = fiveVec a b (r*z) (r*u) (r*v) (r*x) (r*y) := by
  funext i
  rcases i with _|i|j
  · rfl
  · simp [fiveVec,mul_ite]
  simp [fiveVec,mul_ite]

noncomputable def factor5 (a b r : ℝ) : ℝ :=
  r^5 - (a*b+a+b+2)*r^3 + (3*a*b+a+b)*r - 2*a*b

-- Each of the two ordinary part coordinates is annihilated by the fifth degree factor.
theorem last_coordinate {a b r z u v x y : ℝ}
    (e₀ : r*z = u+v) (e₁ : r*u = z+b*y) (e₂ : r*v = z+a*x)
    (e₃ : r*x = v+b*y) (e₄ : r*y = u+a*x) :
    factor5 a b r * x = 0 := by
  unfold factor5
  linear_combination (r^2+r*b-b)*e₀ + (r^2*b+r-b)*e₁ + (r-1)*(r^2+r-b)*e₂ +
    (r^4-r^2*b-2*r^2+b)*e₃ + b*(r-1)*(r^2+r-1)*e₄

theorem factor_necessary (ha : 0 < a) (hb : 0 < b) {r : ℝ}
    (hr : 1 < r) (eig : RealEigen (SGraph a b) r) : factor5 a b r = 0 := by
  obtain ⟨f,ne,eq⟩ := eig
  have shape : ∃ z u v x y, f = fiveVec a b z u v x y := by
    have s : f = r⁻¹ • (realAdj (SGraph a b) *ᵥ f) := by
      rw [eq,inv_smul_smul₀ (by linarith : r ≠ 0)]
    rw [five_action,five_scale] at s
    exact ⟨_,_,_,_,_,s⟩
  obtain ⟨z,u,v,x,y,rfl⟩ := shape
  rw [five_linear,five_scale] at eq
  have e₀ : r*z = u+v := congrFun eq.symm none
  have e₁ : r*u = z+b*y := congrFun eq.symm (some (.inl 0))
  have e₂ : r*v = z+a*x := congrFun eq.symm (some (.inr 0))
  have e₃ : r*x = v+b*y := by
    simpa [fiveVec] using congrFun eq.symm (some (.inl (Fin.succ ⟨0,ha⟩)))
  have e₄ : r*y = u+a*x := by
    simpa [fiveVec] using congrFun eq.symm (some (.inr (Fin.succ ⟨0,hb⟩)))
  by_contra nz
  have zx := (mul_eq_zero.mp (last_coordinate e₀ e₁ e₂ e₃ e₄)).resolve_left nz
  have zy : y = 0 := by
    have t := last_coordinate (e₀.trans (add_comm _ _)) e₂ e₁ e₄ e₃
    rw [show factor5 b a r = factor5 a b r by unfold factor5; ring] at t
    exact (mul_eq_zero.mp t).resolve_left nz
  have zu : u = 0 := by simpa [zx,zy] using e₄.symm
  have zv : v = 0 := by simpa [zx,zy] using e₃.symm
  have zz : z = 0 := by simpa [zu,zy] using e₁.symm
  apply ne
  funext i
  rcases i with _|i|j <;> simp [fiveVec,zx,zy,zu,zv,zz]

-- An explicit nonzero vector for every root above one.
theorem factor_sufficient (ha : 0 < a) {r : ℝ}
    (hr : 1 < r) (root : factor5 a b r = 0) : RealEigen (SGraph a b) r := by
  let A : ℝ := a
  let B : ℝ := b
  let z := r^4 - r^2*(A*B+A+B) + A*B
  let u := r^3 - r*A*B - r*A + A*B
  let v := r^3 - r*A*B - r*B + A*B
  let x := r^2 + r*B - B
  let y := r^2 + r*A - A
  have p : 0 < x := by
    have bn : 0 ≤ B := Nat.cast_nonneg _
    unfold x
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) bn]
  refine ⟨fiveVec a b z u v x y,?_,?_⟩
  · intro e
    exact p.ne' (by simpa [fiveVec] using congrFun e (some (.inl (Fin.succ ⟨0,ha⟩))))
  rw [five_linear,five_scale]
  unfold factor5 at root
  congr 1 <;> simp only [z,u,v,x,y,A,B] <;> linarith only [root]

theorem next_root {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t)
    (neg : factor5 a b t < 0) : ∃ r, t < r ∧ factor5 a b r = 0 := by
  let m := a*b+a+b+2
  let s := t+m
  have pm : 0 < m := by unfold m; positivity
  have st : t < s := lt_add_of_pos_right _ pm
  have ps : 1 < s := ht.trans_lt st
  have sq : m < s^2 := by
    have ms : m < s := lt_add_of_pos_left _ (by linarith)
    nlinarith
  have tail : 0 ≤ (3*a*b+a+b)*s - 2*a*b := by
    have ab := mul_nonneg ha hb
    have bnd := mul_le_mul_of_nonneg_left ps.le (show 0 ≤ 3*a*b+a+b by positivity)
    linarith
  have p : 0 < factor5 a b s := by
    have h := mul_pos (sub_pos.mpr sq) (pow_pos (zero_lt_one.trans ps) 3)
    unfold factor5
    unfold m at h
    linarith
  have c : Continuous (factor5 a b) := by unfold factor5; fun_prop
  obtain ⟨r,mem,e⟩ := intermediate_value_Ioo st.le c.continuousOn (show (0:ℝ) ∈
    Set.Ioo (factor5 a b t) (factor5 a b s) from ⟨neg,p⟩)
  exact ⟨r,mem.1,e⟩

theorem subdiv_one (ha : 0 < a) : 1 < lam1 (SGraph a b) := by
  have n : factor5 a b 1 < 0 := by unfold factor5; linarith
  obtain ⟨r,p,h⟩ := next_root (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl n
  exact p.trans_le ((top_spectrum _).2 r (factor_sufficient ha p h))

-- Proposition 3.2. At the less balanced graph's largest root the other
-- factor is strictly negative, so it has a larger real root.
theorem prove_claim_7 : Audit.A7118.claim_7 := by
  intro s t hs ht
  let r := lam1 (SGraph s (t+2))
  have big : 1 < r := subdiv_one hs
  have e : factor5 s (t+2 : ℕ) r = 0 :=
    factor_necessary hs (by omega) big (top_spectrum _).1
  have pos : 0 < (r-1)^2 * (r+2) * ((t:ℝ)-s+1) := by
    have q : 0 < (t:ℝ)-s+1 := by
      have t' : (s:ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have := sub_pos.mpr big
    positivity
  have diff : factor5 s (t+2 : ℕ) r - factor5 (s+1 : ℕ) (t+1 : ℕ) r =
      (r-1)^2 * (r+2) * ((t:ℝ)-s+1) := by
    unfold factor5
    push_cast
    ring
  have neg : factor5 (s+1 : ℕ) (t+1 : ℕ) r < 0 := by linarith only [e,pos,diff]
  obtain ⟨u,ru,root⟩ := next_root (Nat.cast_nonneg _) (Nat.cast_nonneg _) big.le neg
  have gu := factor_sufficient (by omega : 0 < s+1) (big.trans ru) root
  exact ru.trans_le ((top_spectrum _).2 u gu)

end Sub.S7753
