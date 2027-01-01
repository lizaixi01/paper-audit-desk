import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11461

-- Aswani et al., arXiv:1107.2487v2, Theorem 1, L672–683.
-- Relative index i means time n+i in a single optimization.
abbrev MpcVec (d : ℕ) := Fin d → ℝ

-- L562–569, L594–609. Both the inputs and the tracking parameter live in ℝᵐ.
-- [REPAIR] SAFE_GENERALIZATION: Allow arbitrary constraint sets in place of compact convex polytopes. Only set membership is used.
-- [REPAIR] SAFE_GENERALIZATION: Allow all finite dimensions and all real linear maps. Schur stability, stabilizability and full-rank steady-state parametrization are not needed once the two properties of Ω hold.
structure MpcData (p m : ℕ) where
  A : MpcVec p →ₗ[ℝ] MpcVec p
  B : MpcVec m →ₗ[ℝ] MpcVec p
  K : MpcVec p →ₗ[ℝ] MpcVec m
  Λ : MpcVec m →ₗ[ℝ] MpcVec p
  Ψ : MpcVec m →ₗ[ℝ] MpcVec m
  X : Set (MpcVec p)
  U : Set (MpcVec m)
  W : Set (MpcVec p)
  Ω : Set (MpcVec p × MpcVec m)

variable {p m : ℕ}

noncomputable def feedback (D : MpcData p m) (z : MpcVec p) (c : MpcVec m) : MpcVec m :=
  D.K z + c

noncomputable def advance (D : MpcData p m) (z : MpcVec p) (c : MpcVec m) : MpcVec p :=
  D.A z + D.B (feedback D z c)

noncomputable def trackingBias (D : MpcData p m) (θ : MpcVec m) : MpcVec m :=
  D.Ψ θ - D.K (D.Λ θ)

-- L598–609. The block map sends (z,θ) to (Az+B(Kz+(Ψ-KΛ)θ), θ).
-- [REPAIR] SAFE_GENERALIZATION: Use exactly constraint satisfaction and disturbance invariance. L618 explicitly permits nonmaximal approximations satisfying both.
structure TerminalRules (D : MpcData p m) : Prop where
  state : ∀ z θ, (z, θ) ∈ D.Ω → z ∈ D.X
  targetState : ∀ z θ, (z, θ) ∈ D.Ω → D.Λ θ ∈ D.X
  control : ∀ z θ, (z, θ) ∈ D.Ω → feedback D z (trackingBias D θ) ∈ D.U
  targetControl : ∀ z θ, (z, θ) ∈ D.Ω → D.Ψ θ ∈ D.U
  invariant : ∀ z θ, (z, θ) ∈ D.Ω → ∀ w ∈ D.W,
    (advance D z (trackingBias D θ) + w, θ) ∈ D.Ω

-- L649. F = A+BK, impulse D w i = F^i w.
noncomputable def closedMap (D : MpcData p m) (r : MpcVec p) : MpcVec p :=
  D.A r + D.B (D.K r)

noncomputable def impulse (D : MpcData p m) (w : MpcVec p) : ℕ → MpcVec p
  | 0 => w
  | i + 1 => closedMap D (impulse D w i)

-- L556, L649. R₀ = {0}, Rᵢ₊₁ = F^i W ⊕ Rᵢ. Each summand has its own disturbance.
def tube (D : MpcData p m) : ℕ → Set (MpcVec p)
  | 0 => {0}
  | i + 1 => {e | ∃ w ∈ D.W, ∃ r ∈ tube D i, e = impulse D w i + r}

-- L640–644. A length N sequence of offsets is represented by its values at i < N.
-- Values past the horizon are never inspected by the constraints.
noncomputable def nominal (D : MpcData p m) (x : MpcVec p) (c : ℕ → MpcVec m) :
    ℕ → MpcVec p
  | 0 => x
  | i + 1 => advance D (nominal D x c i) (c i)

noncomputable def predictedInput (D : MpcData p m) (x : MpcVec p) (c : ℕ → MpcVec m)
    (i : ℕ) : MpcVec m :=
  feedback D (nominal D x c i) (c i)

-- L640–641, L649. The learned and nominal models receive the same inputs.
def LearnedPath (D : MpcData p m) (N : ℕ) (oracle : MpcVec p → MpcVec m → MpcVec p)
    (x : MpcVec p) (u : ℕ → MpcVec m) (y : ℕ → MpcVec p) : Prop :=
  y 0 = x ∧ ∀ i < N, y (i+1) = D.A (y i) + D.B (u i) + oracle (y i) (u i)

-- L556, L640–649. Each Pontryagin difference is written as a universal test.
-- L645 printed verbatim:
-- &\overline{x}_{n+i+1} \in \mathcal{X}\ominus \mathcal{R}_i,\quad \check{u}_{n+i} \in \mathcal{U}\ominus K\mathcal{R}_i\\
-- [REPAIR] TYPO_FIX: L645 changes the feasible set. Use Rᵢ₊₁ for state i+1 (L633, L690, L696 where R₁=W), keep Rᵢ for input i. We do not claim the literal printed variant.
structure Feasible (D : MpcData p m) (N : ℕ) (oracle : MpcVec p → MpcVec m → MpcVec p)
    (x : MpcVec p) (c : ℕ → MpcVec m) (θ : MpcVec m) : Prop where
  learned : ∃ y, LearnedPath D N oracle x (predictedInput D x c) y
  state : ∀ i < N, ∀ r ∈ tube D (i+1), nominal D x c (i+1) + r ∈ D.X
  control : ∀ i < N, ∀ r ∈ tube D i, predictedInput D x c i + D.K r ∈ D.U
  terminal : ∀ r ∈ tube D N, (nominal D x c N + r, θ) ∈ D.Ω

-- L565, L569. No assumption on g outside X × U.
def ModelBound (D : MpcData p m) (g : MpcVec p → MpcVec m → MpcVec p) : Prop :=
  ∀ x ∈ D.X, ∀ u ∈ D.U, g x u ∈ D.W

-- [REPAIR] TYPO_FIX: L668 writes u_m with x_n and c_n. Apply that input at n as in L688 and L696.
noncomputable def actualNext (D : MpcData p m) (g : MpcVec p → MpcVec m → MpcVec p)
    (x : MpcVec p) (c : ℕ → MpcVec m) : MpcVec p :=
  D.A x + D.B (D.K x + c 0) + g x (D.K x + c 0)

theorem learnedPath_exists (D : MpcData p m) (N : ℕ)
    (oracle : MpcVec p → MpcVec m → MpcVec p) (x : MpcVec p) (u : ℕ → MpcVec m) :
    ∃ y, LearnedPath D N oracle x u y := by
  let y := Nat.rec (motive := fun _ => MpcVec p) x
    (fun i v => D.A v + D.B (u i) + oracle v (u i))
  exact ⟨y, rfl, fun _ _ => rfl⟩

theorem closedMap_add (D : MpcData p m) (a b : MpcVec p) :
    closedMap D (a + b) = closedMap D a + closedMap D b := by
  unfold closedMap
  rw [map_add, map_add, map_add, add_add_add_comm]

theorem feedback_add (D : MpcData p m) (z r : MpcVec p) (c : MpcVec m) :
    feedback D (z + r) c = feedback D z c + D.K r := by
  unfold feedback
  rw [map_add, add_right_comm]

theorem advance_add (D : MpcData p m) (z r : MpcVec p) (c : MpcVec m) :
    advance D (z + r) c = advance D z c + closedMap D r := by
  unfold advance closedMap
  rw [map_add, feedback_add, map_add, add_add_add_comm]

variable {D : MpcData p m} {k i : ℕ} {x w r : MpcVec p}
  {c : ℕ → MpcVec m} {θ : MpcVec m} {oracle : MpcVec p → MpcVec m → MpcVec p}

-- [REPAIR] TYPO_FIX: L688–690 put F^i w in F^(i+1) W. Use F^i W, the summand at index i in L649, without assuming any nesting of the images.
theorem tube_insert (hw : w ∈ D.W) (hr : r ∈ tube D i) :
    impulse D w i + r ∈ tube D (i+1) := by
  rw [tube]
  exact ⟨w, hw, r, hr, rfl⟩

theorem first_error (hw : w ∈ D.W) : w ∈ tube D 1 := by
  have hz : (0 : MpcVec p) ∈ tube D 0 := by rw [tube]; exact rfl
  simpa only [impulse, add_zero] using tube_insert hw hz

-- L694 needs the opposite decomposition, with an unpropagated final disturbance.
theorem tube_last (hr : r ∈ tube D (k+1)) :
    ∃ a ∈ tube D k, ∃ b ∈ D.W, r = closedMap D a + b := by
  induction k generalizing r with
  | zero =>
    rw [tube] at hr
    obtain ⟨v, hv, a, ha, rfl⟩ := hr
    have ha0 : a = 0 := by simpa only [tube, Set.mem_singleton_iff] using ha
    refine ⟨a, ha, v, hv, ?_⟩
    simp only [ha0, impulse, closedMap, map_zero, add_zero, zero_add]
  | succ k ih =>
    rw [tube] at hr
    obtain ⟨v, hv, a, ha, rfl⟩ := hr
    obtain ⟨d, hd, b, hb, rfl⟩ := ih ha
    refine ⟨_, tube_insert hv hd, b, hb, ?_⟩
    rw [impulse, closedMap_add, add_assoc]

-- For the existential conclusion we choose a shifted plan with the tracking
-- feedback of L594 and L692. Appending the zero in L686 would omit (Ψ-KΛ)θ.
noncomputable def shifted (D : MpcData p m) (k : ℕ) (c : ℕ → MpcVec m) (θ : MpcVec m)
    (i : ℕ) : MpcVec m :=
  if i < k then c (i+1) else trackingBias D θ

theorem shifted_states (D : MpcData p m) (x w : MpcVec p) (c : ℕ → MpcVec m)
    (θ : MpcVec m) (k i : ℕ) (hi : i ≤ k) :
    nominal D (nominal D x c 1 + w) (shifted D k c θ) i =
      nominal D x c (i+1) + impulse D w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hb : shifted D k c θ i = c (i+1) := by
      exact ite_eq_left (show i < k from hi)
    calc
      nominal D (nominal D x c 1 + w) (shifted D k c θ) (i+1) =
          advance D (nominal D x c (i+1) + impulse D w i) (c (i+1)) := by
            rw [nominal, ih (Nat.le_of_succ_le hi), hb]
      _ = nominal D x c (i+1+1) + impulse D w (i+1) := advance_add D _ _ _

-- Keep θ fixed throughout the invariant-set tests, including for every tube error.
-- This avoids assuming that 0 belongs to W or replacing Ω by its projection.
theorem one_step (hΩ : TerminalRules D) (h : Feasible D (k+1) oracle x c θ)
    (hw : w ∈ D.W) (newOracle : MpcVec p → MpcVec m → MpcVec p) :
    Feasible D (k+1) newOracle (nominal D x c 1 + w) (shifted D k c θ) θ ∧
    nominal D x c 1 + w ∈ D.X := by
  let z := nominal D x c 1 + w
  let b := shifted D k c θ
  have hs : ∀ j ≤ k, nominal D z b j = nominal D x c (j+1) + impulse D w j :=
    shifted_states D x w c θ k
  have hb : b k = trackingBias D θ := ite_eq_right (Nat.lt_irrefl k)
  have prior : ∀ a ∈ tube D k, (nominal D z b k + a, θ) ∈ D.Ω := by
    intro a ha
    rw [hs k le_rfl, add_assoc]
    exact h.terminal _ (tube_insert hw ha)
  have finalPair : ∀ a ∈ tube D (k+1), (nominal D z b (k+1) + a, θ) ∈ D.Ω := by
    intro a ha
    obtain ⟨d, hd, v, hv, rfl⟩ := tube_last ha
    have ht := hΩ.invariant _ _ (prior d hd) v hv
    rw [advance_add] at ht
    rw [nominal, hb, ← add_assoc]
    exact ht
  change Feasible D (k+1) newOracle z b θ ∧ z ∈ D.X
  refine ⟨⟨learnedPath_exists D _ _ _ _, ?_, ?_, finalPair⟩,
    h.state 0 (Nat.zero_lt_succ k) w (first_error hw)⟩
  · intro j hj a ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · rw [hs (j+1) hlt, add_assoc]
      exact h.state (j+1) (Nat.succ_lt_succ hlt) _ (tube_insert hw ha)
    · exact hΩ.state _ _ (finalPair a ha)
  · intro j hj a ha
    unfold predictedInput
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · have he : b j = c (j+1) := ite_eq_left hlt
      rw [hs j hlt.le, he, feedback_add, add_assoc, ← map_add]
      exact h.control (j+1) (Nat.succ_lt_succ hlt) _ (tube_insert hw ha)
    · rw [hb, ← feedback_add]
      exact hΩ.control _ _ (prior a ha)

-- L672–683, both clauses. L562 restricts the measured state to X.
-- NOTE: L678 only requires existence. Our shifted plan appends (Ψ-KΛ)θ to obtain the input in L594/L692, unlike the zero proposed in L686.
-- [REPAIR] TYPO_FIX: Use the restoration in Feasible at L645 (state i+1 with Rᵢ₊₁, L633, L690, L696), and the time n in actualNext (L668, L696).
-- [REPAIR] IMPLICIT_GUARD: N > 0 is necessary to apply the first control c_n of the N-step plan (L633, L638, L668).
-- [REPAIR] IMPLICIT_GUARD: Carry the measured-state domain x ∈ X from L562 into the statement, since L569 bounds g on X × U only. Membership of the applied input in U is proved.
-- [REPAIR] SAFE_GENERALIZATION: Arbitrary sets and linear maps with the two Ω properties suffice, including the polytopes, Schur feedback and steady-state matrices of L548, L594–618.
-- [REPAIR] SAFE_GENERALIZATION: Prove the result for every feasible plan, hence every minimizing plan of L665–668. No cost hypothesis is needed since L637–649 places the cost only in the objective.
def claim_1 : Prop :=
  ∀ (p m N : ℕ) (D : MpcData p m) (g oracle newOracle : MpcVec p → MpcVec m → MpcVec p)
    (x : MpcVec p) (c : ℕ → MpcVec m) (θ : MpcVec m),
    0 < N → x ∈ D.X → ModelBound D g → TerminalRules D → Feasible D N oracle x c θ →
    (∃ c' θ', Feasible D N newOracle (actualNext D g x c) c' θ') ∧
    actualNext D g x c ∈ D.X

theorem prove_claim_1 : claim_1 := by
  unfold claim_1
  intro p m N D g oracle newOracle x c θ hN hx hg hΩ h
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ k =>
    have hz : (0 : MpcVec p) ∈ tube D 0 := by rw [tube]; exact rfl
    have hu : D.K x + c 0 ∈ D.U := by
      simpa only [predictedInput, nominal, feedback, map_zero, add_zero] using
        h.control 0 (Nat.zero_lt_succ k) 0 hz
    have hw := hg x hx _ hu
    obtain ⟨hnext, hsafe⟩ := one_step hΩ h hw newOracle
    exact ⟨⟨shifted D k c θ, θ, hnext⟩, hsafe⟩

end Audit.A11461
