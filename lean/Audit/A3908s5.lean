import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s5

abbrev Vec (d : ℕ) : Type := Fin d → ℝ

noncomputable def dot {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ i : Fin d, x i * y i

noncomputable def normSq {d : ℕ} (x : Vec d) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

noncomputable def grad {d : ℕ} (f : Vec d → ℝ) (w : Vec d) : Vec d :=
  fun i : Fin d => fderiv ℝ f w (Pi.single i (1 : ℝ))

noncomputable def Smooth {d : ℕ} (F : Vec d → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ F ∧
    ∀ v w : Vec d,
      F v ≤ F w + dot (v - w) (grad F w) + (L / 2) * normSq (v - w)

noncomputable def StrongConvex {d : ℕ} (F : Vec d → ℝ) (μ : ℝ) : Prop :=
  Differentiable ℝ F ∧
    ∀ v w : Vec d,
      F w + dot (v - w) (grad F w) + (μ / 2) * normSq (v - w) ≤ F v

noncomputable def localF {d N : ℕ} (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (k : Fin N) (w : Vec d) : ℝ :=
  (∑ j : Fin (n k), loss k j w) / (n k : ℝ)

noncomputable def stochGrad {d N : ℕ} (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (k : Fin N) (j : Fin (n k)) (w : Vec d) : Vec d :=
  grad (fun x : Vec d => loss k j x) w

noncomputable def globalF {d N : ℕ} (p : Fin N → ℝ) (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ) (w : Vec d) : ℝ :=
  ∑ k : Fin N, p k * localF n loss k w

noncomputable def minimumValue {d : ℕ} (f : Vec d → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def gammaValue {d N : ℕ} (p : Fin N → ℝ) (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ) : ℝ :=
  minimumValue (globalF p n loss) -
    ∑ k : Fin N, p k * minimumValue (localF n loss k)

noncomputable def IsGlobalMin {d : ℕ} (F : Vec d → ℝ) (wStar : Vec d) : Prop :=
  ∀ w : Vec d, F wStar ≤ F w

abbrev Hist (N : ℕ) (n : Fin N → ℕ) (t : ℕ) : Type :=
  (s : Fin (t + 1)) → (k : Fin N) → Fin (n k)

noncomputable def sampleWeight (N : ℕ) (n : Fin N → ℕ) (t : ℕ) : ℝ :=
  ∏ s : Fin (t + 1), ∏ k : Fin N, (1 : ℝ) / (n k : ℝ)

noncomputable def expect {N : ℕ} (n : Fin N → ℕ) (t : ℕ)
    (f : Hist N n t → ℝ) : ℝ :=
  ∑ ω : Hist N n t, sampleWeight N n t * f ω

noncomputable def lastIndex (t : ℕ) : Fin (t + 1) :=
  ⟨t, Nat.lt_succ_self t⟩

noncomputable def wBar {d N t : ℕ} (n : Fin N → ℕ) (p : Fin N → ℝ)
    (w : (s : Fin (t + 1)) → Fin N → Hist N n t → Vec d)
    (s : Fin (t + 1)) (ω : Hist N n t) : Vec d :=
  ∑ k : Fin N, p k • w s k ω

noncomputable def vStep {d N t : ℕ} (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (eta : ℕ → ℝ)
    (w : (s : Fin (t + 1)) → Fin N → Hist N n t → Vec d)
    (s : Fin (t + 1)) (ω : Hist N n t) (k : Fin N) : Vec d :=
  w s k ω - eta s.val • stochGrad n loss k (ω s k) (w s k ω)

noncomputable def vBarStep {d N t : ℕ} (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (p : Fin N → ℝ) (eta : ℕ → ℝ)
    (w : (s : Fin (t + 1)) → Fin N → Hist N n t → Vec d)
    (s : Fin (t + 1)) (ω : Hist N n t) : Vec d :=
  ∑ k : Fin N, p k • vStep n loss eta w s ω k

noncomputable def gAt {d N t : ℕ} (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (p : Fin N → ℝ)
    (w : (s : Fin (t + 1)) → Fin N → Hist N n t → Vec d)
    (s : Fin (t + 1)) (ω : Hist N n t) : Vec d :=
  ∑ k : Fin N, p k • stochGrad n loss k (ω s k) (w s k ω)

noncomputable def gBarAt {d N t : ℕ} (n : Fin N → ℕ)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (p : Fin N → ℝ)
    (w : (s : Fin (t + 1)) → Fin N → Hist N n t → Vec d)
    (s : Fin (t + 1)) (ω : Hist N n t) : Vec d :=
  ∑ k : Fin N, p k • grad (localF n loss k) (w s k ω)

noncomputable def claim_1 : Prop :=
  ∀ (d N : ℕ) (hN : 0 < N)
    (n : Fin N → ℕ) (hn : ∀ k : Fin N, 0 < n k)
    (loss : (k : Fin N) → Fin (n k) → Vec d → ℝ)
    (h_loss_diff : ∀ (k : Fin N) (j : Fin (n k)), Differentiable ℝ (loss k j))
    (p : Fin N → ℝ) (hp_nonneg : ∀ k : Fin N, 0 ≤ p k)
    (hp_sum : (∑ k : Fin N, p k) = 1)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ)
    (h_smooth : ∀ k : Fin N, Smooth (localF n loss k) L)
    (h_convex : ∀ k : Fin N, StrongConvex (localF n loss k) μ)
    (wStar : Vec d)
    (hwStar : IsGlobalMin (globalF p n loss) wStar)
    (wInit : Vec d)
    (E : ℕ) (hE : 0 < E)
    (eta : ℕ → ℝ)
    (t : ℕ)
    (h_eta_nonneg : 0 ≤ eta t)
    (h_eta : eta t ≤ 1 / (4 * L))
    (w : (s : Fin (t + 1)) → Fin N → Hist N n t → Vec d)
    (h_init : ∀ (k : Fin N) (ω : Hist N n t),
      w ⟨0, Nat.succ_pos t⟩ k ω = wInit)
    (h_update : ∀ (s : ℕ) (hs : s < t) (k : Fin N) (ω : Hist N n t),
      w ⟨s + 1, Nat.succ_lt_succ hs⟩ k ω =
        if E ∣ (s + 1) then
          ∑ l : Fin N,
            p l • vStep n loss eta w
              ⟨s, Nat.lt_trans hs (Nat.lt_succ_self t)⟩ ω l
        else
          vStep n loss eta w
            ⟨s, Nat.lt_trans hs (Nat.lt_succ_self t)⟩ ω k),
    expect n t
      (fun ω : Hist N n t =>
        normSq (vBarStep n loss p eta w (lastIndex t) ω - wStar))
    ≤
      (1 - eta t * μ) *
        expect n t
          (fun ω : Hist N n t =>
            normSq (wBar n p w (lastIndex t) ω - wStar))
      + (eta t) ^ 2 *
        expect n t
          (fun ω : Hist N n t =>
            normSq (gAt n loss p w (lastIndex t) ω -
              gBarAt n loss p w (lastIndex t) ω))
      + 6 * L * (eta t) ^ 2 * gammaValue p n loss
      + 2 *
        expect n t
          (fun ω : Hist N n t =>
            ∑ k : Fin N,
              p k * normSq (wBar n p w (lastIndex t) ω -
                w (lastIndex t) k ω))

end Audit.A3908s5
