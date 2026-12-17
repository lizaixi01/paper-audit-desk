import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6098

def ds (b x : ℕ) : ℕ := (Nat.digits b x).sum

def hsStep (b x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ y ≠ x ∧ y = x * ds b y

def hsReach {V : Type} (child : V → V → Prop) (r x : V) : Prop :=
  ∃ (a : ℕ → V) (n : ℕ), a 0 = r ∧ a n = x ∧ ∀ i < n, child (a i) (a (i + 1))

def claim_1 : Prop :=
  ∀ b : ℕ, 1 < b → ∀ r : ℕ,
    ∃ f : ℕ → ℕ, f r = b * r ∧
      (∀ x, hsReach (hsStep b) r x → hsReach (hsStep b) (b * r) (f x)) ∧
      (∀ x y, hsReach (hsStep b) r x → hsReach (hsStep b) r y → f x = f y → x = y) ∧
      (∀ y, hsReach (hsStep b) (b * r) y → ∃ x, hsReach (hsStep b) r x ∧ f x = y) ∧
      (∀ x y, hsReach (hsStep b) r x → hsReach (hsStep b) r y →
        (hsStep b x y ↔ hsStep b (f x) (f y)))

theorem hsShift {b x : ℕ} (hb : 1 < b) (hx : 0 < x) (k : ℕ) :
    ds b (x * b ^ k) = ds b x := by
  rw [mul_comm]
  simp [ds, Nat.digits_base_pow_mul hb hx]

theorem prove_claim_1 : claim_1 := by
  intro b hb r
  have bp : 0 < b := by omega
  have shift (z : ℕ) (hz : 0 < z) : ds b (b * z) = ds b z := by
    simpa only [pow_one, mul_comm z b] using hsShift hb hz 1
  have positive (z : ℕ) (hz : 0 < b * z) : 0 < z := by
    by_contra h
    have h0 : z = 0 := by omega
    simp [h0] at hz
  have edge (x y : ℕ) : hsStep b x y ↔ hsStep b (b * x) (b * y) := by
    constructor
    · rintro ⟨hx, hy, hn, he⟩
      refine ⟨Nat.mul_pos bp hx, Nat.mul_pos bp hy,
        fun h => hn (Nat.eq_of_mul_eq_mul_left bp h), ?_⟩
      rw [shift y hy, mul_assoc]
      exact congrArg (b * ·) he
    · rintro ⟨hx, hy, hn, he⟩
      refine ⟨positive x hx, positive y hy, fun h => hn (congrArg (b * ·) h), ?_⟩
      rw [shift y (positive y hy), mul_assoc] at he
      exact Nat.eq_of_mul_eq_mul_left bp he
  refine ⟨fun x => b * x, rfl, ?_, ?_, ?_, fun x y _ _ => edge x y⟩
  · rintro x ⟨a, n, ha, hz, hs⟩
    exact ⟨fun i => b * a i, n, congrArg (b * ·) ha, congrArg (b * ·) hz,
      fun i hi => (edge _ _).mp (hs i hi)⟩
  · intro x y _ _ h
    exact Nat.eq_of_mul_eq_mul_left bp h
  · rintro y ⟨a, n, ha, hz, hs⟩
    have dvdAll (i : ℕ) (hi : i ≤ n) : b ∣ a i := by
      induction i with
      | zero => exact ⟨r, ha⟩
      | succ i ih =>
        rw [(hs i hi).2.2.2]
        exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
    have recover (i : ℕ) (hi : i ≤ n) : b * (a i / b) = a i :=
      Nat.mul_div_cancel' (dvdAll i hi)
    refine ⟨a n / b, ?_, (recover n le_rfl).trans hz⟩
    refine ⟨fun i => a i / b, n, ?_, rfl, ?_⟩
    · exact (congrArg (· / b) ha).trans (Nat.mul_div_cancel_left r bp)
    · intro i hi
      apply (edge (a i / b) (a (i + 1) / b)).mpr
      rw [recover i (by omega), recover (i + 1) hi]
      exact hs i hi

end Audit.A6098
