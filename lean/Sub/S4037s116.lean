import Audit.A4037
import Audit.A4037s116

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4037s116

theorem packBridge (cs : List ℕ) : Audit.A4037.gtPack cs = Audit.A4037s116.pack cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [Audit.A4037.gtPack, Audit.A4037s116.pack, ih]

theorem parityBridge (m a : ℕ) : Audit.A4037.gtParity m a = Audit.A4037s116.parity m a := by
  induction m generalizing a with
  | zero => rfl
  | succ k ih => rw [Audit.A4037.gtParity, Audit.A4037s116.parity, ih]

theorem weightBridge (m : ℕ) (w : Audit.A4037.gtWord) :
    Audit.A4037.gtWeight m w = Audit.A4037s116.symbolWeight m w := by
  induction m generalizing w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b⟩ := w
    rw [Audit.A4037.gtWeight, Audit.A4037s116.symbolWeight, ih]

theorem simplexBridge (m : ℕ) (f : ℕ → ℕ) (a c : ℕ) :
    Audit.A4037.qfrExtSimplexWord m f a c = Audit.A4037s116.simplexWord m f a c := by
  unfold Audit.A4037.qfrExtSimplexWord Audit.A4037s116.simplexWord
  rw [packBridge]
  apply congrArg Audit.A4037s116.pack
  apply List.map_congr_left
  intro i _
  rw [parityBridge m (a &&& i), parityBridge m (f a &&& i)]

theorem glueBridge (m n : ℕ) (C : List Audit.A4037.gtWord) (f : ℕ → ℕ) (φ : Audit.A4037.gtWord → ℕ) :
    Audit.A4037.qfrGlueExt m n C f φ = Audit.A4037s116.extendCode m n C f φ := by
  unfold Audit.A4037.qfrGlueExt Audit.A4037s116.extendCode
  apply List.flatMap_congr
  intro w _
  apply List.map_congr_left
  intro c _
  rw [simplexBridge] <;> rfl

theorem enumeratorBridge (n : ℕ) (C : List Audit.A4037.gtWord) (x y : ℚ) :
    Audit.A4037.qfrExtWE n C x y = Audit.A4037s116.enumerator n C x y := by
  unfold Audit.A4037.qfrExtWE Audit.A4037s116.enumerator
  apply congrArg (fun L : List ℚ => L.sum)
  apply List.map_congr_left
  intro w _
  rw [weightBridge n w]

theorem familyBridge (m n : ℕ) (C : List Audit.A4037s116.Packed) :
    Audit.A4037.qfrExtendedFamily m n C ↔ Audit.A4037s116.Extended m n C := by
  constructor
  · intro h
    induction h with
    | baseTwo => exact Audit.A4037s116.Extended.orderTwo
    | baseThree => exact Audit.A4037s116.Extended.orderThree
    | glue m n C f φ hm hC hf hφ ih =>
      rw [glueBridge]
      exact Audit.A4037s116.Extended.extend m n C f φ hm ih hf hφ
  · intro h
    induction h with
    | orderTwo => exact Audit.A4037.qfrExtendedFamily.baseTwo
    | orderThree => exact Audit.A4037.qfrExtendedFamily.baseThree
    | extend m n C f φ hm hC hf hφ ih =>
      rw [← glueBridge]
      exact Audit.A4037.qfrExtendedFamily.glue m n C f φ hm ih hf hφ

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4037.claim_116 ↔ Audit.A4037s116.claim_1 := by
  unfold Audit.A4037.claim_116 Audit.A4037.qfrExtendedWeight Audit.A4037s116.claim_1
  constructor
  · intro h m n C hC x y
    rw [← enumeratorBridge]
    exact h m n C ((familyBridge m n C).mpr hC) x y
  · intro h m n C hC x y
    rw [enumeratorBridge]
    exact h m n C ((familyBridge m n C).mp hC) x y

end Sub.S4037s116
