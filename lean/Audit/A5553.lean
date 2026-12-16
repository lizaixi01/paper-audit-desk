import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5553

class Qnt (Q : Type) extends CompleteLattice Q, CommMonoid Q where
  bot_lt_one : (⊥ : Q) < 1
  mul_sSup : ∀ (p : Q) (s : Set Q), p * sSup s = sSup (Set.image (fun q => p * q) s)

theorem q_bot_ne_one {Q : Type} [Qnt Q] : (⊥ : Q) ≠ 1 :=
  ne_of_lt Qnt.bot_lt_one

theorem q_one_ne_bot {Q : Type} [Qnt Q] : (1 : Q) ≠ ⊥ :=
  Ne.symm q_bot_ne_one

theorem q_not_one_le_bot {Q : Type} [Qnt Q] : ¬ ((1 : Q) ≤ ⊥) :=
  fun h => lt_irrefl (⊥ : Q) (lt_of_lt_of_le Qnt.bot_lt_one h)

theorem q_mul_bot {Q : Type} [Qnt Q] (p : Q) : p * ⊥ = ⊥ := by
  have hbot : (⊥ : Q) = sSup {q : Q | False} :=
    le_antisymm bot_le (sSup_le fun _ h => False.elim h)
  calc p * ⊥ = p * sSup {q : Q | False} := congrArg (fun x => p * x) hbot
    _ = sSup (Set.image (fun q => p * q) {q : Q | False}) := Qnt.mul_sSup p _
    _ = ⊥ := le_antisymm (sSup_le fun _ ⟨_, h, _⟩ => False.elim h) bot_le

theorem q_bot_mul {Q : Type} [Qnt Q] (p : Q) : ⊥ * p = ⊥ := by
  rw [mul_comm, q_mul_bot]

theorem q_mul_sup {Q : Type} [Qnt Q] (p a b : Q) :
    p * (a ⊔ b) = p * a ⊔ p * b := by
  have hpair : a ⊔ b = sSup {q : Q | q = a ∨ q = b} :=
    le_antisymm
      (sup_le (le_sSup (Or.inl rfl)) (le_sSup (Or.inr rfl)))
      (sSup_le fun q hq => by
        rcases hq with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right)
  calc p * (a ⊔ b) = p * sSup {q : Q | q = a ∨ q = b} := congrArg (fun x => p * x) hpair
    _ = sSup (Set.image (fun q => p * q) {q : Q | q = a ∨ q = b}) := Qnt.mul_sSup p _
    _ = p * a ⊔ p * b := by
        refine le_antisymm ?_ ?_
        · refine sSup_le fun y hy => ?_
          rcases hy with ⟨q, rfl | rfl, rfl⟩
          · exact le_sup_left
          · exact le_sup_right
        · exact sup_le (le_sSup ⟨a, Or.inl rfl, rfl⟩) (le_sSup ⟨b, Or.inr rfl, rfl⟩)

theorem q_sup_mul {Q : Type} [Qnt Q] (a b p : Q) :
    (a ⊔ b) * p = a * p ⊔ b * p := by
  rw [mul_comm, q_mul_sup, mul_comm p a, mul_comm p b]

theorem q_mul_le_mul_left {Q : Type} [Qnt Q] {a b : Q} (p : Q) (h : a ≤ b) :
    p * a ≤ p * b := by
  have hab : a ⊔ b = b := le_antisymm (sup_le h le_rfl) le_sup_right
  calc p * a ≤ p * a ⊔ p * b := le_sup_left
    _ = p * (a ⊔ b) := (q_mul_sup p a b).symm
    _ = p * b := by rw [hab]

theorem q_mul_le_mul_right {Q : Type} [Qnt Q] {a b : Q} (p : Q) (h : a ≤ b) :
    a * p ≤ b * p := by
  rw [mul_comm a p, mul_comm b p]
  exact q_mul_le_mul_left p h

theorem q_mul_le_mul {Q : Type} [Qnt Q] {a b c d : Q}
    (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  le_trans (q_mul_le_mul_right c h₁) (q_mul_le_mul_left b h₂)

theorem q_mul_four {Q : Type} [Qnt Q] (a b c d : Q) :
    (a * b) * (c * d) = (b * c) * (a * d) := by
  rw [mul_assoc a b (c * d), ← mul_assoc b c d, mul_comm a ((b * c) * d),
    mul_assoc (b * c) d a, mul_comm d a]

theorem q_mul_iSup {Q : Type} [Qnt Q] {ι : Sort*} (p : Q) (f : ι → Q) :
    p * (⨆ i, f i) = ⨆ i, p * f i := by
  refine le_antisymm ?_ ?_
  · have hs : (⨆ i, f i) ≤ sSup {q : Q | ∃ i : ι, f i = q} :=
      iSup_le fun i => le_sSup ⟨i, rfl⟩
    calc p * (⨆ i, f i) ≤ p * sSup {q : Q | ∃ i : ι, f i = q} :=
          q_mul_le_mul_left p hs
      _ = sSup (Set.image (fun q => p * q) {q : Q | ∃ i : ι, f i = q}) :=
          Qnt.mul_sSup p _
      _ ≤ ⨆ i, p * f i := by
          refine sSup_le fun y hy => ?_
          rcases hy with ⟨q, ⟨i, rfl⟩, rfl⟩
          exact le_iSup (fun j => p * f j) i
  · exact iSup_le fun i => q_mul_le_mul_left p (le_iSup f i)

theorem q_iSup_mul {Q : Type} [Qnt Q] {ι : Sort*} (f : ι → Q) (p : Q) :
    (⨆ i, f i) * p = ⨆ i, f i * p := by
  calc (⨆ i, f i) * p = p * (⨆ i, f i) := mul_comm _ _
    _ = ⨆ i, p * f i := q_mul_iSup p f
    _ = ⨆ i, f i * p := by
        refine le_antisymm ?_ ?_
        · exact iSup_le fun i => by
            rw [mul_comm]
            exact le_iSup (fun j => f j * p) i
        · exact iSup_le fun i => by
            rw [mul_comm]
            exact le_iSup (fun j => p * f j) i

def qi {Q : Type} [Qnt Q] (q r : Q) : Q :=
  sSup {p : Q | p * q ≤ r}

theorem q_mul_le_iff {Q : Type} [Qnt Q] {p q r : Q} :
    p * q ≤ r ↔ p ≤ qi q r := by
  constructor
  · intro h
    exact le_sSup h
  · intro h
    calc p * q ≤ qi q r * q := q_mul_le_mul_right q h
      _ = q * sSup {x : Q | x * q ≤ r} := mul_comm _ _
      _ = sSup (Set.image (fun x => q * x) {x : Q | x * q ≤ r}) :=
          Qnt.mul_sSup q _
      _ ≤ r := by
          refine sSup_le fun y hy => ?_
          rcases hy with ⟨x, hx, rfl⟩
          change q * x ≤ r
          rw [mul_comm]
          exact hx

theorem q_imp_mul_le {Q : Type} [Qnt Q] (q r : Q) :
    qi q r * q ≤ r :=
  q_mul_le_iff.mpr le_rfl

def IntegralQ (Q : Type) [Qnt Q] : Prop :=
  (1 : Q) = ⊤

def DivisibleQ (Q : Type) [Qnt Q] : Prop :=
  ∀ d q : Q, d ≤ q → ∃ p : Q, d = p * q

theorem q_divisible_imp_integral {Q : Type} [Qnt Q]
    (h : DivisibleQ Q) : IntegralQ Q := by
  rcases h 1 ⊤ le_top with ⟨p, hp⟩
  refine le_antisymm le_top ?_
  calc (⊤ : Q) = 1 * ⊤ := (one_mul ⊤).symm
    _ = (p * ⊤) * ⊤ := by rw [hp]
    _ = p * (⊤ * ⊤) := mul_assoc p ⊤ ⊤
    _ ≤ p * ⊤ := q_mul_le_mul_left p le_top
    _ = 1 := hp.symm

theorem q_integral_mul_eq_one_iff {Q : Type} [Qnt Q]
    (hInt : IntegralQ Q) {p q : Q} :
    p * q = 1 ↔ p = 1 ∧ q = 1 := by
  constructor
  · intro h
    have hp : p = 1 := by
      refine le_antisymm ?_ ?_
      · rw [hInt]
        exact le_top
      · calc (1 : Q) = p * q := h.symm
          _ ≤ p * ⊤ := q_mul_le_mul_left p le_top
          _ = p * 1 := by rw [← hInt]
          _ = p := mul_one p
    have hq : q = 1 := by
      refine le_antisymm ?_ ?_
      · rw [hInt]
        exact le_top
      · calc (1 : Q) = p * q := h.symm
          _ ≤ ⊤ * q := q_mul_le_mul_right q le_top
          _ = 1 * q := by rw [← hInt]
          _ = q := one_mul q
    exact ⟨hp, hq⟩
  · rintro ⟨rfl, rfl⟩
    exact mul_one 1

abbrev QR (Q : Type) (X : Type) (Y : Type) := X → Y → Q

noncomputable def qId (Q : Type) [Qnt Q] (X : Type) : QR Q X X :=
  fun x x' => @ite Q (x = x') (Classical.propDecidable (x = x')) 1 ⊥

theorem q_id_self {Q : Type} [Qnt Q] {X : Type} (x : X) :
    qId Q X x x = 1 :=
  ite_eq_left rfl

theorem q_id_of_ne {Q : Type} [Qnt Q] {X : Type} {x x' : X} (h : x ≠ x') :
    qId Q X x x' = ⊥ :=
  ite_eq_right h

theorem q_id_symm {Q : Type} [Qnt Q] {X : Type} (x x' : X) :
    qId Q X x x' = qId Q X x' x := by
  by_cases h : x = x'
  · subst x'
    rfl
  · rw [q_id_of_ne h, q_id_of_ne (Ne.symm h)]

def qc {Q : Type} [Qnt Q] {X : Type} {Y : Type} {Z : Type}
    (ξ : QR Q Y Z) (ζ : QR Q X Y) : QR Q X Z :=
  fun x z => ⨆ y : Y, ξ y z * ζ x y

def qo {Q : Type} {X : Type} {Y : Type}
    (ζ : QR Q X Y) : QR Q Y X :=
  fun y x => ζ x y

theorem q_comp_mono {Q : Type} [Qnt Q] {X : Type} {Y : Type} {Z : Type}
    {ξ₁ ξ₂ : QR Q Y Z} {ζ₁ ζ₂ : QR Q X Y}
    (hξ : ξ₁ ≤ ξ₂) (hζ : ζ₁ ≤ ζ₂) :
    qc ξ₁ ζ₁ ≤ qc ξ₂ ζ₂ := by
  intro x z
  refine iSup_le fun y => ?_
  exact le_trans (q_mul_le_mul (hξ y z) (hζ x y))
    (le_iSup (fun y' => ξ₂ y' z * ζ₂ x y') y)

theorem q_comp_id_left {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) :
    qc (qId Q Y) ζ = ζ := by
  funext x y
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y' => ?_
    by_cases h : y' = y
    · subst y'
      rw [q_id_self, one_mul]

    · rw [q_id_of_ne h, q_bot_mul]
      exact bot_le
  · calc ζ x y = 1 * ζ x y := (one_mul _).symm
      _ = qId Q Y y y * ζ x y := by rw [q_id_self]
      _ ≤ ⨆ y' : Y, qId Q Y y' y * ζ x y' :=
          le_iSup (fun y' => qId Q Y y' y * ζ x y') y

theorem q_comp_id_right {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) :
    qc ζ (qId Q X) = ζ := by
  funext x y
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x' => ?_
    by_cases h : x' = x
    · subst x'
      rw [q_id_self, mul_one]

    · rw [q_id_of_ne (Ne.symm h), q_mul_bot]
      exact bot_le
  · calc ζ x y = ζ x y * 1 := (mul_one _).symm
      _ = ζ x y * qId Q X x x := by rw [q_id_self]
      _ ≤ ⨆ x' : X, ζ x' y * qId Q X x x' :=
          le_iSup (fun x' => ζ x' y * qId Q X x x') x

theorem q_comp_assoc {Q : Type} [Qnt Q]
    {X : Type} {Y : Type} {Z : Type} {W : Type}
    (θ : QR Q Z W) (ξ : QR Q Y Z) (ζ : QR Q X Y) :
    qc θ (qc ξ ζ) = qc (qc θ ξ) ζ := by
  funext x w
  change (⨆ z : Z, θ z w * (⨆ y : Y, ξ y z * ζ x y)) =
    ⨆ y : Y, (⨆ z : Z, θ z w * ξ y z) * ζ x y
  refine le_antisymm ?_ ?_
  · refine iSup_le fun z => ?_
    rw [q_mul_iSup]
    refine iSup_le fun y => ?_
    rw [← mul_assoc]
    calc (θ z w * ξ y z) * ζ x y ≤ (⨆ z' : Z, θ z' w * ξ y z') * ζ x y :=
          q_mul_le_mul_right (ζ x y) (le_iSup (fun z' => θ z' w * ξ y z') z)
      _ ≤ ⨆ y' : Y, (⨆ z' : Z, θ z' w * ξ y' z') * ζ x y' :=
          le_iSup (fun y' => (⨆ z' : Z, θ z' w * ξ y' z') * ζ x y') y
  · refine iSup_le fun y => ?_
    rw [q_iSup_mul]
    refine iSup_le fun z => ?_
    rw [mul_assoc]
    calc θ z w * (ξ y z * ζ x y) ≤ θ z w * (⨆ y' : Y, ξ y' z * ζ x y') :=
          q_mul_le_mul_left (θ z w) (le_iSup (fun y' => ξ y' z * ζ x y') y)
      _ ≤ ⨆ z' : Z, θ z' w * (⨆ y' : Y, ξ y' z' * ζ x y') :=
          le_iSup (fun z' => θ z' w * (⨆ y' : Y, ξ y' z' * ζ x y')) z

noncomputable def qs {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) : QR Q Y X :=
  fun y x => ⨅ z : Y, qi (ζ x z) (qId Q Y y z)

theorem q_comp_le_id_iff {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) (ξ : QR Q Y X) :
    qc ζ ξ ≤ qId Q Y ↔ ξ ≤ qs ζ := by
  constructor
  · intro h y x
    refine le_iInf fun z => ?_
    rw [← q_mul_le_iff, mul_comm]
    exact le_trans (le_iSup (fun x' => ζ x' z * ξ y x') x) (h y z)
  · intro h y z
    refine iSup_le fun x => ?_
    rw [mul_comm, q_mul_le_iff]
    exact le_trans (h y x) (iInf_le (fun z' => qi (ζ x z') (qId Q Y y z')) z)

theorem q_comp_star_le_id {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) :
    qc ζ (qs ζ) ≤ qId Q Y :=
  (q_comp_le_id_iff ζ (qs ζ)).mpr le_rfl

theorem q_star_antitone {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    {ζ η : QR Q X Y} (h : ζ ≤ η) :
    qs η ≤ qs ζ :=
  (q_comp_le_id_iff ζ (qs η)).mp
    (le_trans (q_comp_mono h le_rfl) (q_comp_star_le_id η))

def QArrow {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) : Prop :=
  ∃ ξ : QR Q Y X, qId Q X ≤ qc ξ ζ ∧ qc ζ ξ ≤ qId Q Y

theorem q_rightAdjoint_eq_star {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    {ζ : QR Q X Y} {ξ : QR Q Y X}
    (hunit : qId Q X ≤ qc ξ ζ) (hcounit : qc ζ ξ ≤ qId Q Y) :
    ξ = qs ζ := by
  refine le_antisymm ((q_comp_le_id_iff ζ ξ).mp hcounit) ?_
  calc qs ζ = qc (qId Q X) (qs ζ) := (q_comp_id_left _).symm
    _ ≤ qc (qc ξ ζ) (qs ζ) := q_comp_mono hunit le_rfl
    _ = qc ξ (qc ζ (qs ζ)) := (q_comp_assoc ξ ζ (qs ζ)).symm
    _ ≤ qc ξ (qId Q Y) := q_comp_mono le_rfl (q_comp_star_le_id ζ)
    _ = ξ := q_comp_id_right ξ

theorem q_isQMap_iff_id_le_star_comp {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) :
    QArrow ζ ↔ qId Q X ≤ qc (qs ζ) ζ := by
  constructor
  · rintro ⟨ξ, hunit, hcounit⟩
    rw [← q_rightAdjoint_eq_star hunit hcounit]
    exact hunit
  · intro h
    exact ⟨qs ζ, h, q_comp_star_le_id ζ⟩

theorem q_isQMap_id (Q : Type) [Qnt Q] (X : Type) :
    QArrow (qId Q X) :=
  ⟨qId Q X, le_of_eq (q_comp_id_left _).symm, le_of_eq (q_comp_id_left _)⟩

theorem q_isQMap_comp {Q : Type} [Qnt Q]
    {X : Type} {Y : Type} {Z : Type}
    {ξ : QR Q Y Z} {ζ : QR Q X Y}
    (hξ : QArrow ξ) (hζ : QArrow ζ) :
    QArrow (qc ξ ζ) := by
  rcases hξ with ⟨ξ', hξu, hξc⟩
  rcases hζ with ⟨ζ', hζu, hζc⟩
  refine ⟨qc ζ' ξ', ?_, ?_⟩
  · calc qId Q X ≤ qc ζ' ζ := hζu
      _ = qc ζ' (qc (qId Q Y) ζ) := by rw [q_comp_id_left]
      _ ≤ qc ζ' (qc (qc ξ' ξ) ζ) :=
          q_comp_mono le_rfl (q_comp_mono hξu le_rfl)
      _ = qc ζ' (qc ξ' (qc ξ ζ)) := by rw [← q_comp_assoc ξ' ξ ζ]
      _ = qc (qc ζ' ξ') (qc ξ ζ) := q_comp_assoc ζ' ξ' (qc ξ ζ)
  · calc qc (qc ξ ζ) (qc ζ' ξ')
        = qc ξ (qc ζ (qc ζ' ξ')) :=
          (q_comp_assoc ξ ζ (qc ζ' ξ')).symm
      _ = qc ξ (qc (qc ζ ζ') ξ') := by rw [q_comp_assoc ζ ζ' ξ']
      _ ≤ qc ξ (qc (qId Q Y) ξ') :=
          q_comp_mono le_rfl (q_comp_mono hζc le_rfl)
      _ = qc ξ ξ' := by rw [q_comp_id_left]
      _ ≤ qId Q Z := hξc

def QSymm {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) : Prop :=
  qs ζ = qo ζ

theorem q_isSymmetric_iff_adj_op {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    {ζ : QR Q X Y} (hζ : QArrow ζ) :
    QSymm ζ ↔
      (qId Q X ≤ qc (qo ζ) ζ ∧ qc ζ (qo ζ) ≤ qId Q Y) := by
  constructor
  · intro hsym
    have hunit := (q_isQMap_iff_id_le_star_comp ζ).mp hζ
    have hcounit := q_comp_star_le_id ζ
    rw [hsym] at hunit hcounit
    exact ⟨hunit, hcounit⟩
  · rintro ⟨hunit, hcounit⟩
    exact (q_rightAdjoint_eq_star hunit hcounit).symm

noncomputable def qsp {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) : QR Q X Y :=
  fun x y => ζ x y ⊓ qs ζ y x

theorem q_isSymmetric_of_symmPart {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    {ζ : QR Q X Y}
    (hunit : qId Q X ≤ qc (qo (qsp ζ)) (qsp ζ))
    (hcounit : qc (qsp ζ) (qo (qsp ζ)) ≤ qId Q Y) :
    QSymm ζ := by
  have hs_le : qsp ζ ≤ ζ := fun _ _ => inf_le_left
  have hs_op_le : qo (qsp ζ) ≤ qs ζ := fun _ _ => inf_le_right
  have hstar_s : qs (qsp ζ) = qo (qsp ζ) :=
    (q_rightAdjoint_eq_star hunit hcounit).symm
  have hstar_eq : qs ζ = qo (qsp ζ) := by
    refine le_antisymm ?_ hs_op_le
    rw [← hstar_s]
    exact q_star_antitone hs_le
  have hζ_le_s : ζ ≤ qsp ζ := by
    calc ζ = qc ζ (qId Q X) := (q_comp_id_right ζ).symm
      _ ≤ qc ζ (qc (qo (qsp ζ)) (qsp ζ)) :=
          q_comp_mono le_rfl hunit
      _ = qc ζ (qc (qs ζ) (qsp ζ)) := by rw [← hstar_eq]
      _ = qc (qc ζ (qs ζ)) (qsp ζ) :=
          q_comp_assoc ζ (qs ζ) (qsp ζ)
      _ ≤ qc (qId Q Y) (qsp ζ) :=
          q_comp_mono (q_comp_star_le_id ζ) le_rfl
      _ = qsp ζ := q_comp_id_left (qsp ζ)
  have hζ_eq_s : ζ = qsp ζ := le_antisymm hζ_le_s hs_le
  change qs ζ = qo ζ
  rw [hstar_eq, ← hζ_eq_s]

theorem q_qMap_diag_iSup {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    {ζ : QR Q X Y} (hζ : QArrow ζ) (x : X) :
    (⨆ y : Y, qs ζ y x * ζ x y) = 1 := by
  have hunit : qId Q X ≤ qc (qs ζ) ζ :=
    (q_isQMap_iff_id_le_star_comp ζ).mp hζ
  have hcounit : qc ζ (qs ζ) ≤ qId Q Y :=
    q_comp_star_le_id ζ
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y => ?_
    calc qs ζ y x * ζ x y = ζ x y * qs ζ y x := mul_comm _ _
      _ ≤ qc ζ (qs ζ) y y :=
          le_iSup (fun x' => ζ x' y * qs ζ y x') x
      _ ≤ qId Q Y y y := hcounit y y
      _ = 1 := q_id_self y
  · calc (1 : Q) = qId Q X x x := (q_id_self x).symm
      _ ≤ qc (qs ζ) ζ x x := hunit x x

theorem q_qMap_offDiag_mul_eq_bot {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) (x : X) {y z : Y} (hyz : y ≠ z) :
    ζ x z * qs ζ y x = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ζ x z * qs ζ y x
      ≤ qc ζ (qs ζ) y z :=
        le_iSup (fun x' => ζ x' z * qs ζ y x') x
    _ ≤ qId Q Y y z := q_comp_star_le_id ζ y z
    _ = ⊥ := q_id_of_ne hyz

inductive OneQ : Type
  | star : OneQ

inductive TwoQ : Type
  | left : TwoQ
  | right : TwoQ

def WeakLean (Q : Type) [Qnt Q] : Prop :=
  ∀ (I : Type) (p q : I → Q),
    (⨆ i : I, p i * q i) = 1 →
    (∀ i j : I, i ≠ j → p i * q j = ⊥) →
    (1 : Q) ≤ ⨆ i : I, (p i ⊓ q i) * (p i ⊓ q i)

def IsLean (Q : Type) [Qnt Q] : Prop :=
  (∀ p q : Q, p ⊔ q = 1 → p * q = ⊥ → p = 1 ∨ q = 1) ∧
  (∀ p q : Q, p * q = 1 ↔ p = 1 ∧ q = 1)

theorem q_weaklyLean_apply {Q : Type} [Qnt Q]
    (hQ : WeakLean Q) {I : Type} (p q : I → Q)
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥) :
    (1 : Q) ≤ ⨆ i : I, (p i ⊓ q i) * (p i ⊓ q i) := by
  let J : Type := {x : Q × Q // ∃ i : I, p i = x.1 ∧ q i = x.2}
  let p' : J → Q := fun x => x.1.1
  let q' : J → Q := fun x => x.1.2
  have hjoin' : (⨆ x : J, p' x * q' x) = 1 := by
    rw [← hjoin]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x => ?_
      rcases x.2 with ⟨i, hpi, hqi⟩
      dsimp [p', q']
      rw [← hpi, ← hqi]
      exact le_iSup (fun j => p j * q j) i
    · refine iSup_le fun i => ?_
      exact le_iSup (fun x : J => p' x * q' x) ⟨(p i, q i), ⟨i, rfl, rfl⟩⟩
  have horth' : ∀ x y : J, x ≠ y → p' x * q' y = ⊥ := by
    intro x y hxy
    rcases x.2 with ⟨i, hpi, hqi⟩
    rcases y.2 with ⟨j, hpj, hqj⟩
    have hij : i ≠ j := by
      intro h
      subst j
      apply hxy
      apply Subtype.ext
      exact Prod.ext (hpi.symm.trans hpj) (hqi.symm.trans hqj)
    dsimp [p', q']
    rw [← hpi, ← hqj]
    exact horth i j hij
  have hJ := hQ J p' q' hjoin' horth'
  refine le_trans hJ ?_
  refine iSup_le fun x => ?_
  rcases x.2 with ⟨i, hpi, hqi⟩
  dsimp [p', q']
  rw [← hpi, ← hqi]
  exact le_iSup (fun j => (p j ⊓ q j) * (p j ⊓ q j)) i

theorem q_decomp_right_eq_bot_of_left_bot {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    {i : I} (hpi : p i = ⊥) : q i = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc q i = 1 * q i := (one_mul _).symm
    _ = (⨆ j : I, p j * q j) * q i := by rw [hjoin]
    _ = ⨆ j : I, (p j * q j) * q i := q_iSup_mul _ _
    _ ≤ ⊥ := by
        refine iSup_le fun j => ?_
        by_cases h : j = i
        · subst j
          rw [hpi, q_bot_mul, q_bot_mul]

        · refine le_of_eq ?_
          calc (p j * q j) * q i = (p j * q i) * q j := by
                rw [mul_assoc, mul_comm (q j) (q i), ← mul_assoc]
            _ = ⊥ * q j := by rw [horth j i h]
            _ = ⊥ := q_bot_mul _

theorem q_decomp_left_eq_bot_of_right_bot {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    {i : I} (hqi : q i = ⊥) : p i = ⊥ := by
  have hjoin' : (⨆ j : I, q j * p j) = 1 := by
    rw [← hjoin]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun j => by rw [mul_comm]; exact le_iSup (fun l => p l * q l) j
    · exact iSup_le fun j => by rw [mul_comm]; exact le_iSup (fun l => q l * p l) j
  have horth' : ∀ a b : I, a ≠ b → q a * p b = ⊥ := fun a b hab => by
    rw [mul_comm]
    exact horth b a (Ne.symm hab)
  exact q_decomp_right_eq_bot_of_left_bot hjoin' horth' hqi

theorem q_decomp_eq_bot_of_left_eq {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    {i j : I} (hij : i ≠ j) (hp : p i = p j) :
    p i = ⊥ ∧ q i = ⊥ := by
  have hpqi : p i * q i = ⊥ := by
    rw [hp]
    exact horth j i (Ne.symm hij)
  have hpi : p i = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc p i = p i * 1 := (mul_one _).symm
      _ = p i * (⨆ l : I, p l * q l) := by rw [hjoin]
      _ = ⨆ l : I, p i * (p l * q l) := q_mul_iSup _ _
      _ ≤ ⊥ := by
          refine iSup_le fun l => ?_
          by_cases h : l = i
          · subst l
            rw [hpqi, q_mul_bot]

          · refine le_of_eq ?_
            calc p i * (p l * q l) = p l * (p i * q l) := by
                  rw [← mul_assoc, mul_comm (p i) (p l), mul_assoc]
              _ = p l * ⊥ := by rw [horth i l (Ne.symm h)]
              _ = ⊥ := q_mul_bot _
  exact ⟨hpi, q_decomp_right_eq_bot_of_left_bot hjoin horth hpi⟩

theorem q_decomp_eq_bot_of_right_eq {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    {i j : I} (hij : i ≠ j) (hq : q i = q j) :
    p i = ⊥ ∧ q i = ⊥ := by
  have hjoin' : (⨆ l : I, q l * p l) = 1 := by
    rw [← hjoin]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun l => by rw [mul_comm]; exact le_iSup (fun m => p m * q m) l
    · exact iSup_le fun l => by rw [mul_comm]; exact le_iSup (fun m => q m * p m) l
  have horth' : ∀ a b : I, a ≠ b → q a * p b = ⊥ := fun a b hab => by
    rw [mul_comm]
    exact horth b a (Ne.symm hab)
  have h := q_decomp_eq_bot_of_left_eq hjoin' horth' hij hq
  exact ⟨h.2, h.1⟩

def q_decompRel {Q : Type} {I : Type} (p : I → Q) :
    QR Q OneQ I :=
  fun _ i => p i

theorem q_decompRel_star {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    (i : I) (u : OneQ) :
    qs (q_decompRel p) i u = q i := by
  refine le_antisymm ?_ ?_
  · calc qs (q_decompRel p) i u
        = 1 * qs (q_decompRel p) i u := (one_mul _).symm
      _ = (⨆ j : I, p j * q j) * qs (q_decompRel p) i u := by rw [hjoin]
      _ = ⨆ j : I, (p j * q j) * qs (q_decompRel p) i u := q_iSup_mul _ _
      _ ≤ q i := by
          refine iSup_le fun j => ?_
          have hj : qs (q_decompRel p) i u * p j ≤ qId Q I i j := by
            rw [q_mul_le_iff]
            exact iInf_le (fun l => qi (p l) (qId Q I i l)) j
          have hstep : (p j * q j) * qs (q_decompRel p) i u ≤
              q j * qId Q I i j := by
            calc (p j * q j) * qs (q_decompRel p) i u
                = q j * (qs (q_decompRel p) i u * p j) := by
                    rw [mul_comm (p j) (q j), mul_assoc (q j) (p j) _, mul_comm (p j) _]
              _ ≤ q j * qId Q I i j := q_mul_le_mul_left (q j) hj
          by_cases h : j = i
          · subst j
            rw [q_id_self, mul_one] at hstep
            exact hstep
          · rw [q_id_of_ne (Ne.symm h), q_mul_bot] at hstep
            exact le_trans hstep bot_le
  · refine le_iInf fun j => ?_
    rw [← q_mul_le_iff, mul_comm]
    change p j * q i ≤ qId Q I i j
    by_cases h : j = i
    · subst j
      rw [q_id_self, ← hjoin]
      exact le_iSup (fun l => p l * q l) i
    · rw [q_id_of_ne (Ne.symm h), horth j i h]


theorem q_decompRel_isQMap {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥) :
    QArrow (q_decompRel p) := by
  rw [q_isQMap_iff_id_le_star_comp]
  intro u₁ u₂
  cases u₁
  cases u₂
  rw [q_id_self]
  change (1 : Q) ≤ ⨆ i : I, qs (q_decompRel p) i OneQ.star * p i
  rw [← hjoin]
  refine iSup_le fun i => ?_
  rw [mul_comm (p i) (q i), ← q_decompRel_star hjoin horth i OneQ.star]
  exact le_iSup (fun l => qs (q_decompRel p) l OneQ.star * p l) i

theorem q_decompRel_le_of_symmetric {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    (hsym : QSymm (q_decompRel p)) :
    (1 : Q) ≤ ⨆ i : I, (p i ⊓ q i) * (p i ⊓ q i) := by
  rw [← hjoin]
  refine iSup_le fun i => ?_
  have hqi : q i = p i := by
    have h1 := congrFun (congrFun hsym i) OneQ.star
    rw [q_decompRel_star hjoin horth i OneQ.star] at h1
    exact h1
  have hle : p i * q i ≤ (p i ⊓ q i) * (p i ⊓ q i) := by
    rw [hqi]
    exact q_mul_le_mul (le_inf le_rfl le_rfl) (le_inf le_rfl le_rfl)
  exact le_trans hle (le_iSup (fun l => (p l ⊓ q l) * (p l ⊓ q l)) i)

theorem q_decompRel_not_symmetric {Q : Type} [Qnt Q] {I : Type}
    {p q : I → Q}
    (hjoin : (⨆ i : I, p i * q i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * q j = ⊥)
    (hfail : ¬ ((1 : Q) ≤ ⨆ i : I, (p i ⊓ q i) * (p i ⊓ q i))) :
    ¬ QSymm (q_decompRel p) :=
  fun hsym => hfail (q_decompRel_le_of_symmetric hjoin horth hsym)

theorem q_isSymmetric_of_weaklyLean {Q : Type} [Qnt Q]
    (hQ : WeakLean Q) {X : Type} {Y : Type}
    {ζ : QR Q X Y} (hζ : QArrow ζ) :
    QSymm ζ := by
  refine q_isSymmetric_of_symmPart ?_ ?_
  · intro x₁ x₂
    by_cases hx : x₁ = x₂
    · subst x₂
      rw [q_id_self]
      have hjoin : (⨆ y : Y, ζ x₁ y * qs ζ y x₁) = 1 := by
        rw [← q_qMap_diag_iSup hζ x₁]
        refine le_antisymm ?_ ?_
        · exact iSup_le fun y => by
            rw [mul_comm]
            exact le_iSup (fun y' => qs ζ y' x₁ * ζ x₁ y') y
        · exact iSup_le fun y => by
            rw [mul_comm]
            exact le_iSup (fun y' => ζ x₁ y' * qs ζ y' x₁) y
      have horth : ∀ y z : Y, y ≠ z → ζ x₁ y * qs ζ z x₁ = ⊥ :=
        fun _ _ hyz => q_qMap_offDiag_mul_eq_bot ζ x₁ (Ne.symm hyz)
      exact q_weaklyLean_apply hQ (fun y => ζ x₁ y) (fun y => qs ζ y x₁) hjoin horth
    · rw [q_id_of_ne hx]
      exact bot_le
  · intro y z
    refine iSup_le fun x => ?_
    have hle : qsp ζ x z * qo (qsp ζ) y x ≤
        ζ x z * qs ζ y x :=
      q_mul_le_mul inf_le_left inf_le_right
    exact le_trans hle
      (le_trans (le_iSup (fun x' => ζ x' z * qs ζ y x') x) (q_comp_star_le_id ζ y z))

theorem q_all_symmetric_iff_weaklyLean (Q : Type) [Qnt Q] :
    (∀ {X Y : Type} (ζ : QR Q X Y), QArrow ζ → QSymm ζ) ↔
      WeakLean Q := by
  constructor
  · intro hall I p q hjoin horth
    exact q_decompRel_le_of_symmetric hjoin horth
      (hall (q_decompRel p) (q_decompRel_isQMap hjoin horth))
  · intro hQ _ _ _ hζ
    exact q_isSymmetric_of_weaklyLean hQ hζ

theorem q_qMap_eq_of_le {Q : Type} [Qnt Q]
    (hQ : WeakLean Q) {X : Type} {Y : Type}
    {ζ η : QR Q X Y} (hζ : QArrow ζ) (hη : QArrow η)
    (hle : ζ ≤ η) : ζ = η := by
  have hζs : qs ζ = qo ζ := q_isSymmetric_of_weaklyLean hQ hζ
  have hηs : qs η = qo η := q_isSymmetric_of_weaklyLean hQ hη
  have hop : qo η ≤ qo ζ := by
    rw [← hηs, ← hζs]
    exact q_star_antitone hle
  refine le_antisymm hle ?_
  intro x y
  exact hop y x

noncomputable def qg (Q : Type) [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) : QR Q X Y :=
  fun x y => qId Q Y (f x) y

def GraphQ {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QR Q X Y) : Prop :=
  ∃ f : X → Y, ζ = qg Q f

theorem q_graph_self {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) (x : X) :
    qg Q f x (f x) = 1 :=
  q_id_self (f x)

theorem q_graph_of_ne {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) {x : X} {y : Y} (h : f x ≠ y) :
    qg Q f x y = ⊥ :=
  q_id_of_ne h

theorem q_graph_adj_op {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) :
    qId Q X ≤ qc (qo (qg Q f)) (qg Q f) ∧
    qc (qg Q f) (qo (qg Q f)) ≤ qId Q Y := by
  constructor
  · intro x₁ x₂
    by_cases h : x₁ = x₂
    · subst x₂
      rw [q_id_self]
      calc (1 : Q) = 1 * 1 := (mul_one 1).symm
        _ = qo (qg Q f) (f x₁) x₁ * qg Q f x₁ (f x₁) := by
            change 1 * 1 = qId Q Y (f x₁) (f x₁) * qId Q Y (f x₁) (f x₁)
            rw [q_id_self]
        _ ≤ qc (qo (qg Q f)) (qg Q f) x₁ x₁ :=
            le_iSup (fun y => qo (qg Q f) y x₁ * qg Q f x₁ y) (f x₁)
    · rw [q_id_of_ne h]
      exact bot_le
  · intro y z
    refine iSup_le fun x => ?_
    change qId Q Y (f x) z * qId Q Y (f x) y ≤ qId Q Y y z
    by_cases h₁ : f x = z
    · by_cases h₂ : f x = y
      · rw [← h₂, h₁, q_id_self, mul_one]

      · rw [q_id_of_ne h₂, q_mul_bot]
        exact bot_le
    · rw [q_id_of_ne h₁, q_bot_mul]
      exact bot_le

theorem q_graph_isQMap {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) : QArrow (qg Q f) :=
  ⟨qo (qg Q f), q_graph_adj_op f⟩

theorem q_graph_isSymmetric {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) : QSymm (qg Q f) :=
  (q_rightAdjoint_eq_star (q_graph_adj_op f).1 (q_graph_adj_op f).2).symm

theorem q_graph_id (Q : Type) [Qnt Q] (X : Type) :
    qg Q (fun x : X => x) = qId Q X :=
  rfl

theorem q_graph_comp {Q : Type} [Qnt Q]
    {X : Type} {Y : Type} {Z : Type} (g : Y → Z) (f : X → Y) :
    qg Q (fun x => g (f x)) = qc (qg Q g) (qg Q f) := by
  funext x z
  change qId Q Z (g (f x)) z = ⨆ y : Y, qId Q Z (g y) z * qId Q Y (f x) y
  refine le_antisymm ?_ ?_
  · calc qId Q Z (g (f x)) z = qId Q Z (g (f x)) z * 1 := (mul_one _).symm
      _ = qId Q Z (g (f x)) z * qId Q Y (f x) (f x) := by rw [q_id_self]
      _ ≤ ⨆ y : Y, qId Q Z (g y) z * qId Q Y (f x) y :=
          le_iSup (fun y => qId Q Z (g y) z * qId Q Y (f x) y) (f x)
  · refine iSup_le fun y => ?_
    by_cases h : f x = y
    · rw [← h, q_id_self, mul_one]

    · rw [q_id_of_ne h, q_mul_bot]
      exact bot_le

theorem q_graph_injective {Q : Type} [Qnt Q] {X : Type} {Y : Type} :
    Function.Injective (qg Q (X := X) (Y := Y)) := by
  intro f g hfg
  funext x
  by_contra hne
  have h1 : qId Q Y (f x) (f x) = qId Q Y (g x) (f x) :=
    congrFun (congrFun hfg x) (f x)
  rw [q_id_self, q_id_of_ne (Ne.symm hne)] at h1
  exact q_one_ne_bot h1

theorem q_orthJoin_idemp {Q : Type} [Qnt Q] {I : Type}
    {p : I → Q}
    (hjoin : (⨆ i : I, p i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * p j = ⊥)
    (i : I) : p i * p i = p i := by
  calc p i * p i
      = ⨆ j : I, p i * p j := by
          refine le_antisymm (le_iSup (fun j => p i * p j) i) ?_
          refine iSup_le fun j => ?_
          by_cases hij : j = i
          · subst j
            exact le_rfl
          · rw [horth i j (Ne.symm hij)]
            exact bot_le
    _ = p i * (⨆ j : I, p j) := (q_mul_iSup (p i) p).symm
    _ = p i * 1 := by rw [hjoin]
    _ = p i := mul_one (p i)

theorem q_orthJoin_isQMap {Q : Type} [Qnt Q] {I : Type}
    {p : I → Q}
    (hjoin : (⨆ i : I, p i) = 1)
    (horth : ∀ i j : I, i ≠ j → p i * p j = ⊥) :
    QArrow (q_decompRel p) := by
  have hjoin' : (⨆ i : I, p i * p i) = 1 := by
    rw [← hjoin]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun i => by
        rw [q_orthJoin_idemp hjoin horth i]
        exact le_iSup p i
    · exact iSup_le fun i => by
        rw [← q_orthJoin_idemp hjoin horth i]
        exact le_iSup (fun j => p j * p j) i
  exact q_decompRel_isQMap hjoin' horth

theorem q_orthJoin_exists_eq_one_of_isGraph {Q : Type} [Qnt Q] {I : Type}
    {p : I → Q}
    (hg : GraphQ (q_decompRel p)) :
    ∃ i : I, p i = 1 ∧ ∀ j : I, j ≠ i → p j = ⊥ := by
  rcases hg with ⟨f, hf⟩
  refine ⟨f OneQ.star, ?_, ?_⟩
  · have h1 := congrFun (congrFun hf OneQ.star) (f OneQ.star)
    change p (f OneQ.star) = qId Q I (f OneQ.star) (f OneQ.star) at h1
    rw [q_id_self] at h1
    exact h1
  · intro j hj
    have h1 := congrFun (congrFun hf OneQ.star) j
    change p j = qId Q I (f OneQ.star) j at h1
    rw [q_id_of_ne (Ne.symm hj)] at h1
    exact h1

theorem q_orthJoin_not_isGraph {Q : Type} [Qnt Q] {I : Type}
    {p : I → Q}
    (hno : ∀ i : I, p i ≠ 1) :
    ¬ GraphQ (q_decompRel p) := by
  intro hg
  rcases q_orthJoin_exists_eq_one_of_isGraph hg with ⟨i, hi, _⟩
  exact hno i hi

theorem q_pair_ne {Q : Type} [Qnt Q] {p q : Q}
    (hsup : p ⊔ q = 1) (hmul : p * q = ⊥) : p ≠ q := by
  intro heq
  subst q
  have hp1 : p = 1 := by
    rw [← hsup]
    exact le_antisymm le_sup_left (sup_le le_rfl le_rfl)
  rw [hp1, mul_one] at hmul
  exact q_one_ne_bot hmul

def q_pairFun {Q : Type} (p q : Q) : TwoQ → Q
  | TwoQ.left => p
  | TwoQ.right => q

def q_pairRel {Q : Type} (p q : Q) :
    QR Q OneQ TwoQ :=
  q_decompRel (q_pairFun p q)

theorem q_pairRel_isQMap {Q : Type} [Qnt Q] {p q : Q}
    (hsup : p ⊔ q = 1) (hmul : p * q = ⊥) :
    QArrow (q_pairRel p q) := by
  have hjoin : (⨆ y : TwoQ, q_pairFun p q y) = 1 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun y => ?_
      cases y with
      | left =>
        change p ≤ 1
        rw [← hsup]
        exact le_sup_left
      | right =>
        change q ≤ 1
        rw [← hsup]
        exact le_sup_right
    · rw [← hsup]
      exact sup_le
        (le_iSup (q_pairFun p q) TwoQ.left)
        (le_iSup (q_pairFun p q) TwoQ.right)
  have horth : ∀ y z : TwoQ, y ≠ z →
      q_pairFun p q y * q_pairFun p q z = ⊥ := by
    intro y z hyz
    cases y with
    | left =>
      cases z with
      | left => exact False.elim (hyz rfl)
      | right => exact hmul
    | right =>
      cases z with
      | left =>
        change q * p = ⊥
        rw [mul_comm]
        exact hmul
      | right => exact False.elim (hyz rfl)
  exact q_orthJoin_isQMap hjoin horth

theorem q_pairRel_or_of_isGraph {Q : Type} [Qnt Q] {p q : Q}
    (hg : GraphQ (q_pairRel p q)) : p = 1 ∨ q = 1 := by
  rcases q_orthJoin_exists_eq_one_of_isGraph hg with ⟨y, hy, _⟩
  cases y with
  | left => exact Or.inl hy
  | right => exact Or.inr hy

theorem q_pairRel_not_isGraph {Q : Type} [Qnt Q] {p q : Q}
    (hp : p ≠ 1) (hq : q ≠ 1) : ¬ GraphQ (q_pairRel p q) := by
  intro hg
  rcases q_pairRel_or_of_isGraph hg with rfl | rfl
  · exact hp rfl
  · exact hq rfl

def q_unitRel {Q : Type} (p : Q) :
    QR Q OneQ OneQ :=
  q_decompRel (fun _ : OneQ => p)

theorem q_unitRel_isQMap {Q : Type} [Qnt Q] {p q : Q}
    (hmul : p * q = 1) :
    QArrow (q_unitRel p) := by
  have hjoin : (⨆ _ : OneQ, p * q) = 1 := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun _ => le_of_eq hmul
    · rw [← hmul]
      exact le_iSup (fun _ : OneQ => p * q) OneQ.star
  have horth : ∀ i j : OneQ, i ≠ j → p * q = ⊥ := by
    intro i j hij
    cases i
    cases j
    exact False.elim (hij rfl)
  exact q_decompRel_isQMap hjoin horth

theorem q_unitRel_eq_one_of_isGraph {Q : Type} [Qnt Q] {p : Q}
    (hg : GraphQ (q_unitRel p)) : p = 1 := by
  rcases q_orthJoin_exists_eq_one_of_isGraph hg with ⟨_, h, _⟩
  exact h

theorem q_unitRel_not_isGraph {Q : Type} [Qnt Q] {p : Q}
    (hp : p ≠ 1) : ¬ GraphQ (q_unitRel p) :=
  fun hg => hp (q_unitRel_eq_one_of_isGraph hg)

theorem q_isGraph_of_lean {Q : Type} [Qnt Q]
    (hQ : IsLean Q) {X : Type} {Y : Type}
    {ζ : QR Q X Y} (hζ : QArrow ζ) :
    GraphQ ζ := by
  have hex : ∀ x : X, ∃ y : Y, qs ζ y x * ζ x y ≠ ⊥ := by
    intro x
    by_contra hall
    have hbot : (⨆ y : Y, qs ζ y x * ζ x y) ≤ ⊥ := by
      refine iSup_le fun y => ?_
      by_contra hle
      apply hall
      refine ⟨y, fun h => hle ?_⟩
      rw [h]

    rw [q_qMap_diag_iSup hζ x] at hbot
    exact q_not_one_le_bot hbot
  let f : X → Y := fun x => Classical.choose (hex x)
  have hf_ne : ∀ x : X, qs ζ (f x) x * ζ x (f x) ≠ ⊥ :=
    fun x => Classical.choose_spec (hex x)
  have hf_eq : ∀ x : X, qs ζ (f x) x = 1 ∧ ζ x (f x) = 1 := by
    intro x
    let p : Q := qs ζ (f x) x * ζ x (f x)
    let q : Q := ⨆ y : {y : Y // y ≠ f x}, qs ζ y.1 x * ζ x y.1
    have hdiag : (⨆ y : Y, qs ζ y x * ζ x y) = 1 := q_qMap_diag_iSup hζ x
    have hsup : p ⊔ q = 1 := by
      refine le_antisymm ?_ ?_
      · rw [← hdiag]
        refine sup_le ?_ ?_
        · exact le_iSup (fun y => qs ζ y x * ζ x y) (f x)
        · refine iSup_le fun y => ?_
          exact le_iSup (fun y' => qs ζ y' x * ζ x y') y.1
      · rw [← hdiag]
        refine iSup_le fun y => ?_
        by_cases hy : y = f x
        · rw [hy]
          exact le_sup_left
        · exact le_trans
            (le_iSup (fun y' : {y : Y // y ≠ f x} => qs ζ y'.1 x * ζ x y'.1) ⟨y, hy⟩)
            le_sup_right
    have hmul : p * q = ⊥ := by
      refine le_antisymm ?_ bot_le
      dsimp [q]
      rw [q_mul_iSup]
      refine iSup_le fun y => ?_
      have hoff : ζ x (f x) * qs ζ y.1 x = ⊥ :=
        q_qMap_offDiag_mul_eq_bot ζ x y.2
      refine le_of_eq ?_
      calc p * (qs ζ y.1 x * ζ x y.1)
          = (qs ζ (f x) x * ζ x (f x)) * (qs ζ y.1 x * ζ x y.1) := rfl
        _ = (ζ x (f x) * qs ζ y.1 x) * (qs ζ (f x) x * ζ x y.1) :=
            q_mul_four _ _ _ _
        _ = ⊥ * (qs ζ (f x) x * ζ x y.1) := by rw [hoff]
        _ = ⊥ := q_bot_mul _
    have hq_ne : q ≠ 1 := by
      intro hq1
      have hp_bot : p = ⊥ := by
        calc p = p * 1 := (mul_one p).symm
          _ = p * q := by rw [hq1]
          _ = ⊥ := hmul
      exact hf_ne x hp_bot
    have hp1 : p = 1 := by
      rcases hQ.1 p q hsup hmul with hp | hq1
      · exact hp
      · exact False.elim (hq_ne hq1)
    exact (hQ.2 (qs ζ (f x) x) (ζ x (f x))).mp hp1
  refine ⟨f, ?_⟩
  funext x y
  by_cases hy : f x = y
  · rw [← hy, q_graph_self]
    exact (hf_eq x).2
  · rw [q_graph_of_ne f hy]
    calc ζ x y = ζ x y * 1 := (mul_one _).symm
      _ = ζ x y * qs ζ (f x) x := by rw [(hf_eq x).1]
      _ = ⊥ := q_qMap_offDiag_mul_eq_bot ζ x hy

theorem q_all_graph_iff_lean (Q : Type) [Qnt Q] :
    (∀ {X Y : Type} (ζ : QR Q X Y), QArrow ζ → GraphQ ζ) ↔
      IsLean Q := by
  constructor
  · intro hall
    constructor
    · intro p q hsup hmul
      exact q_pairRel_or_of_isGraph
        (hall (q_pairRel p q) (q_pairRel_isQMap hsup hmul))
    · intro p q
      constructor
      · intro hmul
        have hp : p = 1 :=
          q_unitRel_eq_one_of_isGraph (hall (q_unitRel p) (q_unitRel_isQMap hmul))
        have hq : q = 1 := by
          rw [hp, one_mul] at hmul
          exact hmul
        exact ⟨hp, hq⟩
      · rintro ⟨rfl, rfl⟩
        exact mul_one 1
  · intro hQ _ _ _ hζ
    exact q_isGraph_of_lean hQ hζ

theorem q_lean_imp_weaklyLean {Q : Type} [Qnt Q]
    (hQ : IsLean Q) : WeakLean Q := by
  rw [← q_all_symmetric_iff_weaklyLean]
  intro _ _ _ hζ
  rcases q_isGraph_of_lean hQ hζ with ⟨f, rfl⟩
  exact q_graph_isSymmetric f

structure QHom (Q : Type) [Qnt Q] (X : Type) (Y : Type) where
  rel : QR Q X Y
  isQMap : QArrow rel

theorem QHom.ext {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    {f g : QHom Q X Y} (h : f.rel = g.rel) : f = g := by
  cases f
  cases g
  dsimp at h
  subst h
  rfl

noncomputable def QHom.id (Q : Type) [Qnt Q] (X : Type) :
    QHom Q X X :=
  ⟨qId Q X, q_isQMap_id Q X⟩

def QHom.comp {Q : Type} [Qnt Q] {X : Type} {Y : Type} {Z : Type}
    (ξ : QHom Q Y Z) (ζ : QHom Q X Y) : QHom Q X Z :=
  ⟨qc ξ.rel ζ.rel, q_isQMap_comp ξ.isQMap ζ.isQMap⟩

theorem QHom.comp_id {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QHom Q X Y) :
    QHom.comp ζ (QHom.id Q X) = ζ :=
  QHom.ext (q_comp_id_right ζ.rel)

theorem QHom.id_comp {Q : Type} [Qnt Q] {X : Type} {Y : Type}
    (ζ : QHom Q X Y) :
    QHom.comp (QHom.id Q Y) ζ = ζ :=
  QHom.ext (q_comp_id_left ζ.rel)

theorem QHom.comp_assoc {Q : Type} [Qnt Q]
    {X : Type} {Y : Type} {Z : Type} {W : Type}
    (θ : QHom Q Z W) (ξ : QHom Q Y Z) (ζ : QHom Q X Y) :
    QHom.comp θ (QHom.comp ξ ζ) = QHom.comp (QHom.comp θ ξ) ζ :=
  QHom.ext (q_comp_assoc θ.rel ξ.rel ζ.rel)

noncomputable def q_graphMap (Q : Type) [Qnt Q] {X : Type} {Y : Type}
    (f : X → Y) : QHom Q X Y :=
  ⟨qg Q f, q_graph_isQMap f⟩

theorem q_graphMap_id (Q : Type) [Qnt Q] (X : Type) :
    q_graphMap Q (fun x : X => x) = QHom.id Q X :=
  QHom.ext (q_graph_id Q X)

theorem q_graphMap_comp {Q : Type} [Qnt Q]
    {X : Type} {Y : Type} {Z : Type} (g : Y → Z) (f : X → Y) :
    q_graphMap Q (fun x => g (f x)) =
      QHom.comp (q_graphMap Q g) (q_graphMap Q f) :=
  QHom.ext (q_graph_comp g f)

theorem q_graphMap_injective {Q : Type} [Qnt Q] {X : Type} {Y : Type} :
    Function.Injective (q_graphMap Q (X := X) (Y := Y)) := by
  intro f g h
  exact q_graph_injective (congrArg QHom.rel h)

theorem q_graphMap_bijective_of_lean {Q : Type} [Qnt Q]
    (hQ : IsLean Q) (X : Type) (Y : Type) :
    Function.Bijective (q_graphMap Q (X := X) (Y := Y)) := by
  refine ⟨q_graphMap_injective, ?_⟩
  intro ζ
  rcases q_isGraph_of_lean hQ ζ.isQMap with ⟨f, hf⟩
  exact ⟨f, QHom.ext hf.symm⟩

noncomputable def q_graphEquiv {Q : Type} [Qnt Q]
    (hQ : IsLean Q) (X : Type) (Y : Type) :
    (X → Y) ≃ QHom Q X Y :=
  Equiv.ofBijective (q_graphMap Q (X := X) (Y := Y))
    (q_graphMap_bijective_of_lean hQ X Y)

theorem q_graphEquiv_apply {Q : Type} [Qnt Q]
    (hQ : IsLean Q) {X : Type} {Y : Type} (f : X → Y) :
    q_graphEquiv hQ X Y f = q_graphMap Q f :=
  rfl

theorem q_graphEquiv_id {Q : Type} [Qnt Q]
    (hQ : IsLean Q) (X : Type) :
    q_graphEquiv hQ X X (fun x => x) = QHom.id Q X :=
  q_graphMap_id Q X

theorem q_graphEquiv_comp {Q : Type} [Qnt Q]
    (hQ : IsLean Q) {X : Type} {Y : Type} {Z : Type}
    (g : Y → Z) (f : X → Y) :
    q_graphEquiv hQ X Z (fun x => g (f x)) =
      QHom.comp (q_graphEquiv hQ Y Z g) (q_graphEquiv hQ X Y f) :=
  q_graphMap_comp g f

theorem q_graphEquiv_symm_id {Q : Type} [Qnt Q]
    (hQ : IsLean Q) (X : Type) :
    (q_graphEquiv hQ X X).symm (QHom.id Q X) = fun x => x := by
  apply (q_graphEquiv hQ X X).injective
  rw [Equiv.apply_symm_apply]
  exact (q_graphEquiv_id hQ X).symm

theorem q_graphEquiv_symm_comp {Q : Type} [Qnt Q]
    (hQ : IsLean Q) {X : Type} {Y : Type} {Z : Type}
    (ξ : QHom Q Y Z) (ζ : QHom Q X Y) :
    (q_graphEquiv hQ X Z).symm (QHom.comp ξ ζ) =
      fun x => (q_graphEquiv hQ Y Z).symm ξ ((q_graphEquiv hQ X Y).symm ζ x) := by
  apply (q_graphEquiv hQ X Z).injective
  rw [Equiv.apply_symm_apply,
    q_graphEquiv_comp hQ ((q_graphEquiv hQ Y Z).symm ξ) ((q_graphEquiv hQ X Y).symm ζ),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem q_integral_lean_iff {Q : Type} [Qnt Q]
    (hInt : IntegralQ Q) :
    IsLean Q ↔ ∀ p q : Q, p ⊔ q = ⊤ → p * q = ⊥ → p = ⊤ ∨ q = ⊤ := by
  constructor
  · intro hQ p q hsup hmul
    rw [← hInt] at hsup ⊢
    exact hQ.1 p q hsup hmul
  · intro h
    constructor
    · intro p q hsup hmul
      rw [hInt] at hsup ⊢
      exact h p q hsup hmul
    · intro p q
      exact q_integral_mul_eq_one_iff hInt

theorem q_integral_all_graph_iff (Q : Type) [Qnt Q]
    (hInt : IntegralQ Q) :
    (∀ {X Y : Type} (ζ : QR Q X Y), QArrow ζ → GraphQ ζ) ↔
      ∀ p q : Q, p ⊔ q = ⊤ → p * q = ⊥ → p = ⊤ ∨ q = ⊤ :=
  (q_all_graph_iff_lean Q).trans (q_integral_lean_iff hInt)

structure Qoid (C : Type*) (H : C → C → Type) [∀ i j, CompleteLattice (H i j)] where
  unit : ∀ x, H x x
  mul : ∀ {x y z}, H y z → H x y → H x z
  lid : ∀ {x y} (f : H x y), mul (unit y) f = f
  rid : ∀ {x y} (f : H x y), mul f (unit x) = f
  assoc : ∀ {x y z t} (h : H z t) (g : H y z) (f : H x y),
    mul h (mul g f) = mul (mul h g) f
  extn : ∀ {x y z}, H x y → H x z → H y z
  lift : ∀ {x y z}, H y z → H x z → H x y
  left_gc : ∀ {x y z} (f : H x y) (g : H y z) (h : H x z), mul g f ≤ h ↔ g ≤ extn f h
  right_gc : ∀ {x y z} (f : H x y) (g : H y z) (h : H x z), mul g f ≤ h ↔ f ≤ lift g h

def claim_1 : Prop :=
  ∀ (Q : Type) [Qnt Q] (p q r : Q), p * q ≤ r ↔ p ≤ qi q r

theorem prove_claim_1 : claim_1 := by
  intro Q inst p q r
  exact q_mul_le_iff

def claim_2 : Prop :=
  ∀ (Q : Type) [Qnt Q], DivisibleQ Q → IntegralQ Q

theorem prove_claim_2 : claim_2 := by
  intro Q inst
  exact q_divisible_imp_integral

def claim_3 : Prop :=
  ∀ {C : Type 1} {H : C → C → Type} [∀ i j, CompleteLattice (H i j)]
    (A : Qoid C H) {x y : C} (u : H x y) (v : H y x),
    A.unit x ≤ A.mul v u → A.mul u v ≤ A.unit y →
    v = A.lift u (A.unit y) ∧ u = A.extn v (A.unit y)

theorem prove_claim_3 : claim_3 := by
  intro C H inst A x y u v h k
  constructor
  · refine le_antisymm ((A.right_gc _ _ _).mp k) ?_
    let t := A.lift u (A.unit y)
    have ht : A.mul u t ≤ A.unit y := (A.right_gc _ _ _).mpr le_rfl
    calc
      t = A.mul (A.unit x) t := (A.lid t).symm
      _ ≤ A.mul (A.mul v u) t := (A.left_gc _ _ _).mpr
        (h.trans ((A.left_gc _ _ _).mp le_rfl))
      _ = A.mul v (A.mul u t) := (A.assoc _ _ _).symm
      _ ≤ A.mul v (A.unit y) := (A.right_gc _ _ _).mpr
        (ht.trans ((A.right_gc _ _ _).mp le_rfl))
      _ = v := A.rid _
  · refine le_antisymm ((A.left_gc _ _ _).mp k) ?_
    let t := A.extn v (A.unit y)
    have ht : A.mul t v ≤ A.unit y := (A.left_gc _ _ _).mpr le_rfl
    calc
      t = A.mul t (A.unit x) := (A.rid t).symm
      _ ≤ A.mul t (A.mul v u) := (A.right_gc _ _ _).mpr
        (h.trans ((A.right_gc _ _ _).mp le_rfl))
      _ = A.mul (A.mul t v) u := A.assoc _ _ _
      _ ≤ A.mul (A.unit y) u := (A.left_gc _ _ _).mpr
        (ht.trans ((A.left_gc _ _ _).mp le_rfl))
      _ = u := A.lid _

def claim_4 : Prop :=
  ∀ {C : Type 1} {H : C → C → Type} [∀ i j, CompleteLattice (H i j)]
    (A : Qoid C H) {x y : C} (u : H x y),
    (∃ v : H y x, A.unit x ≤ A.mul v u ∧ A.mul u v ≤ A.unit y) ↔
      A.unit x ≤ A.mul (A.lift u (A.unit y)) u

theorem prove_claim_4 : claim_4 := by
  intro C H inst A x y u
  constructor
  · rintro ⟨v,h,k⟩
    rw [← (prove_claim_3 A u v h k).1]
    exact h
  · intro h
    exact ⟨_,h,(A.right_gc _ _ _).mpr le_rfl⟩

def qext {Q X Y Z : Type} [Qnt Q] (f : QR Q X Y) (h : QR Q X Z) : QR Q Y Z :=
  fun y z => ⨅ x, qi (f x y) (h x z)

def qlift {Q X Y Z : Type} [Qnt Q] (g : QR Q Y Z) (h : QR Q X Z) : QR Q X Y :=
  fun x y => ⨅ z, qi (g y z) (h x z)

theorem qleft {Q X Y Z : Type} [Qnt Q] (f : QR Q X Y) (g : QR Q Y Z) (h : QR Q X Z) :
    qc g f ≤ h ↔ g ≤ qext f h := by
  constructor
  · intro a y z
    exact le_iInf fun x => q_mul_le_iff.mp ((le_iSup (fun i => g i z * f x i) y).trans (a x z))
  · intro a x z
    exact iSup_le fun y => q_mul_le_iff.mpr ((a y z).trans (iInf_le _ x))

theorem qright {Q X Y Z : Type} [Qnt Q] (f : QR Q X Y) (g : QR Q Y Z) (h : QR Q X Z) :
    qc g f ≤ h ↔ f ≤ qlift g h := by
  constructor
  · intro a x y
    refine le_iInf fun z => q_mul_le_iff.mp ?_
    rw [mul_comm]
    exact (le_iSup (fun i => g i z * f x i) y).trans (a x z)
  · intro a x z
    refine iSup_le fun y => ?_
    rw [mul_comm]
    exact q_mul_le_iff.mpr ((a x y).trans (iInf_le _ z))

noncomputable def RQoid (Q : Type) [Qnt Q] : Qoid Type (QR Q) where
  unit := qId Q
  mul := qc
  lid := q_comp_id_left
  rid := q_comp_id_right
  assoc := q_comp_assoc
  extn := qext
  lift := qlift
  left_gc := qleft
  right_gc := qright

def claim_5 : Prop :=
  ∀ (Q : Type) [Qnt Q], ∃ A : Qoid Type (QR Q),
    (∀ X, A.unit X = qId Q X) ∧
    ∀ {X Y Z : Type} (f : QR Q X Y) (g : QR Q Y Z) (h : QR Q X Z),
      A.mul g f = qc g f ∧ A.extn f h = qext f h ∧ A.lift g h = qlift g h ∧
      ∀ (I : Type) (s : I → QR Q X Y) (t : I → QR Q Y Z),
        qc g (⨆ i, s i) = ⨆ i, qc g (s i) ∧ qc (⨆ i, t i) f = ⨆ i, qc (t i) f

theorem prove_claim_5 : claim_5 := by
  intro Q inst
  refine ⟨RQoid Q, fun _ => rfl, ?_⟩
  intro X Y Z f g h
  refine ⟨rfl,rfl,rfl,?_⟩
  intro I s t
  have a : GaloisConnection (qc g : QR Q X Y → QR Q X Z) (qlift g) :=
    fun f' h' => qright f' g h'
  have b : GaloisConnection (fun g' : QR Q Y Z => qc g' f) (qext f) :=
    fun g' h' => qleft f g' h'
  exact ⟨a.l_iSup, b.l_iSup⟩

def claim_6 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] (f : QR Q X Y) (g : QR Q Y Z),
    QArrow (qId Q X) ∧ (QArrow f → QArrow g → QArrow (qc g f)) ∧
    (QArrow f ↔ ∀ x, 1 ≤ ⨆ y, qs f y x * f x y) ∧
    (∀ y z, (⨆ x, f x z * qs f y x) ≤ qId Q Y y z)

theorem prove_claim_6 : claim_6 := by
  intro Q X Y Z inst f g
  refine ⟨q_isQMap_id Q X,fun hf hg => q_isQMap_comp hg hf,?_,q_comp_star_le_id f⟩
  rw [q_isQMap_iff_id_le_star_comp]
  constructor
  · intro h x
    rw [← q_id_self (Q := Q) x]
    exact h x x
  · intro h x x'
    by_cases e : x = x'
    · subst x'
      rw [q_id_self]
      exact h x
    · rw [q_id_of_ne e]
      exact bot_le

def claim_7 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (f : QR Q X Y), QArrow f →
    (∀ x, qc (qs f) f x x = 1) ∧ (∀ x y z, y ≠ z → f x z * qs f y x = ⊥)

theorem prove_claim_7 : claim_7 := by
  intro Q X Y inst f hf
  exact ⟨q_qMap_diag_iSup hf, fun x _ _ e => q_qMap_offDiag_mul_eq_bot f x e⟩

theorem qRightComp {Q : Type} [Qnt Q]
    {X : Type} {Y : Type} {Z : Type}
    {ξ : QR Q Y Z} {ζ : QR Q X Y}
    (hξ : QArrow ξ) (hζ : QArrow ζ) :
    qs (qc ξ ζ) = qc (qs ζ) (qs ξ) := by
  rcases hξ with ⟨ξ', hξu, hξc⟩
  rcases hζ with ⟨ζ', hζu, hζc⟩
  rw [← q_rightAdjoint_eq_star hζu hζc, ← q_rightAdjoint_eq_star hξu hξc]
  symm
  apply q_rightAdjoint_eq_star
  · calc qId Q X ≤ qc ζ' ζ := hζu
      _ = qc ζ' (qc (qId Q Y) ζ) := by rw [q_comp_id_left]
      _ ≤ qc ζ' (qc (qc ξ' ξ) ζ) :=
          q_comp_mono le_rfl (q_comp_mono hξu le_rfl)
      _ = qc ζ' (qc ξ' (qc ξ ζ)) := by rw [← q_comp_assoc ξ' ξ ζ]
      _ = qc (qc ζ' ξ') (qc ξ ζ) := q_comp_assoc ζ' ξ' (qc ξ ζ)
  · calc qc (qc ξ ζ) (qc ζ' ξ')
        = qc ξ (qc ζ (qc ζ' ξ')) :=
          (q_comp_assoc ξ ζ (qc ζ' ξ')).symm
      _ = qc ξ (qc (qc ζ ζ') ξ') := by rw [q_comp_assoc ζ ζ' ξ']
      _ ≤ qc ξ (qc (qId Q Y) ξ') :=
          q_comp_mono le_rfl (q_comp_mono hζc le_rfl)
      _ = qc ξ ξ' := by rw [q_comp_id_left]
      _ ≤ qId Q Z := hξc

theorem q_pre {Q X Y Z : Type} [Qnt Q] (r : QR Q Y Z) (f : X → Y) (x : X) (z : Z) :
    qc r (qg Q f) x z = r (f x) z := by
  refine le_antisymm (iSup_le fun y => ?_) ?_
  · by_cases e : f x = y
    · subst y
      rw [q_graph_self,mul_one]
    · rw [q_graph_of_ne f e,q_mul_bot]
      exact bot_le
  · exact le_iSup_of_le (f x) (by rw [q_graph_self, mul_one])

theorem q_push {Q X Y Z : Type} [Qnt Q] (r : QR Q X Y) (f : Y → Z)
    (hf : Function.Injective f) (x : X) (y : Y) :
    qc (qg Q f) r x (f y) = r x y := by
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · by_cases e : i = y
    · subst i
      rw [q_graph_self,one_mul]
    · rw [q_graph_of_ne f (hf.ne e),q_bot_mul]
      exact bot_le
  · exact le_iSup_of_le y (by rw [q_graph_self, one_mul])

theorem q_miss {Q X Y Z : Type} [Qnt Q] (r : QR Q X Y) (f : Y → Z)
    (x : X) (z : Z) (hz : ∀ y, f y ≠ z) :
    qc (qg Q f) r x z = ⊥ := by
  apply le_bot_iff.mp
  refine iSup_le fun i => ?_
  rw [q_graph_of_ne f (hz i),q_bot_mul]

theorem q_pusht {Q X Y Z : Type} [Qnt Q] {r : QR Q X Y} (hr : QArrow r) (f : Y → Z)
    (hf : Function.Injective f) (x : X) (y : Y) :
    qs (qc (qg Q f) r) (f y) x = qs r y x := by
  rw [qRightComp (q_graph_isQMap f) hr, show qs (qg Q f) = qo (qg Q f) from q_graph_isSymmetric f]
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · change qs r i x * qg Q f i (f y) ≤ _
    by_cases e : i = y
    · subst i
      rw [q_graph_self,mul_one]
    · rw [q_graph_of_ne f (hf.ne e),q_mul_bot]
      exact bot_le
  · refine le_iSup_of_le y ?_
    change _ ≤ qs r y x * qg Q f y (f y)
    rw [q_graph_self,mul_one]

def claim_8 : Prop :=
  ∀ (Q W X Y : Type) [Qnt Q] (r : QR Q X Y) (i : W → X),
    QArrow r → QArrow (fun w y => r (i w) y) ∧
      ∀ y w, qs (fun a b => r (i a) b) y w = qs r y (i w)

theorem prove_claim_8 : claim_8 := by
  intro Q W X Y inst r i hr
  have h : qc r (qg Q i) = fun w y => r (i w) y :=
    funext fun w => funext fun y => q_pre r i w y
  rw [← h]
  exact ⟨q_isQMap_comp hr (q_graph_isQMap i),fun y w => by rw [h]; rfl⟩

def claim_9 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] (r : QR Q X Y) (i : Y → Z), Function.Injective i → QArrow r →
    (∃! s : QR Q X Z, QArrow s ∧ ∀ x y, s x (i y) = r x y ∧ qs s (i y) x = qs r y x) ∧
    (QArrow (qc (qg Q i) r) ∧ ∀ x y, qc (qg Q i) r x (i y) = r x y ∧
      qs (qc (qg Q i) r) (i y) x = qs r y x) ∧
    ∀ x z, (∀ y, i y ≠ z) → qc (qg Q i) r x z = ⊥

theorem prove_claim_9 : claim_9 := by
  intro Q X Y Z inst r i hi hr
  have a := q_isQMap_comp (q_graph_isQMap i) hr
  have b := fun x y => And.intro (q_push r i hi x y) (q_pusht hr i hi x y)
  refine ⟨⟨_, ⟨a,b⟩, ?_⟩, ⟨a,b⟩, q_miss r i⟩
  rintro s ⟨-,hs⟩
  funext x z
  by_cases e : ∃ y, i y = z
  · obtain ⟨y,rfl⟩ := e
    exact ((hs x y).1).trans (q_push r i hi x y).symm
  · have hz : ∀ y, i y ≠ z := fun y h => e ⟨y,h⟩
    rw [q_miss r i x z hz]
    apply le_bot_iff.mp
    calc
      s x z = s x z * 1 := (mul_one _).symm
      _ = s x z * (⨆ y, qs r y x * r x y) := by rw [q_qMap_diag_iSup hr]
      _ ≤ ⊥ := by
        rw [q_mul_iSup]
        refine iSup_le fun y => ?_
        rw [← (hs x y).2,← mul_assoc,q_qMap_offDiag_mul_eq_bot s x (hz y),q_bot_mul]

def claim_10 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q],
    (∀ f : X → Y, QArrow (qg Q f) ∧ QSymm (qg Q f)) ∧
    Function.Injective (qg Q (X := X) (Y := Y)) ∧ qg Q (fun x : X => x) = qId Q X ∧
    ∀ (g : Y → Z) (f : X → Y), qg Q (g ∘ f) = qc (qg Q g) (qg Q f)

theorem prove_claim_10 : claim_10 := by
  intro Q X Y Z inst
  exact ⟨fun f => ⟨q_graph_isQMap f,q_graph_isSymmetric f⟩,q_graph_injective,
    q_graph_id Q X,fun g f => q_graph_comp g f⟩

def claim_11 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (r : QR Q X Y), QArrow r →
    (QSymm r ↔ QArrow (qsp r) ∧ QSymm (qsp r))

theorem prove_claim_11 : claim_11 := by
  intro Q X Y inst r hr
  constructor
  · intro h
    have e : qsp r = r := by
      funext x y
      change r x y ⊓ qs r y x = _
      rw [show qs r = qo r from h]
      change r x y ⊓ r x y = r x y
      rw [inf_idem]
    rw [e]
    exact ⟨hr,h⟩
  · rintro ⟨a,b⟩
    exact q_isSymmetric_of_symmPart ((q_isSymmetric_iff_adj_op a).mp b).1
      ((q_isSymmetric_iff_adj_op a).mp b).2

theorem qSingle {Q I : Type} [Qnt Q] (p q : I → Q)
    (h : (⨆ i, p i * q i) = 1) (d : ∀ i j, i ≠ j → p i * q j = ⊥) (i : I) :
    p i = (p i * p i) * q i := by
  refine le_antisymm ?_ ?_
  · calc
      p i = p i * 1 := (mul_one _).symm
      _ = p i * (⨆ j, p j * q j) := by rw [h]
      _ ≤ _ := by
        rw [q_mul_iSup]
        refine iSup_le fun j => ?_
        by_cases e : i = j
        · subst j
          rw [mul_assoc]
        · rw [mul_left_comm,d i j e,q_mul_bot]
          exact bot_le
  · rw [mul_assoc]
    have u := le_iSup (fun j => p j * q j) i
    rw [h] at u
    exact (q_mul_le_mul_left (p i) u).trans_eq (mul_one _)

theorem qIntWeak {Q : Type} [Qnt Q] (h : IntegralQ Q) : WeakLean Q := by
  intro I p q a b
  have e : ∀ i, p i ≤ q i := by
    intro i
    have u : p i * p i ≤ 1 := h.symm ▸ (le_top : p i * p i ≤ ⊤)
    exact (qSingle p q a b i).le.trans ((q_mul_le_mul_right (q i) u).trans_eq (one_mul _))
  have f : ∀ i, q i ≤ p i := by
    intro i
    have u : q i * q i ≤ 1 := h.symm ▸ (le_top : q i * q i ≤ ⊤)
    have v : (⨆ j, q j * p j) = 1 := by simpa only [mul_comm] using a
    have w : ∀ j k, j ≠ k → q j * p k = ⊥ :=
      fun j k l => (mul_comm _ _).trans (b k j l.symm)
    exact (qSingle q p v w i).le.trans ((q_mul_le_mul_right (p i) u).trans_eq (one_mul _))
  rw [← a]
  exact iSup_mono fun i => q_mul_le_mul (le_inf le_rfl (e i)) (le_inf (f i) le_rfl)

def claim_12 : Prop :=
  ∀ (Q : Type) [Qnt Q], IntegralQ Q →
    (∀ p q : Q, p * q = 1 ↔ p = 1 ∧ q = 1) ∧
    (IsLean Q ↔ ∀ p q : Q, p ⊔ q = ⊤ → p * q = ⊥ → p = ⊤ ∨ q = ⊤)

theorem prove_claim_12 : claim_12 := by
  intro Q inst h
  exact ⟨fun _ _ => q_integral_mul_eq_one_iff h,q_integral_lean_iff h⟩

def claim_13 : Prop :=
  ∀ (Q : Type) [Qnt Q], IsLean Q → WeakLean Q

theorem prove_claim_13 : claim_13 := by
  intro Q inst
  exact q_lean_imp_weaklyLean

def claim_14 : Prop :=
  ∀ (Q : Type) [Qnt Q], IntegralQ Q → WeakLean Q

theorem prove_claim_14 : claim_14 := by
  intro Q inst
  exact qIntWeak

def claim_15 : Prop :=
  ∀ (Q : Type) [Qnt Q], (∀ {X Y : Type} (r : QR Q X Y), QArrow r → QSymm r) ↔ WeakLean Q

theorem prove_claim_15 : claim_15 := by
  intro Q inst
  exact q_all_symmetric_iff_weaklyLean Q

def claim_16 : Prop :=
  ∀ (Q : Type) [Qnt Q], WeakLean Q → ∀ {X Y : Type} (r s : QR Q X Y),
    QArrow r → QArrow s → r ≤ s → r = s

theorem prove_claim_16 : claim_16 := by
  intro Q inst a X Y r s hr hs
  exact q_qMap_eq_of_le a hr hs

def claim_17 : Prop :=
  ∀ (Q : Type) [Qnt Q], (∀ {X Y : Type} (r : QR Q X Y), QArrow r → GraphQ r) ↔ IsLean Q

theorem prove_claim_17 : claim_17 := by
  intro Q inst
  exact q_all_graph_iff_lean Q

def claim_18 : Prop :=
  ∀ (Q : Type) [Qnt Q], IsLean Q →
    ∃ F : ∀ X Y : Type, (X → Y) ≃ QHom Q X Y,
      (∀ (X Y : Type) (f : X → Y), (F X Y f).rel = qg Q f) ∧
      (∀ X, F X X id = QHom.id Q X) ∧
      (∀ (X Y Z : Type) (g : Y → Z) (f : X → Y),
        F X Z (g ∘ f) = QHom.comp (F Y Z g) (F X Y f)) ∧
      (∀ X, (F X X).symm (QHom.id Q X) = id) ∧
      ∀ (X Y Z : Type) (g : QHom Q Y Z) (f : QHom Q X Y),
        (F X Z).symm (QHom.comp g f) = (F Y Z).symm g ∘ (F X Y).symm f

theorem prove_claim_18 : claim_18 := by
  intro Q inst h
  exact ⟨q_graphEquiv h,fun _ _ _ => rfl, q_graphEquiv_id h,
    fun _ _ _ g f => q_graphEquiv_comp h g f, q_graphEquiv_symm_id h,
    fun _ _ _ g f => q_graphEquiv_symm_comp h g f⟩

def claim_19 : Prop :=
  ∀ (Q : Type) [Qnt Q], IntegralQ Q →
    ((∀ {X Y : Type} (r : QR Q X Y), QArrow r → GraphQ r) ↔
      ∀ p q : Q, p ⊔ q = ⊤ → p * q = ⊥ → p = ⊤ ∨ q = ⊤)

theorem prove_claim_19 : claim_19 := by
  intro Q inst
  exact q_integral_all_graph_iff Q

abbrev qFrame (L : Type) [Order.Frame L] [Nontrivial L] : Qnt L where
  toCompleteLattice := inferInstance
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  mul_comm := inf_comm
  mul_one := inf_top_eq
  one_mul := top_inf_eq
  bot_lt_one := bot_lt_top
  mul_sSup := by
    intro a s
    change a ⊓ sSup s = sSup ((a ⊓ ·) '' s)
    rw [inf_sSup_eq]
    refine le_antisymm (iSup_le fun b => iSup_le fun h => le_sSup ⟨b,h,rfl⟩) ?_
    apply sSup_le
    rintro _ ⟨b,h,rfl⟩
    exact le_iSup_of_le b (le_iSup_of_le h le_rfl)

def claim_20 : Prop :=
  ∀ (L : Type) [Order.Frame L] [Nontrivial L],
    let : Qnt L := qFrame L
    DivisibleQ L ∧ IntegralQ L ∧ WeakLean L

theorem prove_claim_20 : claim_20 := by
  intro L frame nontriv
  let : Qnt L := qFrame L
  have a : IntegralQ L := rfl
  exact ⟨fun d q h => ⟨d,(inf_eq_left.mpr h).symm⟩,a,qIntWeak a⟩

def qsum {Q X X' Y Y' : Type} [Qnt Q] (f : QR Q X Y) (g : QR Q X' Y') :
    QR Q (X ⊕ X') (Y ⊕ Y')
  | .inl x, .inl y => f x y
  | .inr x, .inr y => g x y
  | _, _ => ⊥

theorem qsum_comp {Q X X' Y Y' Z Z' : Type} [Qnt Q]
    (f : QR Q X Y) (g : QR Q X' Y') (u : QR Q Y Z) (v : QR Q Y' Z') :
    qc (qsum u v) (qsum f g) = qsum (qc u f) (qc v g) := by
  funext x z
  cases x <;> cases z <;>
    simp only [qc,iSup_sum,qsum,q_bot_mul,q_mul_bot,iSup_bot,sup_bot_eq,bot_sup_eq]

def claim_21 : Prop :=
  ∀ (Q X X' Y Y' Z Z' : Type) [Qnt Q]
    (f : QR Q X Y) (g : QR Q X' Y') (u : QR Q Y Z) (v : QR Q Y' Z'),
    qc (qsum u v) (qsum f g) = qsum (qc u f) (qc v g)

theorem prove_claim_21 : claim_21 := by
  intro Q X X' Y Y' Z Z' inst
  exact qsum_comp

def claim_22 : Prop :=
  ∀ (Q X : Type) [Qnt Q] (f g : QR Q X X) (x z : X),
    qc g f x z = ⨆ y, g y z * g x y

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  let := qFrame Prop
  let r := qId Prop Unit
  have e : qc r (fun _ _ => ⊥) () () = qc r r () () :=
    h Prop Unit (fun _ _ => ⊥) r () ()
  rw [show qc r r = r from q_comp_id_left r, show r () () = 1 from q_id_self ()] at e
  have d : qc r (fun _ _ => ⊥) () () = ⊥ := by
    exact congrFun (congrFun (q_comp_id_left (fun _ _ : Unit => (⊥ : Prop))) ()) ()
  exact q_bot_ne_one (d.symm.trans e)

def claim_23 : Prop :=
  ∀ (Q X Y Z W : Type) [Qnt Q] (f : QR Q X Y) (g : QR Q Y Z) (t : QR Q W W),
    qsum (qc g f) t = qc (qsum g t) (qsum f t)

theorem refute_claim_23 : ¬ claim_23 := by
  intro h
  let := qFrame Prop
  let e := qId Prop Unit
  let t := qg Prop Bool.not
  have a := h Prop Unit Unit Unit Bool e e t
  rw [qsum_comp] at a
  have b : t true false = qc t t true false := congrFun (congrFun a (.inr true)) (.inr false)
  have b' : t true false = 1 := q_graph_self Bool.not true
  have c : qc t t true false = ⊥ := by
    dsimp only [t]
    rw [q_pre]
    exact q_graph_of_ne Bool.not (by decide)
  exact q_one_ne_bot (b'.symm.trans (b.trans c))

theorem qRow {Q X Y : Type} [Qnt Q] (r : QR Q X Y) :
    QArrow r ↔ ∀ x, QArrow (fun (_ : Unit) y => r x y) := by
  constructor
  · intro hr x
    exact (prove_claim_8 Q Unit X Y r (fun _ => x) hr).1
  · intro h
    apply (q_isQMap_iff_id_le_star_comp r).mpr
    intro x z
    by_cases e : x = z
    · subst z
      rw [q_id_self]
      exact (q_qMap_diag_iSup (h x) ()).ge
    · rw [q_id_of_ne e]
      exact bot_le

def claim_24 : Prop :=
  ∀ (Q I : Type) [Qnt Q] (X : I → Type),
    (∀ i, QArrow (qg Q (Sigma.mk i : X i → Sigma X))) ∧
    ∀ (Y : Type) (f : ∀ i, QR Q (X i) Y), (∀ i, QArrow (f i)) →
      ∃! h : QR Q (Sigma X) Y, QArrow h ∧
        ∀ i, qc h (qg Q (Sigma.mk i : X i → Sigma X)) = f i

theorem prove_claim_24 : claim_24 := by
  intro Q I inst X
  refine ⟨fun _ => q_graph_isQMap _,?_⟩
  intro Y f a
  let h : QR Q (Sigma X) Y := fun x => f x.1 x.2
  refine ⟨h,⟨(qRow _).mpr (fun x => (qRow _).mp (a x.1) x.2),?_⟩,?_⟩
  · intro i
    funext x y
    exact q_pre h (Sigma.mk i) x y
  · rintro g ⟨-,hg⟩
    funext x y
    obtain ⟨i,x⟩ := x
    exact (q_pre g (Sigma.mk i) x y).symm.trans (congrFun (congrFun (hg i) x) y)

theorem qsum_mono {Q X X' Y Y' : Type} [Qnt Q]
    {f f' : QR Q X Y} {g g' : QR Q X' Y'} (a : f ≤ f') (b : g ≤ g') :
    qsum f g ≤ qsum f' g' := by
  rintro (x|x) (y|y)
  · exact a x y
  · exact le_rfl
  · exact le_rfl
  · exact b x y

theorem qsum_id (Q X Y : Type) [Qnt Q] :
    qsum (qId Q X) (qId Q Y) = qId Q (X ⊕ Y) := by
  classical
  funext x y
  cases x <;> cases y <;> simp [qsum,qId]

def claim_25 : Prop :=
  ∀ (Q X X' Y Y' : Type) [Qnt Q] (f : QR Q X Y) (g : QR Q X' Y'),
    QArrow f → QArrow g → QArrow (qsum f g) ∧ qs (qsum f g) = qsum (qs f) (qs g)

theorem prove_claim_25 : claim_25 := by
  intro Q X X' Y Y' inst f g a b
  have h : qId Q (X ⊕ X') ≤ qc (qsum (qs f) (qs g)) (qsum f g) := by
    rw [qsum_comp, ← qsum_id]
    exact qsum_mono ((q_isQMap_iff_id_le_star_comp f).mp a)
      ((q_isQMap_iff_id_le_star_comp g).mp b)
  have k : qc (qsum f g) (qsum (qs f) (qs g)) ≤ qId Q (Y ⊕ Y') := by
    rw [qsum_comp, ← qsum_id]
    exact qsum_mono (q_comp_star_le_id _) (q_comp_star_le_id _)
  exact ⟨⟨_,h,k⟩,(q_rightAdjoint_eq_star h k).symm⟩

abbrev QPoint (Q X : Type) := QR Q Unit X

noncomputable def qTau (Q X : Type) [Qnt Q] : QPoint Q (Option X) :=
  qg Q (fun _ : Unit => (none : Option X))

noncomputable def qEta (Q X : Type) [Qnt Q] : QR Q X (Option X) :=
  qg Q some

def qCase {Q X Y : Type} (r : QR Q X Y) (p : QPoint Q Y) : QR Q (Option X) Y
  | some x => r x
  | none => p ()

noncomputable def qEps {Q X : Type} [Qnt Q] (p : QPoint Q X) : QR Q (Option X) X :=
  qCase (qId Q X) p

noncomputable def qK {Q X Y : Type} [Qnt Q] (f : QR Q X (Option Y)) :
    QR Q (Option X) (Option Y) := qCase f (qTau Q Y)

noncomputable def qIncl {Q X Y : Type} [Qnt Q] (f : QR Q X Y) : QR Q X (Option Y) :=
  qc (qEta Q Y) f

noncomputable def qT {Q X Y : Type} [Qnt Q] (f : QR Q X Y) : QR Q (Option X) (Option Y) :=
  qK (qIncl f)

noncomputable def qM (Q X : Type) [Qnt Q] : QR Q (Option (Option X)) (Option X) :=
  qEps (qTau Q X)

theorem q_tau (Q X : Type) [Qnt Q] : QArrow (qTau Q X) := q_graph_isQMap _

theorem q_eta (Q X : Type) [Qnt Q] : QArrow (qEta Q X) := q_graph_isQMap _

theorem qCaseMap {Q X Y : Type} [Qnt Q] {r : QR Q X Y} {p : QPoint Q Y}
    (hr : QArrow r) (hp : QArrow p) : QArrow (qCase r p) := by
  apply (qRow _).mpr
  rintro (_|x)
  · exact (qRow _).mp hp ()
  · exact (qRow _).mp hr x

theorem qKmap {Q X Y : Type} [Qnt Q] {f : QR Q X (Option Y)} (hf : QArrow f) :
    QArrow (qK f) := qCaseMap hf (q_tau Q Y)

theorem qTmap {Q X Y : Type} [Qnt Q] {f : QR Q X Y} (hf : QArrow f) :
    QArrow (qT f) := qKmap (q_isQMap_comp (q_eta Q Y) hf)

theorem qByParts {Q X Y : Type} [Qnt Q] {r s : QR Q (Option X) Y}
    (a : qc r (qEta Q X) = qc s (qEta Q X)) (b : qc r (qTau Q X) = qc s (qTau Q X)) :
    r = s := by
  funext x y
  cases x with
  | none =>
    have h := congrFun (congrFun b ()) y
    unfold qTau at h
    rwa [q_pre,q_pre] at h
  | some x =>
    have h := congrFun (congrFun a x) y
    unfold qEta at h
    rwa [q_pre,q_pre] at h

theorem qCase_eta {Q X Y : Type} [Qnt Q] (f : QR Q X Y) (p : QPoint Q Y) :
    qc (qCase f p) (qEta Q X) = f := by
  funext x y
  exact q_pre (qCase f p) some x y

theorem qCase_tau {Q X Y : Type} [Qnt Q] (f : QR Q X Y) (p : QPoint Q Y) :
    qc (qCase f p) (qTau Q X) = p := by
  funext x y
  exact q_pre (qCase f p) (fun _ => none) x y

theorem qT_eta {Q X Y : Type} [Qnt Q] (f : QR Q X Y) :
    qc (qT f) (qEta Q X) = qc (qEta Q Y) f := qCase_eta _ _

theorem qT_tau {Q X Y : Type} [Qnt Q] (f : QR Q X Y) :
    qc (qT f) (qTau Q X) = qTau Q Y := qCase_tau _ _

theorem qKe {Q X Y : Type} [Qnt Q] (f : QR Q X (Option Y)) :
    qc (qK f) (qEta Q X) = f := qCase_eta _ _

theorem qKt {Q X Y : Type} [Qnt Q] (f : QR Q X (Option Y)) :
    qc (qK f) (qTau Q X) = qTau Q Y := qCase_tau _ _

theorem qEp_eta {Q X : Type} [Qnt Q] (p : QPoint Q X) :
    qc (qEps p) (qEta Q X) = qId Q X := qCase_eta _ _

theorem qEp_tau {Q X : Type} [Qnt Q] (p : QPoint Q X) :
    qc (qEps p) (qTau Q X) = p := qCase_tau _ _

theorem q_Kleisli {Q X Y : Type} [Qnt Q] (f : QR Q X (Option Y)) :
    qc (qM Q Y) (qT f) = qK f := by
  apply qByParts
  · rw [← q_comp_assoc,qT_eta,q_comp_assoc,qKe]
    unfold qM
    rw [qEp_eta,q_comp_id_left]
  · rw [← q_comp_assoc,qT_tau,qKt]
    exact qEp_tau _

def claim_26 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] (f : QR Q X Y) (g : QR Q Y Z), QArrow f →
    QArrow (qT f) ∧ qc (qT f) (qTau Q X) = qTau Q Y ∧
    qT (qId Q X) = qId Q (Option X) ∧ qT (qc g f) = qc (qT g) (qT f) ∧
    (∀ x y, qT f (some x) (some y) = f x y) ∧ (∀ x, qT f (some x) none = ⊥) ∧
    (∀ y, qT f none (some y) = ⊥) ∧ qT f none none = 1

theorem prove_claim_26 : claim_26 := by
  intro Q X Y Z inst f g hf
  refine ⟨qTmap hf,qT_tau f,?_,?_,?_,?_,?_,?_⟩
  · apply qByParts
    · rw [qT_eta,q_comp_id_right,q_comp_id_left]
    · rw [qT_tau,q_comp_id_left]
  · apply qByParts
    · rw [qT_eta,← q_comp_assoc,qT_eta,q_comp_assoc (qT g),qT_eta,q_comp_assoc]
    · rw [qT_tau,← q_comp_assoc,qT_tau,qT_tau]
  · exact q_push f some (Option.some_injective Y)
  · exact fun x => q_miss f some x none (fun _ => by simp)
  · exact fun y => q_graph_of_ne (fun _ : Unit => (none : Option Y)) (x := ()) (y := some y) (by simp)
  · exact q_graph_self (fun _ : Unit => (none : Option Y)) ()

theorem qCase_uniq {Q X Y : Type} [Qnt Q] (r : QR Q (Option X) Y) (p : QPoint Q Y)
    (a : qc r (qTau Q X) = p) : qCase (qc r (qEta Q X)) p = r := by
  apply qByParts
  · rw [qCase_eta]
  · rw [qCase_tau,a]

theorem qCase_left {Q X Y Z : Type} [Qnt Q] (r : QR Q X Y) (p : QPoint Q Y)
    (g : QR Q Y Z) : qc g (qCase r p) = qCase (qc g r) (qc g p) := by
  apply qByParts
  · rw [← q_comp_assoc,qCase_eta,qCase_eta]
  · rw [← q_comp_assoc,qCase_tau,qCase_tau]

theorem qCase_right {Q X Y Z : Type} [Qnt Q] (r : QR Q Y Z) (p : QPoint Q Z)
    (f : QR Q X Y) : qc (qCase r p) (qT f) = qCase (qc r f) p := by
  apply qByParts
  · rw [← q_comp_assoc,qT_eta,q_comp_assoc,qCase_eta,qCase_eta]
  · rw [← q_comp_assoc,qT_tau,qCase_tau,qCase_tau]

def claim_27 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (p : QPoint Q Y), QArrow p →
    ∃ F : {f : QR Q X Y // QArrow f} ≃
          {g : QR Q (Option X) Y // QArrow g ∧ qc g (qTau Q X) = p},
    (∀ f, (F f).val = qCase f.val p) ∧ (∀ g, (F.symm g).val = qc g.val (qEta Q X)) ∧
    (∀ (W : Type) (u : QR Q W X) (f : QR Q X Y),
      qc (qCase f p) (qT u) = qCase (qc f u) p) ∧
    ∀ (Z : Type) (q : QPoint Q Z) (v : QR Q Y Z), qc v p = q →
      ∀ f : QR Q X Y, qc v (qCase f p) = qCase (qc v f) q

theorem prove_claim_27 : claim_27 := by
  intro Q X Y inst p hp
  let F : {f : QR Q X Y // QArrow f} ≃
          {g : QR Q (Option X) Y // QArrow g ∧ qc g (qTau Q X) = p} :=
    { toFun := fun f => ⟨qCase f.val p, qCaseMap f.property hp, qCase_tau _ _⟩
      invFun := fun g => ⟨qc g.val (qEta Q X), q_isQMap_comp g.property.1 (q_eta Q X)⟩
      left_inv := fun f => Subtype.ext (qCase_eta f.val p)
      right_inv := fun g => Subtype.ext (qCase_uniq g.val p g.property.2) }
  refine ⟨F,fun _ => rfl,fun _ => rfl,fun _ u f => qCase_right f p u,?_⟩
  rintro Z q v rfl f
  exact qCase_left f p v

def claim_28 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (p : QPoint Q X) (q : QPoint Q Y) (f : QR Q X Y), QArrow p →
    QArrow (qEta Q X) ∧ QArrow (qEps p) ∧ qc (qEps p) (qTau Q X) = p ∧
    qc (qEps p) (qEta Q X) = qId Q X ∧ qc (qM Q X) (qT (qEta Q X)) = qId Q (Option X) ∧
    qc (qT f) (qEta Q X) = qc (qEta Q Y) f ∧
    (qc f p = q → qc f (qEps p) = qc (qEps q) (qT f))

theorem prove_claim_28 : claim_28 := by
  intro Q X Y inst p q f hp
  refine ⟨q_eta Q X,qCaseMap (q_isQMap_id Q X) hp,qEp_tau p,qEp_eta p,?_,qT_eta f,?_⟩
  · rw [q_Kleisli]
    apply qByParts
    · rw [qKe,q_comp_id_left]
    · rw [qKt,q_comp_id_left]
  · intro a
    unfold qEps
    rw [qCase_left,qCase_right,a,q_comp_id_left,q_comp_id_right]

def claim_29 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (f : QR Q X Y),
    QArrow (qM Q X) ∧ qM Q X = qg Q (Option.join : Option (Option X) → Option X) ∧
    qc (qM Q X) (qEta Q (Option X)) = qId Q (Option X) ∧
    qc (qM Q X) (qT (qEta Q X)) = qId Q (Option X) ∧
    qc (qM Q X) (qT (qM Q X)) = qc (qM Q X) (qM Q (Option X)) ∧
    qc (qT f) (qM Q X) = qc (qM Q Y) (qT (qT f))

theorem prove_claim_29 : claim_29 := by
  intro Q X Y inst f
  refine ⟨qCaseMap (q_isQMap_id _ _) (q_tau _ _),?_,qEp_eta _,?_,?_,?_⟩
  · funext x y
    cases x <;> rfl
  · rw [q_Kleisli]
    apply qByParts
    · rw [qKe,q_comp_id_left]
    · rw [qKt,q_comp_id_left]
  · unfold qM qEps
    rw [qCase_right,q_comp_id_left,qCase_left,q_comp_id_right,qCase_tau]
  · unfold qM qEps
    rw [qCase_left,qCase_right,q_comp_id_left,q_comp_id_right,qT_tau]

def QAlg {Q X : Type} [Qnt Q] (a : QR Q (Option X) X) : Prop :=
  QArrow a ∧ qc a (qEta Q X) = qId Q X ∧ qc a (qT a) = qc a (qM Q X)

theorem epiAlg {Q X : Type} [Qnt Q] {p : QPoint Q X} (hp : QArrow p) :
    QAlg (qEps p) := by
  refine ⟨qCaseMap (q_isQMap_id _ _) hp,qEp_eta p,?_⟩
  unfold qM qEps
  rw [qCase_right,q_comp_id_left,qCase_left,q_comp_id_right,qCase_tau]

theorem determined {Q X : Type} [Qnt Q] (a : QR Q (Option X) X)
    (e : qc a (qEta Q X) = qId Q X) : qEps (qc a (qTau Q X)) = a := by
  unfold qEps
  rw [← e]
  exact qCase_uniq _ _ rfl

def claim_30 : Prop :=
  ∀ (Q X : Type) [Qnt Q], (∀ a : QR Q (Option X) X, QAlg a ↔ QArrow a ∧
    qc a (qEta Q X) = qId Q X) ∧
    ∃ E : {p : QPoint Q X // QArrow p} ≃ {a : QR Q (Option X) X // QAlg a},
      (∀ p, (E p).val = qEps p.val) ∧ (∀ a, (E.symm a).val = qc a.val (qTau Q X))

theorem prove_claim_30 : claim_30 := by
  intro Q X inst
  constructor
  · intro a
    refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
    rintro ⟨h,k⟩
    have t := epiAlg (q_isQMap_comp h (q_tau Q X))
    rwa [determined a k] at t
  · let E : {p : QPoint Q X // QArrow p} ≃ {a : QR Q (Option X) X // QAlg a} :=
      { toFun := fun p => ⟨qEps p.val,epiAlg p.property⟩
        invFun := fun a => ⟨qc a.val (qTau Q X),q_isQMap_comp a.property.1 (q_tau Q X)⟩
        left_inv := fun p => Subtype.ext (qEp_tau p.val)
        right_inv := fun a => Subtype.ext (determined _ a.property.2.1) }
    exact ⟨E,fun _ => rfl,fun _ => rfl⟩

def claim_31 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (a : QR Q (Option X) X) (b : QR Q (Option Y) Y) (f : QR Q X Y),
    QAlg a → QAlg b →
    (qc f a = qc b (qT f) ↔ qc f (qc a (qTau Q X)) = qc b (qTau Q Y))

theorem prove_claim_31 : claim_31 := by
  intro Q X Y inst a b f ha hb
  constructor
  · intro e
    rw [q_comp_assoc,e,← q_comp_assoc,qT_tau]
  · intro e
    apply qByParts
    · rw [← q_comp_assoc,ha.2.1,q_comp_id_right,← q_comp_assoc,qT_eta,q_comp_assoc,
        hb.2.1,q_comp_id_left]
    · rw [← q_comp_assoc,← q_comp_assoc,qT_tau,e]

noncomputable def qDia {Q X Y Z : Type} [Qnt Q] (g : QR Q Y (Option Z))
    (f : QR Q X (Option Y)) : QR Q X (Option Z) := qc (qK g) f

theorem qKdia {Q X Y Z : Type} [Qnt Q] (g : QR Q Y (Option Z)) (f : QR Q X (Option Y)) :
    qK (qDia g f) = qc (qK g) (qK f) := by
  apply qByParts
  · rw [qKe,← q_comp_assoc,qKe]
    rfl
  · rw [qKt,← q_comp_assoc,qKt,qKt]

theorem qKid (Q X : Type) [Qnt Q] : qK (qEta Q X) = qId Q (Option X) := by
  apply qByParts
  · rw [qKe,q_comp_id_left]
  · rw [qKt,q_comp_id_left]

def claim_32 : Prop :=
  ∀ (Q X Y Z W : Type) [Qnt Q] (f : QR Q X (Option Y))
    (g : QR Q Y (Option Z)) (h : QR Q Z (Option W)),
    qDia g f = qc (qM Q Z) (qc (qT g) f) ∧
    (QArrow f → QArrow g → QArrow (qDia g f)) ∧
    qDia f (qEta Q X) = f ∧ qDia (qEta Q Y) f = f ∧
    qDia h (qDia g f) = qDia (qDia h g) f

theorem prove_claim_32 : claim_32 := by
  intro Q X Y Z W inst f g h
  refine ⟨?_,fun a b => q_isQMap_comp (qKmap b) a,qKe _,?_,?_⟩
  · rw [q_comp_assoc,q_Kleisli]
    rfl
  · unfold qDia
    rw [qKid,q_comp_id_left]
  · change qc (qK h) (qc (qK g) f) = qc (qK (qDia h g)) f
    rw [q_comp_assoc,qKdia]

def claim_33 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] (f : QR Q X (Option Y)) (g : QR Q Y (Option Z)) (x : X),
    (∀ z, qDia g f x (some z) = ⨆ y, g y (some z) * f x (some y)) ∧
    qDia g f x none = (⨆ y, g y none * f x (some y)) ⊔ f x none

theorem prove_claim_33 : claim_33 := by
  intro Q X Y Z inst f g x
  constructor
  · intro z
    have a : qK g none (some z) = ⊥ :=
      q_graph_of_ne (fun _ : Unit => (none : Option Z)) (x := ()) (y := some z) (by simp)
    unfold qDia qc
    rw [iSup_option,a,q_bot_mul,bot_sup_eq]
    rfl
  · have a : qK g none none = 1 := q_graph_self (fun _ : Unit => (none : Option Z)) ()
    unfold qDia qc
    rw [iSup_option,a,one_mul,sup_comm]
    rfl

def claim_34 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (f : QR Q X (Option Y)), QArrow f →
    (∀ x, qs f none x = ⨅ z, qi (f x z) (qId Q (Option Y) none z)) ∧
    (∀ x, (qs f none x * f x none) ⊔ (⨆ y, qs f (some y) x * f x (some y)) = 1) ∧
    (∀ y z, (⨆ x, f x (some z) * qs f (some y) x) ≤ qId Q Y y z) ∧
    (∀ x y, f x none * qs f (some y) x = ⊥)

theorem prove_claim_34 : claim_34 := by
  intro Q X Y inst f h
  refine ⟨fun _ => rfl,?_,?_,fun x y => q_qMap_offDiag_mul_eq_bot f x (by simp)⟩
  · intro x
    have a := q_qMap_diag_iSup h x
    rw [iSup_option] at a
    exact a
  · intro y z
    have a := q_comp_star_le_id f (some y) (some z)
    have e : qId Q (Option Y) (some y) (some z) = qId Q Y y z := by
      by_cases h : y = z
      · subst z; rw [q_id_self,q_id_self]
      · rw [q_id_of_ne h,q_id_of_ne (fun t => h (Option.some.inj t))]
    rw [e] at a
    exact a

def claim_35 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] (f g : QR Q X Y) (r : QR Q Y Z),
    (QArrow f → QArrow (qIncl f)) ∧
    (qIncl f = qIncl g → f = g) ∧
    qIncl (qId Q X) = qEta Q X ∧ qIncl (qc r f) = qDia (qIncl r) (qIncl f)

theorem prove_claim_35 : claim_35 := by
  intro Q X Y Z inst f g r
  refine ⟨fun h => q_isQMap_comp (q_eta _ _) h,?_,q_comp_id_right _,?_⟩
  · intro h
    funext x y
    exact (q_push f some (Option.some_injective _) x y).symm.trans
      ((congrFun (congrFun h x) (some y)).trans (q_push g some (Option.some_injective _) x y))
  · change qc (qEta Q Z) (qc r f) = qc (qK (qIncl r)) (qc (qEta Q Y) f)
    rw [q_comp_assoc,q_comp_assoc,qKe]
    rfl

def claim_36 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (f : QR Q X (Option Y)), QArrow f →
    ∃ g : QR Q X Y, QArrow g ∧ qIncl g = f

theorem refute_claim_36 : ¬ claim_36 := by
  intro h
  let := qFrame Prop
  obtain ⟨g,_,e⟩ := h Prop Unit Empty (qTau Prop Empty) (q_tau _ _)
  have a : qIncl g () none = ⊥ := q_miss g some () none (fun _ => by simp)
  have b : qTau Prop Empty () none = 1 := q_graph_self (fun _ : Unit => (none : Option Empty)) ()
  rw [e,b] at a
  exact q_one_ne_bot a

def claim_37 : Prop :=
  ∀ (Q : Type) [Qnt Q],
    (∀ {X Y : Type} (f : QR Q X (Option Y)), QArrow f → GraphQ f) ↔ IsLean Q

theorem prove_claim_37 : claim_37 := by
  intro Q inst
  constructor
  · intro a
    apply (q_all_graph_iff_lean Q).mp
    intro X Y r hr
    obtain ⟨g, hg⟩ := a (qIncl r) (q_isQMap_comp (q_eta _ _) hr)
    have ex (x : X) : ∃ y, g x = some y := by
      cases e : g x with
      | some y => exact ⟨y,rfl⟩
      | none =>
        have b : qIncl r x none = ⊥ := q_miss r some x none (fun _ => by simp)
        rw [hg,← e,q_graph_self] at b
        exact (q_one_ne_bot b).elim
    choose f hf using ex
    refine ⟨f,?_⟩
    have ee : g = some ∘ f := funext hf
    rw [ee,show qg Q (some ∘ f) = qIncl (qg Q f) from q_graph_comp (Q := Q) some f] at hg
    exact (prove_claim_35 Q X Y Y r (qg Q f) (qId Q Y)).2.1 hg
  · intro h X Y r hr
    exact q_isGraph_of_lean h hr

theorem Kgraph {Q X Y : Type} [Qnt Q] (f : X → Option Y) :
    qK (qg Q f) = qg Q (fun x => x.bind f) := by
  funext x y
  cases x <;> rfl

def claim_38 : Prop :=
  ∀ (Q : Type) [Qnt Q], IsLean Q →
    ∃ F : ∀ X Y : Type, (X → Option Y) ≃ QHom Q X (Option Y),
      (∀ (X Y : Type) (f : X → Option Y), (F X Y f).rel = qg Q f) ∧
      (∀ X, (F X X some).rel = qEta Q X) ∧
      ∀ (X Y Z : Type) (f : X → Option Y) (g : Y → Option Z),
        (F X Z (fun x => (f x).bind g)).rel = qDia (F Y Z g).rel (F X Y f).rel

theorem prove_claim_38 : claim_38 := by
  intro Q inst h
  refine ⟨fun X Y => q_graphEquiv h X (Option Y),fun _ _ _ => rfl,fun _ => rfl,?_⟩
  intro X Y Z f g
  change qg Q (fun x => (f x).bind g) = qc (qK (qg Q g)) (qg Q f)
  rw [Kgraph]
  exact q_graph_comp (Q := Q) (fun y : Option Y => y.bind g) f

noncomputable def printedK {Q X Y : Type} [Qnt Q] (f : QR Q X (Option Y)) :
    QR Q (Option X) (Option Y)
  | some x, some y => f x (some y)
  | none, none => 1
  | _, _ => ⊥

def claim_39 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (f : QR Q X (Option Y)), QArrow f → QArrow (printedK f)

theorem refute_claim_39 : ¬ claim_39 := by
  intro h
  let := qFrame Prop
  let r := printedK (qTau Prop Empty)
  have a : QArrow r := h Prop Unit Empty _ (q_tau _ _)
  have b := q_qMap_diag_iSup a (some ())
  apply q_not_one_le_bot (Q := Prop)
  refine b.ge.trans (iSup_le fun z => ?_)
  cases z with
  | none =>
    change qs r none (some ()) * (⊥ : Prop) ≤ ⊥
    exact (q_mul_bot _).le
  | some x => exact x.elim

def claim_40 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] (f : QR Q X (Option Y)) (g : QR Q Y (Option Z)),
    (QArrow f → QArrow (qK f)) ∧ qK f = qc (qM Q Y) (qT f) ∧
    (∀ x y, qK f (some x) y = f x y) ∧ qc (qK f) (qTau Q X) = qTau Q Y ∧
    qK (qEta Q X) = qId Q (Option X) ∧ qK (qDia g f) = qc (qK g) (qK f) ∧
    Function.Bijective (fun a : {s : QR Q X (Option Y) // QArrow s} =>
      (⟨qK a.val,qKmap a.property,qKt a.val⟩ :
        {t : QR Q (Option X) (Option Y) // QArrow t ∧ qc t (qTau Q X) = qTau Q Y}))

theorem prove_claim_40 : claim_40 := by
  intro Q X Y Z inst f g
  refine ⟨qKmap,(q_Kleisli f).symm,fun _ _ => rfl,qKt f,qKid Q X,qKdia g f,?_,?_⟩
  · intro a b e
    have p : qK a.val = qK b.val := congrArg Subtype.val e
    exact Subtype.ext ((qKe a.val).symm.trans
      ((congrArg (fun r => qc r (qEta Q X)) p).trans (qKe b.val)))
  · rintro ⟨t,h,e⟩
    exact ⟨⟨qc t (qEta Q X),q_isQMap_comp h (q_eta _ _)⟩,Subtype.ext (qCase_uniq t _ e)⟩

def claim_41 : Prop :=
  ∀ X : Type, Nonempty X → Nonempty (Group X)

theorem prove_claim_41 : claim_41 := by
  intro X h
  classical
  by_cases hn : Infinite X
  · have a : Cardinal.mk (FreeGroup X) = Cardinal.mk X :=
      (Cardinal.mk_freeGroup X).trans (max_eq_left (Cardinal.aleph0_le_mk X))
    obtain ⟨e⟩ := Cardinal.eq.mp a
    exact ⟨e.symm.group⟩
  · have ht : Finite X := not_infinite_iff_finite.mp hn
    let := Fintype.ofFinite X
    have z : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
    let e : X ≃ Multiplicative (Fin (Fintype.card X)) :=
      (Fintype.equivFin X).trans Multiplicative.ofAdd
    exact ⟨e.group⟩

theorem qPointNonempty {Q X : Type} [Qnt Q] {p : QPoint Q X} (h : QArrow p) : Nonempty X := by
  by_contra b
  apply q_not_one_le_bot (Q := Q)
  exact (q_qMap_diag_iSup h ()).ge.trans (iSup_le fun x => (b ⟨x⟩).elim)

abbrev Punct (X : Type) [Group X] := {x : X // x ≠ 1}

noncomputable def inclP {X : Type} [Group X] : Option (Punct X) ≃ X := by
  classical
  exact Equiv.optionSubtypeNe 1

noncomputable def forwardP {Q X : Type} [Qnt Q] [Group X] (p : QPoint Q X) :
    QR Q (Option (Punct X)) X := fun t x => p () (x * inclP t)

noncomputable def backP {Q X : Type} [Qnt Q] [Group X] (p : QPoint Q X) :
    QR Q X (Option (Punct X)) := fun x t => qs p (x * inclP t) ()

theorem forwardP_tau {Q X : Type} [Qnt Q] [Group X] (p : QPoint Q X) :
    qc (forwardP p) (qTau Q (Punct X)) = p := by
  funext u x
  unfold qTau
  rw [q_pre]
  change p () (x * 1) = p u x
  rw [mul_one]

theorem qdiagP {Q X Y : Type} [Qnt Q] {p : QPoint Q X} (h : QArrow p)
    (f : Y → X) (hf : Function.Surjective f) :
    (⨆ i, qs p (f i) () * p () (f i)) = 1 :=
  (hf.iSup_comp (fun j => qs p j () * p () j)).trans (q_qMap_diag_iSup h ())

theorem inverseP {Q X : Type} [Qnt Q] [Group X] {p : QPoint Q X} (h : QArrow p) :
    qc (forwardP p) (backP p) = qId Q X ∧
    qc (backP p) (forwardP p) = qId Q (Option (Punct X)) := by
  constructor
  · funext x y
    by_cases e : x = y
    · subst y
      rw [q_id_self]
      let f := fun a : Option (Punct X) => x * inclP a
      have hf : Function.Surjective f :=
        fun t => ⟨inclP.symm (x⁻¹ * t),by simp [f]⟩
      exact (iSup_congr (fun a => mul_comm (p () (f a)) (qs p (f a) ()))).trans (qdiagP h f hf)
    · rw [q_id_of_ne e]
      apply le_bot_iff.mp
      exact iSup_le fun i => (q_qMap_offDiag_mul_eq_bot p ()
        (show x * inclP i ≠ y * inclP i from fun k => e (mul_right_cancel k))).le
  · funext a b
    by_cases e : a = b
    · subst b
      rw [q_id_self]
      exact qdiagP h (fun t => t * inclP a) (fun x => ⟨x * (inclP a)⁻¹,by simp⟩)
    · rw [q_id_of_ne e]
      apply le_bot_iff.mp
      refine iSup_le fun x => ?_
      change qs p (x * inclP b) () * p () (x * inclP a) ≤ ⊥
      rw [mul_comm]
      exact (q_qMap_offDiag_mul_eq_bot p ()
        (show x * inclP b ≠ x * inclP a from fun k => e (inclP.injective (mul_left_cancel k)).symm)).le

def claim_42 : Prop :=
  ∀ (Q X : Type) [Qnt Q] [Group X] (p : QPoint Q X), QArrow p →
    (∀ x, forwardP p none x = p () x ∧ backP p x none = qs p x ()) ∧
    (∀ (a : Punct X) (x : X), forwardP p (some a) x = p () (x * a.val) ∧
      backP p x (some a) = qs p (x * a.val) ()) ∧
    qc (forwardP p) (backP p) = qId Q X ∧ qc (backP p) (forwardP p) = qId Q (Option (Punct X))

theorem prove_claim_42 : claim_42 := by
  intro Q X _ _ p hp
  refine ⟨?_,fun _ _ => ⟨rfl,rfl⟩,inverseP hp⟩
  intro x
  change p () (x * 1) = p () x ∧ qs p (x * 1) () = qs p x ()
  rw [mul_one]
  exact ⟨rfl,rfl⟩

def claim_43 : Prop :=
  ∀ (Q X : Type) [Qnt Q] (p : QPoint Q X), QArrow p →
    Nonempty X ∧ ∃ (Y : Type) (f : QR Q (Option Y) X) (g : QR Q X (Option Y)),
      QArrow f ∧ QArrow g ∧ qc f g = qId Q X ∧ qc g f = qId Q (Option Y) ∧
      qc f (qTau Q Y) = p ∧ qc g p = qTau Q Y

theorem prove_claim_43 : claim_43 := by
  intro Q X inst p h
  have a := qPointNonempty h
  obtain ⟨b⟩ := prove_claim_41 X a
  obtain ⟨l,r⟩ := inverseP h
  refine ⟨a,Punct X,forwardP p,backP p,⟨_,r.ge,l.le⟩,⟨_,l.ge,r.le⟩,l,r,forwardP_tau p,?_⟩
  calc
    qc (backP p) p = qc (backP p) (qc (forwardP p) (qTau Q (Punct X))) :=
      congrArg (qc (backP p)) (forwardP_tau p).symm
    _ = _ := by rw [q_comp_assoc,r,q_comp_id_left]

open CategoryTheory

structure QBase (Q : Type) where
  obj : Type

structure QKleisli (Q : Type) where
  obj : Type

noncomputable instance qBaseCat {Q : Type} [Qnt Q] : Category (QBase Q) where
  Hom X Y := { f : QR Q X.obj Y.obj // QArrow f }
  id X := ⟨qId Q X.obj,q_isQMap_id Q X.obj⟩
  comp f g := ⟨qc g.val f.val,q_isQMap_comp g.property f.property⟩
  id_comp f := Subtype.ext (q_comp_id_right f.val)
  comp_id f := Subtype.ext (q_comp_id_left f.val)
  assoc f g h := Subtype.ext (q_comp_assoc h.val g.val f.val)

noncomputable instance qKleisliCat {Q : Type} [Qnt Q] : Category (QKleisli Q) where
  Hom X Y := { f : QR Q X.obj (Option Y.obj) // QArrow f }
  id X := ⟨qEta Q X.obj,q_eta Q X.obj⟩
  comp f g := ⟨qDia g.val f.val,q_isQMap_comp (qKmap g.property) f.property⟩
  id_comp f := Subtype.ext (qKe _)
  comp_id f := Subtype.ext (by change qc (qK (qEta Q _)) _ = _; rw [qKid,q_comp_id_left])
  assoc f g h := Subtype.ext (by
    change qc (qK h.val) (qc (qK g.val) f.val) = qc (qK (qDia h.val g.val)) f.val
    rw [q_comp_assoc,qKdia])

noncomputable def enterQ (Q : Type) [Qnt Q] : QBase Q ⥤ QKleisli Q where
  obj X := ⟨X.obj⟩
  map {_ Y} f := ⟨qIncl f.val,q_isQMap_comp (q_eta Q Y.obj) f.property⟩
  map_id _ := Subtype.ext (q_comp_id_right _)
  map_comp {X Y Z} f g :=
    Subtype.ext (prove_claim_35 Q X.obj Y.obj Z.obj f.val f.val g.val).2.2.2

noncomputable def returnQ (Q : Type) [Qnt Q] : QKleisli Q ⥤ QBase Q where
  obj X := ⟨Option X.obj⟩
  map f := ⟨qK f.val,qKmap f.property⟩
  map_id X := Subtype.ext (qKid Q X.obj)
  map_comp f g := Subtype.ext (qKdia g.val f.val)

noncomputable def qAdj (Q : Type) [Qnt Q] : enterQ Q ⊣ returnQ Q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => Equiv.refl _
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply Subtype.ext
        change qc g.val f.val = qc (qK g.val) (qc (qEta Q X.obj) f.val)
        exact ((q_comp_assoc _ _ _).trans (congrArg (fun t => qc t f.val) (qKe (X := X.obj) (Y := Y.obj) g.val))).symm
      homEquiv_naturality_right := by intros; rfl }

abbrev EMQ (Q : Type) [Qnt Q] := Monad.Algebra (qAdj Q).toMonad

noncomputable def qCompare (Q : Type) [Qnt Q] : QKleisli Q ⥤ EMQ Q :=
  Monad.comparison (qAdj Q)

theorem qCompare_full (Q : Type) [Qnt Q] : (qCompare Q).Full where
  map_surjective := by
    intro X Y f
    have a := congrArg Subtype.val f.h
    change qc (qM Q Y.obj) (qT f.f.val) = qc f.f.val (qM Q X.obj) at a
    have b : qc f.f.val (qTau Q X.obj) = qTau Q Y.obj := by
      have t := (prove_claim_31 Q (Option X.obj) (Option Y.obj)
        (qEps (qTau Q X.obj)) (qEps (qTau Q Y.obj)) f.f.val (epiAlg (q_tau _ _))
        (epiAlg (q_tau _ _))).mp a.symm
      rw [qEp_tau,qEp_tau] at t
      exact t
    let g : X ⟶ Y := ⟨qc f.f.val (qEta Q X.obj),q_isQMap_comp f.f.property (q_eta Q _)⟩
    refine ⟨g,?_⟩
    apply Monad.Algebra.Hom.ext
    apply Subtype.ext
    exact qCase_uniq _ _ b

theorem qCompare_faithful (Q : Type) [Qnt Q] : (qCompare Q).Faithful where
  map_injective := by
    intro X Y f g e
    have a : qK f.val = qK g.val := congrArg (fun z => z.f.val) e
    exact Subtype.ext ((qKe f.val).symm.trans
      ((congrArg (fun z => qc z (qEta Q X.obj)) a).trans (qKe g.val)))

theorem qCompare_ess (Q : Type) [Qnt Q] : (qCompare Q).EssSurj where
  mem_essImage := by
    intro A
    let X := A.A.obj
    let p : QPoint Q X := qc A.a.val (qTau Q X)
    have e : qc A.a.val (qEta Q X) = qId Q X := congrArg Subtype.val A.unit
    have hp : QArrow p := q_isQMap_comp A.a.property (q_tau Q _)
    obtain ⟨-,Y,f,g,h,k,l,r,t,-⟩ := prove_claim_43 Q X p hp
    let B : QKleisli Q := ⟨Y⟩
    let j : ((qCompare Q).obj B).A ≅ A.A :=
      { hom := ⟨f,h⟩
        inv := ⟨g,k⟩
        hom_inv_id := Subtype.ext r
        inv_hom_id := Subtype.ext l }
    refine ⟨B,⟨Monad.Algebra.isoMk j ?_⟩⟩
    apply Subtype.ext
    change qc A.a.val (qT f) = qc f (qEps (qTau Q Y))
    have a : qEps p = A.a.val := determined _ e
    rw [← a]
    exact ((prove_claim_28 Q (Option Y) X (qTau Q Y) p f (q_tau Q Y)).2.2.2.2.2.2 t).symm

def claim_44 : Prop :=
  ∀ (Q : Type) [Qnt Q], (qCompare Q).IsEquivalence ∧ Nonempty (QKleisli Q ≌ EMQ Q) ∧
    Nonempty (MonadicRightAdjoint (returnQ Q))

theorem prove_claim_44 : claim_44 := by
  intro Q inst
  have h : (qCompare Q).IsEquivalence :=
    ⟨qCompare_faithful Q,qCompare_full Q,qCompare_ess Q⟩
  exact ⟨h,⟨(qCompare Q).asEquivalence⟩,⟨⟨enterQ Q,qAdj Q,h⟩⟩⟩

def claim_45 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Limits.HasBinaryCoproducts C] (A : C),
    Nonempty (Under.costar A ⊣ Under.forget A) ∧
    Nonempty (Monad.Algebra (coprodMonad A) ≌ Under A)

theorem prove_claim_45 : claim_45 := by
  intro C cat cop A
  exact ⟨⟨Under.costarAdjForget A⟩,⟨algebraEquivUnder A⟩⟩

noncomputable abbrev qFinish (A : Type) [Lattice A] [BoundedOrder A] [Fintype A] :
    CompleteLattice A := by
  classical
  exact {
    sSup := fun s => s.toFinset.sup id
    sInf := fun s => s.toFinset.inf id
    isLUB_sSup := fun s => by
      refine ⟨fun x hx => ?_,fun y h => Finset.sup_le fun x hx => ?_⟩
      · exact Finset.le_sup (f := id) (s.mem_toFinset.mpr hx)
      · exact h (s.mem_toFinset.mp hx)
    isGLB_sInf := fun s => by
      refine ⟨fun x hx => ?_,fun y h => Finset.le_inf fun x hx => ?_⟩
      · exact Finset.inf_le (f := id) (s.mem_toFinset.mpr hx)
      · exact h (s.mem_toFinset.mp hx) }

theorem qFiniteSup {A : Type} [CompleteLattice A] [Finite A] (m : A → A → A)
    (z : ∀ x, m x ⊥ = ⊥) (d : ∀ x y t, m x (y ⊔ t) = m x y ⊔ m x t) (x : A) (s : Set A) :
    m x (sSup s) = sSup (m x '' s) := by
  have hs := Set.toFinite s
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [z]
  | insert _ _ ih => rw [Set.image_insert_eq,sSup_insert,sSup_insert,d,ih]

inductive LC3 : Type
  | bot : LC3
  | k : LC3
  | top : LC3
  deriving DecidableEq

instance : Fintype LC3 := ⟨{.bot, .k, .top},by intro x; cases x <;> simp⟩

def LC3.leBool : LC3 → LC3 → Bool
  | .bot, _ => true
  | .k, .k => true
  | .k, .top => true
  | .top, .top => true
  | _, _ => false

def LC3.sup : LC3 → LC3 → LC3
  | .top, _ => .top
  | _, .top => .top
  | .k, _ => .k
  | _, .k => .k
  | .bot, .bot => .bot

def LC3.inf : LC3 → LC3 → LC3
  | .bot, _ => .bot
  | _, .bot => .bot
  | .k, _ => .k
  | _, .k => .k
  | .top, .top => .top

def LC3.mul : LC3 → LC3 → LC3
  | .bot, _ => .bot
  | _, .bot => .bot
  | .k, x => x
  | x, .k => x
  | .top, .top => .top

instance LC3L : Lattice LC3 where
  le a b := LC3.leBool a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := LC3.sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := LC3.inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance LC3Bound : BoundedOrder LC3 where
  top := .top
  le_top a := by cases a <;> rfl
  bot := .bot
  bot_le a := by cases a <;> rfl

noncomputable instance LC3Q : Qnt LC3 where
  toCompleteLattice := qFinish LC3
  one := .k
  mul := LC3.mul
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  bot_lt_one := lt_of_le_of_ne bot_le (by intro h; cases h)
  mul_sSup := by
    let := qFinish LC3
    exact qFiniteSup LC3.mul (by decide) (by decide)

inductive LF1 : Type
  | bot : LF1
  | p : LF1
  | q : LF1
  | top : LF1
  deriving DecidableEq

instance : Fintype LF1 := ⟨{.bot, .p, .q, .top},by intro x; cases x <;> simp⟩

def LF1.leBool : LF1 → LF1 → Bool
  | .bot, _ => true
  | _, .top => true
  | .p, .p => true
  | .q, .q => true
  | _, _ => false

def LF1.sup : LF1 → LF1 → LF1
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .p, .p => .p
  | .q, .q => .q
  | .p, .q => .top
  | .q, .p => .top

def LF1.inf : LF1 → LF1 → LF1
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .p, .p => .p
  | .q, .q => .q
  | .p, .q => .bot
  | .q, .p => .bot

instance LF1L : Lattice LF1 where
  le a b := LF1.leBool a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := LF1.sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := LF1.inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance LF1Bound : BoundedOrder LF1 where
  top := .top
  le_top a := by cases a <;> rfl
  bot := .bot
  bot_le a := by cases a <;> rfl

noncomputable instance LF1Q : Qnt LF1 where
  toCompleteLattice := qFinish LF1
  one := .top
  mul := LF1.inf
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  bot_lt_one := lt_of_le_of_ne bot_le (by intro h; cases h)
  mul_sSup := by
    let := qFinish LF1
    exact qFiniteSup LF1.inf (by decide) (by decide)

inductive LF2 : Type
  | bot : LF2
  | p : LF2
  | q : LF2
  | r : LF2
  | top : LF2
  deriving DecidableEq

instance : Fintype LF2 := ⟨{.bot, .p, .q, .r, .top},by intro x; cases x <;> simp⟩

def LF2.leBool : LF2 → LF2 → Bool
  | .bot, _ => true
  | _, .top => true
  | .p, .p => true
  | .p, .r => true
  | .q, .q => true
  | .q, .r => true
  | .r, .r => true
  | _, _ => false

def LF2.sup : LF2 → LF2 → LF2
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .r, _ => .r
  | _, .r => .r
  | .p, .p => .p
  | .q, .q => .q
  | .p, .q => .r
  | .q, .p => .r

def LF2.inf : LF2 → LF2 → LF2
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .r, x => x
  | x, .r => x
  | .p, .p => .p
  | .q, .q => .q
  | .p, .q => .bot
  | .q, .p => .bot

instance LF2L : Lattice LF2 where
  le a b := LF2.leBool a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := LF2.sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := LF2.inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance LF2Bound : BoundedOrder LF2 where
  top := .top
  le_top a := by cases a <;> rfl
  bot := .bot
  bot_le a := by cases a <;> rfl

noncomputable instance LF2Q : Qnt LF2 where
  toCompleteLattice := qFinish LF2
  one := .top
  mul := LF2.inf
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  bot_lt_one := lt_of_le_of_ne bot_le (by intro h; cases h)
  mul_sSup := by
    let := qFinish LF2
    exact qFiniteSup LF2.inf (by decide) (by decide)

inductive LM3 : Type
  | bot : LM3
  | a : LM3
  | b : LM3
  | k : LM3
  | top : LM3
  deriving DecidableEq

instance : Fintype LM3 := ⟨{.bot, .a, .b, .k, .top},by intro x; cases x <;> simp⟩

def LM3.leBool : LM3 → LM3 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .b, .b => true
  | .k, .k => true
  | _, _ => false

def LM3.sup : LM3 → LM3 → LM3
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .b, .b => .b
  | .k, .k => .k
  | _, _ => .top

def LM3.inf : LM3 → LM3 → LM3
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .b, .b => .b
  | .k, .k => .k
  | _, _ => .bot

def LM3.mul : LM3 → LM3 → LM3
  | .bot, _ => .bot
  | _, .bot => .bot
  | .k, x => x
  | x, .k => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .b
  | .b, .b => .a
  | .a, .b => .k
  | .b, .a => .k

instance LM3L : Lattice LM3 where
  le x y := LM3.leBool x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := LM3.sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := LM3.inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance LM3Bound : BoundedOrder LM3 where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

noncomputable instance LM3Q : Qnt LM3 where
  toCompleteLattice := qFinish LM3
  one := .k
  mul := LM3.mul
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  bot_lt_one := lt_of_le_of_ne bot_le (by intro h; cases h)
  mul_sSup := by
    let := qFinish LM3
    exact qFiniteSup LM3.mul (by decide) (by decide)

inductive LM3P : Type
  | bot : LM3P
  | a : LM3P
  | b : LM3P
  | k : LM3P
  | top : LM3P
  deriving DecidableEq

instance : Fintype LM3P := ⟨{.bot, .a, .b, .k, .top},by intro x; cases x <;> simp⟩

def LM3P.leBool : LM3P → LM3P → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .b, .b => true
  | .k, .k => true
  | _, _ => false

def LM3P.sup : LM3P → LM3P → LM3P
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .b, .b => .b
  | .k, .k => .k
  | _, _ => .top

def LM3P.inf : LM3P → LM3P → LM3P
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .b, .b => .b
  | .k, .k => .k
  | _, _ => .bot

def LM3P.mul : LM3P → LM3P → LM3P
  | .bot, _ => .bot
  | _, .bot => .bot
  | .k, x => x
  | x, .k => x
  | .top, _ => .top
  | _, .top => .top
  | _, _ => .top

instance LM3PL : Lattice LM3P where
  le x y := LM3P.leBool x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := LM3P.sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := LM3P.inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance LM3PBound : BoundedOrder LM3P where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

noncomputable instance LM3PQ : Qnt LM3P where
  toCompleteLattice := qFinish LM3P
  one := .k
  mul := LM3P.mul
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  bot_lt_one := lt_of_le_of_ne bot_le (by intro h; cases h)
  mul_sSup := by
    let := qFinish LM3P
    exact qFiniteSup LM3P.mul (by decide) (by decide)

def LocalicQ (Q : Type) [Qnt Q] : Prop :=
  ∀ (a : Q) (S : Set Q), a ⊓ sSup S = sSup ((a ⊓ ·) '' S)

theorem frameTest {Q : Type} [Qnt Q] (e : ∀ x y : Q, x * y = x ⊓ y) :
    LocalicQ Q ∧ DivisibleQ Q ∧ IntegralQ Q ∧ WeakLean Q := by
  have h : DivisibleQ Q := fun x y k => ⟨x,(inf_eq_left.mpr k).symm.trans (e x y).symm⟩
  have a := q_divisible_imp_integral h
  refine ⟨?_,h,a,qIntWeak a⟩
  intro x S
  rw [← e,Qnt.mul_sSup]
  simp only [e]

theorem localicDistributive {Q : Type} [Qnt Q] (h : LocalicQ Q) (u v w : Q) :
    u ⊓ (v ⊔ w) = u ⊓ v ⊔ u ⊓ w := by
  simpa only [Set.image_insert_eq,Set.image_singleton,sSup_insert,sSup_singleton]
    using h u {v,w}

theorem qWeakUnit {Q : Type} [Qnt Q] (w : WeakLean Q) {x y : Q} (e : x * y = 1) : x = y := by
  let p := fun _ : OneQ => x
  let q := fun _ : OneQ => y
  have k : (⨆ i, p i * q i) = 1 := by
    refine le_antisymm (iSup_le fun _ => e.le) ?_
    exact e.ge.trans (le_iSup (fun i => p i * q i) OneQ.star)
  have d : ∀ i j, i ≠ j → p i * q j = ⊥ := by
    rintro ⟨⟩ ⟨⟩ h
    exact (h rfl).elim
  have a := (q_all_symmetric_iff_weaklyLean Q).mpr w (q_decompRel p)
    (q_decompRel_isQMap k d)
  exact (congrFun (congrFun a OneQ.star) OneQ.star).symm.trans
    (q_decompRel_star k d OneQ.star OneQ.star)

def claim_46 : Prop :=
  (⊤ : LC3) * ⊤ = ⊤ ∧ (1 : LC3) = LC3.k ∧ ¬ IntegralQ LC3 ∧ IsLean LC3

theorem prove_claim_46 : claim_46 := by
  refine ⟨rfl,rfl,fun h => ?_,?_⟩
  · cases h
  · unfold IsLean
    decide

def claim_47 : Prop :=
  LocalicQ LF1 ∧ DivisibleQ LF1 ∧ IntegralQ LF1 ∧ WeakLean LF1 ∧ ¬ IsLean LF1 ∧
    LF1.p ⊔ LF1.q = 1 ∧ LF1.p * LF1.q = ⊥

theorem prove_claim_47 : claim_47 := by
  obtain ⟨l,d,i,w⟩ := frameTest (Q := LF1) (fun _ _ => rfl)
  refine ⟨l,d,i,w,?_,rfl,rfl⟩
  intro h
  rcases h.1 LF1.p LF1.q rfl rfl with e|e <;> cases e

def claim_48 : Prop :=
  LocalicQ LF2 ∧ DivisibleQ LF2 ∧ IntegralQ LF2 ∧ WeakLean LF2 ∧ IsLean LF2 ∧
    LF2.p ⊔ LF2.q = LF2.r ∧ LF2.r ≠ 1

theorem prove_claim_48 : claim_48 := by
  obtain ⟨l,d,i,w⟩ := frameTest (Q := LF2) (fun _ _ => rfl)
  refine ⟨l,d,i,w,?_,rfl,by decide⟩
  unfold IsLean
  decide

def claim_49 : Prop :=
  LM3.a * LM3.a = LM3.b ∧ LM3.b * LM3.b = LM3.a ∧ LM3.a * LM3.b = 1 ∧
  LM3.a * ⊤ = ⊤ ∧ LM3.b * ⊤ = ⊤ ∧ ¬ IsLean LM3

theorem prove_claim_49 : claim_49 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro h
  have a := ((h.2 LM3.a LM3.b).mp rfl).1
  cases a

def claim_50 : Prop :=
  LM3P.a * LM3P.a = ⊤ ∧ LM3P.a * LM3P.b = ⊤ ∧ LM3P.b * LM3P.b = ⊤ ∧
    LM3P.a * ⊤ = ⊤ ∧ LM3P.b * ⊤ = ⊤ ∧ IsLean LM3P

theorem prove_claim_50 : claim_50 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  unfold IsLean
  decide

def claim_51 : Prop := ¬ WeakLean LM3

theorem prove_claim_51 : claim_51 := by
  intro h
  have a : LM3.a = LM3.b := qWeakUnit h rfl
  cases a

def claim_52 : Prop := IsLean LM3P ∧ WeakLean LM3P ∧ ¬ LocalicQ LM3P

theorem prove_claim_52 : claim_52 := by
  have a := prove_claim_50.2.2.2.2.2
  refine ⟨a,q_lean_imp_weaklyLean a,?_⟩
  intro h
  have e := localicDistributive h LM3P.a LM3P.b LM3P.k
  cases e

def claim_53 : Prop :=
  QArrow (qId LM3 OneQ) ∧ QArrow (q_unitRel LM3.a) ∧
    qId LM3 OneQ ≠ q_unitRel LM3.a ∧ qs (q_unitRel LM3.a) = q_unitRel LM3.b

theorem prove_claim_53 : claim_53 := by
  refine ⟨q_isQMap_id _ _,q_unitRel_isQMap (q := LM3.b) rfl,?_,?_⟩
  · intro h
    have k := congrFun (congrFun h OneQ.star) OneQ.star
    rw [q_id_self] at k
    cases k
  · funext i j
    exact q_decompRel_star (p := fun _ : OneQ => LM3.a) (q := fun _ => LM3.b)
      (le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun _ : OneQ => LM3.a * LM3.b) OneQ.star))
      (by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim) i j

def QModular (Q : Type) [Qnt Q] : Prop :=
  ∀ a b c : Q, a * b ⊓ c ≤ a * (b ⊓ (a * c))

theorem qModWeak {Q : Type} [Qnt Q] (m : QModular Q) : WeakLean Q := by
  have step (a b : Q) (h : a * b ≤ 1) : a * b ≤ a * (b ⊓ a) := by
    simpa only [inf_eq_left.mpr h, mul_one] using m a b 1
  intro I p q u _
  have h (i : I) : p i * q i ≤ 1 := (le_iSup (fun j => p j * q j) i).trans u.le
  refine u.ge.trans (iSup_mono fun i => ?_)
  have k : (p i ⊓ q i) * p i ≤ 1 := by
    rw [mul_comm]
    exact (q_mul_le_mul_left _ inf_le_right).trans (h i)
  calc p i * q i ≤ p i * (q i ⊓ p i) := step _ _ (h i)
    _ = (p i ⊓ q i) * p i := by rw [inf_comm, mul_comm]
    _ ≤ (p i ⊓ q i) * (p i ⊓ (p i ⊓ q i)) := step _ _ k
    _ = (p i ⊓ q i) * (p i ⊓ q i) := by rw [inf_eq_right.mpr inf_le_left]

def claim_54 : Prop :=
  ∀ (Q : Type) [Qnt Q], QModular Q → LocalicQ Q →
    ∀ {X Y : Type} (ζ : QR Q X Y), QArrow ζ → QSymm ζ

theorem prove_claim_54 : claim_54 :=
  fun Q _ m _ => (q_all_symmetric_iff_weaklyLean Q).mpr (qModWeak m)

theorem qChainLean {Q : Type} [Qnt Q] (t : ∀ x y : Q, x ≤ y ∨ y ≤ x)
    (i : IntegralQ Q) : IsLean Q := by
  apply (q_integral_lean_iff i).mpr
  intro p q h _
  rcases t p q with a | a
  · exact Or.inr ((sup_eq_right.mpr a).symm.trans h)
  · exact Or.inl ((sup_eq_left.mpr a).symm.trans h)

abbrev UQ := ↥unitInterval

structure QTri where
  op : UQ → UQ → UQ
  comm : ∀ x y, op x y = op y x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  mono : ∀ x, Monotone (op x)
  unit : ∀ x, op x ⊤ = x
  cont : Continuous (fun p : UQ × UQ => op p.1 p.2)

theorem QTri.zero (t : QTri) (x : UQ) : t.op x ⊥ = ⊥ := by
  rw [t.comm]
  exact le_bot_iff.mp ((t.mono ⊥ (le_top : x ≤ ⊤)).trans (t.unit ⊥).le)

theorem QTri.leftCont (t : QTri) (x : UQ) : Continuous (t.op x) :=
  t.cont.comp (continuous_const.prodMk continuous_id)

noncomputable abbrev QTri.quantale (t : QTri) : Qnt UQ where
  toCompleteLattice := inferInstance
  one := ⊤
  mul := t.op
  npow := fun n x => Nat.rec ⊤ (fun _ a => t.op a x) n
  npow_zero := by intros; rfl
  npow_succ := by intros; rfl
  mul_assoc := t.assoc
  mul_comm := t.comm
  one_mul x := (t.comm _ _).trans (t.unit x)
  mul_one := t.unit
  bot_lt_one := bot_lt_top
  mul_sSup x S := Monotone.map_sSup_of_continuousAt
    (t.leftCont x).continuousAt (t.mono x) (t.zero x)

def claim_55 : Prop :=
  ∀ t : QTri, @DivisibleQ UQ t.quantale ∧ @IntegralQ UQ t.quantale ∧ @IsLean UQ t.quantale

theorem prove_claim_55 : claim_55 := by
  intro t
  have d : @DivisibleQ UQ t.quantale := by
    intro a b h
    obtain ⟨x,_,e⟩ := intermediate_value_Icc (bot_le : (⊥ : UQ) ≤ ⊤)
      (t.leftCont b).continuousOn
      (show a ∈ Set.Icc (t.op b ⊥) (t.op b ⊤) by rw [t.zero,t.unit]; exact ⟨bot_le,h⟩)
    exact ⟨x,e.symm.trans (t.comm b x)⟩
  exact ⟨d,rfl,@qChainLean UQ t.quantale (fun x y => le_total x y) rfl⟩

theorem qEAddSup (x : EReal) (s : Set EReal) :
    x + sSup s = sSup ((x + ·) '' s) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · induction x with
    | bot => rw [EReal.bot_add]; exact bot_le
    | top =>
      by_cases h : ∀ y ∈ s, y = ⊥
      · have e : sSup s = ⊥ := le_bot_iff.mp (sSup_le fun y hy => (h y hy).le)
        rw [e,EReal.add_bot]
        exact bot_le
      · push Not at h
        obtain ⟨y,hy,hne⟩ := h
        have e : ⊤ + y ≤ sSup (((⊤ : EReal) + ·) '' s) := le_sSup ⟨y,hy,rfl⟩
        rw [EReal.top_add_of_ne_bot hne] at e
        exact le_top.trans e
    | coe a =>
      rw [add_comm, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot a))
        (.inl (EReal.coe_ne_top a))]
      refine sSup_le fun y hy => ?_
      rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a)),
        add_comm]
      exact le_sSup ⟨y,hy,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact add_le_add le_rfl (le_sSup hy)

noncomputable def qPlus (x y : EReal) : EReal := -(-x + -y)

theorem qPlusSup (x : ERealᵒᵈ) (s : Set ERealᵒᵈ) :
    OrderDual.toDual (qPlus (OrderDual.ofDual x) (OrderDual.ofDual (sSup s))) =
      sSup ((fun y => OrderDual.toDual (qPlus (OrderDual.ofDual x) (OrderDual.ofDual y))) '' s) := by
  let e := EReal.negOrderIso
  change e (e.symm x + e.symm (sSup s)) = sSup ((fun y => e (e.symm x + e.symm y)) '' s)
  rw [e.symm.map_sSup, ← sSup_image, qEAddSup, e.map_sSup, ← sSup_image,
    Set.image_image,Set.image_image]

noncomputable abbrev qExtended : Qnt ERealᵒᵈ where
  toCompleteLattice := inferInstance
  one := OrderDual.toDual (0 : EReal)
  mul := fun x y => OrderDual.toDual (qPlus (OrderDual.ofDual x) (OrderDual.ofDual y))
  npow := fun n x => OrderDual.toDual
    (Nat.rec (0 : EReal) (fun _ a => qPlus a (OrderDual.ofDual x)) n)
  npow_zero := by intros; rfl
  npow_succ := by intros; rfl
  mul_comm := by
    intro x y
    change qPlus _ _ = qPlus _ _
    simp only [qPlus,add_comm]
  mul_one := by
    intro x
    change qPlus _ 0 = _
    simp [qPlus]
    rfl
  one_mul := by
    intro x
    change qPlus 0 _ = _
    simp [qPlus]
    rfl
  mul_assoc := by
    intro x y z
    change qPlus (qPlus _ _) _ = qPlus _ (qPlus _ _)
    simp only [qPlus,neg_neg,add_assoc]
  bot_lt_one := EReal.zero_lt_top
  mul_sSup := qPlusSup

def claim_56 : Prop :=
  (∀ r s : ℝ, qPlus r s = ((r + s : ℝ) : EReal)) ∧
  (∀ x, qPlus ⊤ x = ⊤) ∧ (∀ x, x ≠ ⊤ → qPlus ⊥ x = ⊥) ∧
  ¬ @WeakLean ERealᵒᵈ qExtended

theorem prove_claim_56 : claim_56 := by
  have f (r s : ℝ) : qPlus r s = ((r + s : ℝ) : EReal) := by
    rw [qPlus,← EReal.coe_neg,← EReal.coe_neg,← EReal.coe_add,← EReal.coe_neg]
    simp [add_comm]
  refine ⟨f,fun x => by simp [qPlus],?_,?_⟩
  · intro x h
    have k : -x ≠ ⊥ := by simpa using h
    rw [qPlus,EReal.neg_bot,EReal.top_add_of_ne_bot k,EReal.neg_top]
  · intro w
    have a : ((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by
      apply @qWeakUnit ERealᵒᵈ qExtended w (OrderDual.toDual ((1 : ℝ) : EReal))
        (OrderDual.toDual ((-1 : ℝ) : EReal))
      change qPlus ((1 : ℝ) : EReal) ((-1 : ℝ) : EReal) = 0
      rw [f,add_neg_cancel,EReal.coe_zero]
    have h := EReal.coe_injective a
    norm_num at h

theorem qLawInf (a : ENNReal) (s : Set ENNReal) :
    a + sInf s = sInf ((a + ·) '' s) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨b,hb,rfl⟩
    exact add_le_add le_rfl (sInf_le hb)
  · rw [← tsub_le_iff_left]
    refine le_sInf fun b hb => ?_
    rw [tsub_le_iff_left]
    exact sInf_le ⟨b,hb,rfl⟩

noncomputable abbrev qLaw : Qnt ENNRealᵒᵈ where
  toCompleteLattice := inferInstance
  one := OrderDual.toDual (0 : ENNReal)
  mul := fun x y => x + y
  npow := fun n x => n • x
  npow_zero := zero_smul ℕ
  npow_succ := fun n x => succ_nsmul x n
  mul_comm := add_comm
  mul_one := add_zero
  one_mul := zero_add
  mul_assoc := add_assoc
  bot_lt_one := ENNReal.zero_lt_top
  mul_sSup := fun x s => qLawInf x s

def claim_57 : Prop :=
  @DivisibleQ ENNRealᵒᵈ qLaw ∧ @IntegralQ ENNRealᵒᵈ qLaw ∧ @IsLean ENNRealᵒᵈ qLaw

theorem prove_claim_57 : claim_57 := by
  refine ⟨?_,rfl,@qChainLean ENNRealᵒᵈ qLaw (fun a b => le_total a b) rfl⟩
  intro d q h
  exact ⟨OrderDual.toDual (OrderDual.ofDual d - OrderDual.ofDual q),
    (tsub_add_cancel_of_le (show OrderDual.ofDual q ≤ OrderDual.ofDual d from h)).symm⟩

def claim_58 : Prop :=
  Function.Injective (fun a : ENNReal => (a : EReal)) ∧
    (∀ a b : ENNReal, (a : EReal) ≤ b ↔ a ≤ b) ∧ ((0 : ENNReal) : EReal) = 0 ∧
    (∀ a b : ENNReal, ((a+b : ENNReal) : EReal) = qPlus a b) ∧
    ∀ s : Set ENNReal, ((sInf s : ENNReal) : EReal) =
      sInf ((fun a : ENNReal => (a : EReal)) '' s)

theorem prove_claim_58 : claim_58 := by
  refine ⟨fun a b e => le_antisymm (EReal.coe_ennreal_le_coe_ennreal_iff.mp e.le)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mp e.ge),fun _ _ => EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_ennreal_zero,?_,?_⟩
  · intro a b
    rw [EReal.coe_ennreal_add,qPlus,← sub_eq_add_neg,← EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot a))
      (.inr (EReal.coe_ennreal_ne_bot b)),neg_neg]
  · intro s
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sInf_le hx)
    · let r := sInf ((fun a : ENNReal => (a : EReal)) '' s)
      have h : r.toENNReal ≤ sInf s := by
        apply le_sInf
        intro x hx
        have a := EReal.toENNReal_le_toENNReal (show r ≤ (x : EReal) from sInf_le ⟨x,hx,rfl⟩)
        rwa [EReal.toENNReal_coe] at a
      have u : r ≤ (r.toENNReal : EReal) := by
        rw [EReal.coe_toENNReal_eq_max]
        exact le_max_right _ _
      exact u.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)

open scoped Pointwise

abbrev qPower (M : Type) [CommMonoid M] : Qnt (Set M) where
  toCompleteLattice := inferInstance
  toCommMonoid := Set.commMonoid
  bot_lt_one := lt_of_le_of_ne bot_le (by
    intro h
    exact (show (1 : M) ∈ (⊥ : Set M) from h.symm ▸ Set.one_mem_one))
  mul_sSup A S := by
    change A * ⋃₀ S = sSup ((A * ·) '' S)
    rw [Set.mul_sUnion,sSup_image]
    rfl

def qExtends {M Q : Type} [CommMonoid M] [Qnt Q] (f : M →* Q) (g : Set M → Q) : Prop :=
  (∀ x, g {x} = f x) ∧ g 1 = 1 ∧ (∀ a b, g (a * b) = g a * g b) ∧
    ∀ S : Set (Set M), g (⋃₀ S) = sSup (g '' S)

noncomputable def qFreeLift {M Q : Type} [CommMonoid M] [Qnt Q] (f : M →* Q)
    (A : Set M) : Q := sSup (f '' A)

theorem qFreeProd {M Q : Type} [CommMonoid M] [Qnt Q] (f : M →* Q) (A B : Set M) :
    qFreeLift f (A * B) = qFreeLift f A * qFreeLift f B := by
  unfold qFreeLift
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    rw [map_mul]
    exact q_mul_le_mul (le_sSup ⟨a,ha,rfl⟩) (le_sSup ⟨b,hb,rfl⟩)
  · rw [Qnt.mul_sSup]
    refine sSup_le ?_
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    change sSup (f '' A) * f b ≤ _
    rw [mul_comm _ (f b),Qnt.mul_sSup]
    refine sSup_le ?_
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact le_sSup ⟨a*b,Set.mul_mem_mul ha hb,by rw [map_mul,mul_comm]⟩

def claim_59 : Prop :=
  ∀ (M : Type) [CommMonoid M],
    (∀ (S T : Set M) (z : M), z ∈ S * T ↔ ∃ x ∈ S, ∃ y ∈ T, x * y = z) ∧
    ∀ (Q : Type) [Qnt Q] (f : M →* Q), ∃! g, qExtends f g

theorem prove_claim_59 : claim_59 := by
  intro M _
  refine ⟨fun _ _ _ => Set.mem_mul,?_⟩
  intro Q _ f
  refine ⟨qFreeLift f,?_,?_⟩
  · have h (x : M) : qFreeLift f {x} = f x := by
      rw [qFreeLift,Set.image_singleton,sSup_singleton]
    refine ⟨h,(h 1).trans (map_one f),qFreeProd f,?_⟩
    intro S
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro _ ⟨x,⟨A,hA,hx⟩,rfl⟩
      exact (show f x ≤ qFreeLift f A from le_sSup ⟨x,hx,rfl⟩).trans (le_sSup ⟨A,hA,rfl⟩)
    · rintro _ ⟨A,hA,rfl⟩
      refine sSup_le ?_
      rintro _ ⟨x,hx,rfl⟩
      exact le_sSup ⟨x,⟨A,hA,hx⟩,rfl⟩
  · intro g hg
    funext A
    have e : ⋃₀ ((fun x => ({x} : Set M)) '' A) = A := by ext; simp
    calc g A = g (⋃₀ ((fun x => ({x} : Set M)) '' A)) := congrArg g e.symm
      _ = qFreeLift f A := by
        rw [hg.2.2.2,Set.image_image,qFreeLift]
        simp only [hg.1]

theorem qPowerInv {M : Type} [CommMonoid M] {x y : M} (h : x * y = 1) :
    ({x} : Set M) * {y} = 1 := by rw [Set.singleton_mul_singleton,h,Set.singleton_one]

theorem qPowerOne {M : Type} [CommMonoid M] {A : Set M} (s : A ≤ 1) (a : (1 : M) ∈ A) :
    A = 1 := le_antisymm s (Set.singleton_subset_iff.mpr a)

def claim_60 : Prop :=
  ∀ (M : Type) [CommMonoid M], @IsLean (Set M) (qPower M) ↔ ∀ x y : M, x * y = 1 → x = 1

theorem prove_claim_60 : claim_60 := by
  intro M _
  constructor
  · intro l x y h
    exact Set.singleton_injective (((l.2 {x} {y}).mp (qPowerInv h)).1)
  · intro f
    have g (A B : Set M) (h : A * B = 1) : A = 1 := by
      obtain ⟨a,ha,b,hb,e⟩ := Set.mem_mul.mp (show (1 : M) ∈ A * B from h.symm ▸ Set.one_mem_one)
      refine qPowerOne ?_ ((f a b e) ▸ ha)
      intro x hx
      have k : x * b = 1 := Set.mem_singleton_iff.mp (h.le (Set.mul_mem_mul hx hb))
      exact Set.mem_singleton_iff.mpr (f x b k)
    constructor
    · intro A B h _
      have a : (1 : M) ∈ A ∪ B := h.symm ▸ Set.one_mem_one
      rcases a with a|a
      · exact Or.inl (qPowerOne (le_sup_left.trans h.le) a)
      · exact Or.inr (qPowerOne (le_sup_right.trans h.le) a)
    · intro A B
      change A * B = 1 ↔ A = 1 ∧ B = 1
      exact ⟨fun h => ⟨g A B h,g B A ((mul_comm B A).trans h)⟩,
        by rintro ⟨rfl,rfl⟩; exact one_mul _⟩

def claim_61 : Prop :=
  ∀ (M : Type) [CommMonoid M], @WeakLean (Set M) (qPower M) ↔ ∀ x y : M, x * y = 1 → x = y

theorem prove_claim_61 : claim_61 := by
  intro M _
  constructor
  · intro w x y h
    exact Set.singleton_injective (@qWeakUnit (Set M) (qPower M) w {x} {y} (qPowerInv h))
  · intro f I p q e _
    have k : (1 : M) ∈ ⋃ i, p i * q i := by
      change (1 : M) ∈ (⨆ i, p i * q i)
      exact e.symm ▸ Set.one_mem_one
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp k
    obtain ⟨a,ha,b,hb,h⟩ := Set.mem_mul.mp hi
    have t := f a b h
    subst b
    apply Set.singleton_subset_iff.mpr
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_mul.mpr ⟨a,⟨ha,hb⟩,a,⟨ha,hb⟩,h⟩⟩

abbrev QZ2 := Multiplicative (ZMod 2)

def claim_62 : Prop :=
  ¬ @IntegralQ (Set QZ2) (qPower QZ2) ∧ @WeakLean (Set QZ2) (qPower QZ2) ∧
  ¬ @IsLean (Set QZ2) (qPower QZ2)

theorem prove_claim_62 : claim_62 := by
  let u : QZ2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hu : u ≠ 1 := by decide
  have e : u * u = 1 := by decide
  refine ⟨?_,(prove_claim_61 QZ2).mpr ?_,fun l => hu ((prove_claim_60 QZ2).mp l u u e)⟩
  · intro h
    have a : u ∈ ({1} : Set QZ2) := (show (⊤ : Set QZ2) ≤ 1 from h.ge) (Set.mem_univ u)
    exact hu (Set.mem_singleton_iff.mp a)
  · decide

def qRest {Q I : Type} [Qnt Q] (p q : I → Q) (j : I) : Q :=
  ⨆ i : {i : I // i ≠ j}, p i.val * q i.val

def qPrintedRest {Q I : Type} [Qnt Q] (p q : I → Q) (j : I) : Q :=
  ⨆ _i : {i : I // i ≠ j}, p j * q j

def claim_63 : Prop :=
  ∀ (Q I : Type) [Qnt Q], IsLean Q → ∀ p q : I → Q, (⨆ i, p i * q i) = 1 →
    (∀ i j, i ≠ j → p i * q j = ⊥) → ∀ j, ⊥ < p j * q j →
    p j * q j ⊔ qPrintedRest p q j = 1 ∧ p j * q j * qPrintedRest p q j = ⊥

theorem refute_claim_63 : ¬ claim_63 := by
  intro h
  let p : Bool → LF2 := fun b => if b then ⊥ else 1
  have e : (⨆ i, p i * p i) = 1 := by
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup (fun i => p i * p i) false)
    exact le_top
  have d : ∀ i j, i ≠ j → p i * p j = ⊥ := by decide
  have a := (h LF2 Bool prove_claim_48.2.2.2.2.1 p p e d false Qnt.bot_lt_one).2
  have r : 1 ≤ qPrintedRest p p false :=
    le_iSup (fun _ : {i : Bool // i ≠ false} => p false * p false) ⟨true,by decide⟩
  change (1 : LF2) * qPrintedRest p p false = ⊥ at a
  rw [one_mul] at a
  exact q_not_one_le_bot (r.trans a.le)

def claim_64 : Prop :=
  ∀ (Q I : Type) [Qnt Q], IsLean Q → ∀ p q : I → Q, (⨆ i, p i * q i) = 1 →
    (∀ i j, i ≠ j → p i * q j = ⊥) → ∀ j, ⊥ < p j * q j →
    p j * q j ⊔ qRest p q j = 1 ∧ p j * q j * qRest p q j = ⊥ ∧ p j = 1 ∧ q j = 1

theorem prove_claim_64 : claim_64 := by
  intro Q I _ l p q e d j h
  have u : p j * q j ⊔ qRest p q j = 1 := by
    refine le_antisymm (sup_le ((le_iSup (fun i => p i * q i) j).trans e.le)
      (iSup_le fun i => (le_iSup (fun i => p i * q i) i.val).trans e.le)) (e.ge.trans ?_)
    refine iSup_le fun i => ?_
    by_cases k : i = j
    · subst i
      exact le_sup_left
    · exact (le_iSup (fun t : {i : I // i ≠ j} => p t.val * q t.val)
        ⟨i,k⟩).trans le_sup_right
  have a : p j * q j * qRest p q j = ⊥ := by
    rw [qRest,q_mul_iSup]
    apply le_bot_iff.mp
    refine iSup_le fun i => ?_
    rw [q_mul_four, mul_comm (q j), d i.val j i.property,q_bot_mul]
  refine ⟨u,a,(l.2 _ _).mp ?_⟩
  rcases l.1 _ _ u a with r|r
  · exact r
  · rw [r,mul_one] at a
    exact (h.ne a.symm).elim

abbrev QMarked (Q : Type) [Qnt Q] := Under (⟨Unit⟩ : QBase Q)

noncomputable def qFreeMarked (Q X : Type) [Qnt Q] : QMarked Q :=
  Under.mk (⟨qTau Q X,q_tau Q X⟩ : (⟨Unit⟩ : QBase Q) ⟶ (⟨Option X⟩ : QBase Q))

noncomputable def qMark (Q : Type) [Qnt Q] : QKleisli Q ⥤ QMarked Q where
  obj X := qFreeMarked Q X.obj
  map {X Y} f := Under.homMk
    (⟨qK f.val,qKmap f.property⟩ :
      (⟨Option X.obj⟩ : QBase Q) ⟶ (⟨Option Y.obj⟩ : QBase Q))
    (Subtype.ext (qKt f.val))
  map_id X := Under.UnderMorphism.ext (Subtype.ext (qKid Q X.obj))
  map_comp f g := Under.UnderMorphism.ext (Subtype.ext (qKdia g.val f.val))

theorem qMark_full (Q : Type) [Qnt Q] : (qMark Q).Full where
  map_surjective := by
    intro X Y f
    have h : qc f.right.val (qTau Q X.obj) = qTau Q Y.obj := congrArg Subtype.val (Under.w f)
    refine ⟨⟨qc f.right.val (qEta Q X.obj),
      q_isQMap_comp f.right.property (q_eta Q X.obj)⟩,?_⟩
    exact Under.UnderMorphism.ext (Subtype.ext (qCase_uniq _ _ h))

theorem qMark_faithful (Q : Type) [Qnt Q] : (qMark Q).Faithful where
  map_injective := by
    intro X Y f g h
    have a : qK f.val = qK g.val := congrArg (fun z => z.right.val) h
    exact Subtype.ext ((qKe f.val).symm.trans
      ((congrArg (fun z => qc z (qEta Q X.obj)) a).trans (qKe g.val)))

theorem qMark_ess (Q : Type) [Qnt Q] : (qMark Q).EssSurj where
  mem_essImage := by
    intro A
    obtain ⟨-,Y,f,g,h,k,l,r,t,-⟩ := prove_claim_43 Q A.right.obj A.hom.val A.hom.property
    let B : QKleisli Q := ⟨Y⟩
    let j : ((qMark Q).obj B).right ≅ A.right :=
      { hom := ⟨f,h⟩
        inv := ⟨g,k⟩
        hom_inv_id := Subtype.ext r
        inv_hom_id := Subtype.ext l }
    exact ⟨B,⟨Under.isoMk j (Subtype.ext t)⟩⟩

def claim_65 : Prop :=
  ∀ (Q : Type) [Qnt Q], (qMark Q).IsEquivalence ∧ Nonempty (QKleisli Q ≌ QMarked Q) ∧
    Nonempty (EMQ Q ≌ QMarked Q) ∧
    qMark Q ⋙ Under.forget (⟨Unit⟩ : QBase Q) = returnQ Q

theorem prove_claim_65 : claim_65 := by
  intro Q _
  have h : (qMark Q).IsEquivalence := ⟨qMark_faithful Q,qMark_full Q,qMark_ess Q⟩
  have a := (prove_claim_44 Q).1
  refine ⟨h,⟨(qMark Q).asEquivalence⟩,
    ⟨(qCompare Q).asEquivalence.symm.trans (qMark Q).asEquivalence⟩,?_⟩
  rfl

def qFPartial {Q X Y : Type} [Qnt Q] (f : QR Q X Y) : Prop :=
  (∀ x x' y, f x y * qId Q X x x' ≤ f x' y) ∧
  (∀ x y y', f x y * qId Q Y y y' ≤ f x y') ∧
  ∀ x y z, f x y * f x z ≤ qId Q Y y z

def qFTotal {Q X Y : Type} [Qnt Q] (f : QR Q X Y) : Prop :=
  qFPartial f ∧ ∀ x, ∃ y, ⊥ < f x y

theorem qFPartial_iff {Q X Y : Type} [Qnt Q] (f : QR Q X Y) :
    qFPartial f ↔ ∀ x y z, f x y * f x z ≤ qId Q Y y z := by
  refine ⟨fun h => h.2.2, fun h => ⟨?_,?_,h⟩⟩
  · intro x x' y
    by_cases a : x = x'
    · subst x'
      rw [q_id_self,mul_one]
    · rw [q_id_of_ne a,q_mul_bot]
      exact bot_le
  · intro x y z
    by_cases a : y = z
    · subst z
      rw [q_id_self,mul_one]
    · rw [q_id_of_ne a,q_mul_bot]
      exact bot_le

theorem qFullRows {Q X Y : Type} [Qnt Q] (h : IntegralQ Q) {f : QR Q X Y}
    (a : QArrow f) : qFTotal f ∧ ∀ x, (⨆ y, f x y) = ⊤ := by
  have e := q_isSymmetric_of_weaklyLean (qIntWeak h) a
  have v (x : X) : (⨆ y, f x y) = ⊤ := by
    have d := q_qMap_diag_iSup a x
    rw [e] at d
    refine top_le_iff.mp (h.ge.trans (d.ge.trans (iSup_mono fun y => ?_)))
    exact (q_mul_le_mul_right (f x y) ((le_top (a := qo f y x)).trans h.ge)).trans_eq (one_mul _)
  refine ⟨⟨(qFPartial_iff _).mpr ?_,?_⟩,v⟩
  · intro x y z
    rw [mul_comm]
    exact (le_iSup (fun t => f t z * qo f y t) x).trans
      (((q_isSymmetric_iff_adj_op a).mp e).2 y z)
  · intro x
    by_contra! d
    have b : (1 : Q) ≤ ⊥ := h.le.trans ((v x).ge.trans (iSup_le fun i => (of_not_not fun h => d i (lt_of_le_of_ne bot_le h) : ⊥ = f x i).ge))
    exact q_not_one_le_bot b

def claim_66 : Prop :=
  (∀ (Q X Y : Type) [Qnt Q], IntegralQ Q → ∀ f : QR Q X Y,
    QArrow f → qFTotal f ∧ ∀ x, (⨆ y, f x y) = ⊤) ∧
  ∃ f : QR LF2 Unit Unit, IntegralQ LF2 ∧ qFTotal f ∧ ¬ QArrow f

theorem qFsmall : qFTotal (fun (_ _ : Unit) => LF2.p) := by
  refine ⟨(qFPartial_iff _).mpr ?_,fun _ => ⟨(),lt_of_le_of_ne bot_le (show (⊥ : LF2) ≠ LF2.p by decide)⟩⟩
  rintro _ ⟨⟩ ⟨⟩
  rw [q_id_self]
  exact le_top

theorem prove_claim_66 : claim_66 := by
  refine ⟨fun _ _ _ _ h _ a => qFullRows h a,
    fun _ _ => LF2.p,prove_claim_48.2.2.1,qFsmall,?_⟩
  intro a
  have k := (qFullRows prove_claim_48.2.2.1 a).2 ()
  rw [iSup_const] at k
  cases k

def claim_67 : Prop :=
  (∀ (Q X Y : Type) [Qnt Q], IntegralQ Q → ∀ f : QR Q X (Option Y),
    QArrow f → qFPartial (fun x y => f x (some y))) ∧
  ∃ g : QR LF2 Unit Unit, IntegralQ LF2 ∧ qFPartial g ∧
    ¬ ∃ f : QR LF2 Unit (Option Unit), QArrow f ∧ ∀ x y, f x (some y) = g x y

theorem prove_claim_67 : claim_67 := by
  refine ⟨?_,fun _ _ => LF2.p,prove_claim_48.2.2.1,qFsmall.1,?_⟩
  · intro Q X Y _ h f a
    apply (qFPartial_iff _).mpr
    intro x y z
    have d := (qFullRows h a).1.1.2.2 x (some y) (some z)
    by_cases b : y = z
    · subst z
      rw [q_id_self] at d ⊢
      exact d
    · rw [q_id_of_ne (fun e => b (Option.some.inj e))] at d
      rw [q_id_of_ne b]
      exact d
  · rintro ⟨f,h,e⟩
    obtain ⟨a,rfl⟩ := q_isGraph_of_lean prove_claim_48.2.2.2.2.1 h
    have k := e () ()
    change qId LF2 (Option Unit) (a ()) (some ()) = LF2.p at k
    cases w : a () with
    | none =>
      rw [w,q_id_of_ne (by decide)] at k
      cases k
    | some v =>
      cases v
      rw [w,q_id_self] at k
      cases k

def qFrameFn {Q X Y : Type} [Order.Frame Q] (f : QR Q X Y) : Prop :=
  (∀ x, (⨆ y, f x y) = ⊤) ∧ ∀ x y z, y ≠ z → f x y ⊓ f x z = ⊥

def q_frame_rows : Prop :=
  ∀ (Q X Y : Type) [Order.Frame Q] [Nontrivial Q] (f : QR Q X Y),
    @QArrow Q (qFrame Q) X Y f ↔ qFrameFn f

theorem prove_q_frame_rows : q_frame_rows := by
  intro Q X Y _ _ f
  let := qFrame Q
  constructor
  · intro a
    obtain ⟨h,k⟩ := qFullRows (Q := Q) rfl a
    refine ⟨k,?_⟩
    intro x y z b
    have d := h.1.2.2 x y z
    rw [q_id_of_ne b] at d
    exact le_bot_iff.mp d
  · rintro ⟨a,b⟩
    refine ⟨qo f,?_,?_⟩
    · intro x t
      by_cases e : x = t
      · subst t
        rw [q_id_self]
        change ⊤ ≤ ⨆ y, f x y ⊓ f x y
        simpa only [inf_idem] using (a x).ge
      · rw [q_id_of_ne e]
        exact bot_le
    · intro y z
      by_cases e : y = z
      · subst z
        rw [q_id_self]
        exact le_top
      · rw [q_id_of_ne e]
        exact iSup_le fun x => (b x z y (Ne.symm e)).le

def claim_68 : Prop :=
  ∀ (Q X Y : Type) [Order.Frame Q] [Nontrivial Q] (f : QR Q X Y),
    letI := qFrame Q
    (QArrow f ∧ qc f (qs f) = qId Q Y) ↔ qFrameFn f ∧ ∀ y, (⨆ x, f x y) = ⊤

theorem prove_claim_68 : claim_68 := by
  intro Q X Y _ _ f
  let := qFrame Q
  have h := prove_q_frame_rows Q X Y f
  constructor
  · rintro ⟨a,b⟩
    refine ⟨h.mp a,fun y => ?_⟩
    have z := congrFun (congrFun b y) y
    rw [q_id_self, q_isSymmetric_of_weaklyLean (qIntWeak (Q := Q) rfl) a] at z
    change (⨆ x, f x y ⊓ f x y) = ⊤ at z
    simpa only [inf_idem] using z
  · rintro ⟨a,b⟩
    refine ⟨h.mpr a, le_antisymm (q_comp_star_le_id f) ?_⟩
    rw [q_isSymmetric_of_weaklyLean (qIntWeak (Q := Q) rfl) (h.mpr a)]
    intro y z
    by_cases e : y = z
    · subst z
      rw [q_id_self]
      change ⊤ ≤ ⨆ x, f x y ⊓ f x y
      simpa only [inf_idem] using (b y).ge
    · rw [q_id_of_ne e]
      exact bot_le

def qMembership {Q X Y : Type} (r : QR Q X Y) : X × Y → Q :=
  fun p => r p.1 p.2

def claim_69 : Prop :=
  ∀ (Q X Y : Type), Function.Bijective (@qMembership Q X Y) ∧
    ∀ (r : QR Q X Y) (x : X) (y : Y), qMembership r (x,y) = r x y

theorem prove_claim_69 : claim_69 := by
  intro Q X Y
  refine ⟨⟨?_,?_⟩,fun _ _ _ => rfl⟩
  · intro f g h
    funext x y
    exact congrFun h (x,y)
  · exact fun f => ⟨fun x y => f (x,y),rfl⟩

noncomputable def qUnderPointed : Pointed.{0} ⥤ Under (Unit : Type) where
  obj X := Under.mk (TypeCat.ofHom fun _ : Unit => X.point)
  map f := Under.homMk (TypeCat.ofHom f.toFun) (by
    ext x
    exact f.map_point)
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

theorem qUnderPointed_equiv : qUnderPointed.IsEquivalence := by
  constructor
  · constructor
    intro X Y f g h
    apply Pointed.Hom.ext
    funext x
    exact congrArg (fun z => z.right x) h
  · constructor
    intro X Y f
    refine ⟨⟨fun x => f.right x,?_⟩,Under.UnderMorphism.ext rfl⟩
    exact congrArg (fun z => z ()) (Under.w f)
  · constructor
    intro X
    let B : Pointed := ⟨X.right,X.hom ()⟩
    refine ⟨B,⟨Under.isoMk (Iso.refl X.right) ?_⟩⟩
    ext u
    cases u
    rfl

noncomputable def qPartialEq : PartialFun.{0} ≌ Under (Unit : Type) := by
  have h := qUnderPointed_equiv
  exact partialFunEquivPointed.trans qUnderPointed.asEquivalence

theorem qUnderMonadic {C : Type 1} [Category.{0} C] [Limits.HasBinaryCoproducts C]
    (A : C) : Nonempty (MonadicRightAdjoint (Under.forget A)) := by
  let : Monad.CreatesColimitOfIsSplitPair (Under.forget A) :=
    ⟨fun f g => by infer_instance⟩
  exact ⟨Monad.monadicOfCreatesGSplitCoequalizers (Under.costarAdjForget A)⟩

def claim_70 : Prop :=
  Nonempty (PartialFun.{0} ≌ Under (Unit : Type)) ∧
  Nonempty (PartialFun.{0} ≌ Monad.Algebra (coprodMonad (Unit : Type))) ∧
  Nonempty (MonadicRightAdjoint (Under.forget (Unit : Type))) ∧
  Nonempty (MonadicRightAdjoint (qPartialEq.functor ⋙ Under.forget (Unit : Type)))

theorem prove_claim_70 : claim_70 := by
  refine ⟨⟨qPartialEq⟩,⟨qPartialEq.trans (algebraEquivUnder (Unit : Type)).symm⟩,
    qUnderMonadic (Unit : Type),?_⟩
  let : Monad.CreatesColimitOfIsSplitPair (qPartialEq.functor ⋙ Under.forget (Unit : Type)) :=
    ⟨fun f g => by infer_instance⟩
  exact ⟨Monad.monadicOfCreatesGSplitCoequalizers
    ((Under.costarAdjForget (Unit : Type)).comp qPartialEq.symm.toAdjunction)⟩

def claim_71 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Limits.HasBinaryCoproducts C] (A : C),
    Nonempty (MonadicRightAdjoint (Under.forget A))

theorem prove_claim_71 : claim_71 := fun _ _ _ A => qUnderMonadic A

open CategoryTheory.Limits

noncomputable def qOrdinaryK : Kleisli (coprodMonad (Unit : Type)) ⥤ Under (Unit : Type) where
  obj X := Under.mk (coprod.inl : (Unit : Type) ⟶ Unit ⨿ X.of)
  map {X Y} f := Under.homMk (coprod.desc coprod.inl f.of) (coprod.inl_desc _ _)
  map_id X := by
    apply Under.UnderMorphism.ext
    change coprod.desc (coprod.inl : (Unit : Type) ⟶ Unit ⨿ X.of) coprod.inr = 𝟙 _
    exact coprod.hom_ext (by simp) (by simp)
  map_comp {X Y Z} f g := by
    apply Under.UnderMorphism.ext
    let a : X.of ⟶ Unit ⨿ Y.of := f.of
    let b : Y.of ⟶ Unit ⨿ Z.of := g.of
    change coprod.desc coprod.inl
      (a ≫ coprod.map (𝟙 (Unit : Type)) b ≫ coprod.desc coprod.inl (𝟙 (Unit ⨿ Z.of))) =
        coprod.desc coprod.inl a ≫ coprod.desc coprod.inl b
    rw [coprod.map_desc,Category.id_comp,Category.comp_id]
    exact coprod.hom_ext (by simp) (by simp)

theorem qOrdinaryK_equiv : qOrdinaryK.IsEquivalence := by
  constructor
  · constructor
    intro X Y f g h
    apply Kleisli.hom_ext
    have a := congrArg (fun t => coprod.inr ≫ t.right) h
    change coprod.inr ≫ coprod.desc coprod.inl f.of =
      coprod.inr ≫ coprod.desc coprod.inl g.of at a
    exact (coprod.inr_desc (coprod.inl : (Unit : Type) ⟶ Unit ⨿ Y.of)
      (f.of : X.of ⟶ Unit ⨿ Y.of)).symm.trans
      (a.trans (coprod.inr_desc _ _))
  · constructor
    intro X Y f
    refine ⟨⟨coprod.inr ≫ f.right⟩,?_⟩
    apply Under.UnderMorphism.ext
    change coprod.desc coprod.inl (coprod.inr ≫ f.right) = f.right
    have w : coprod.inl ≫ f.right = coprod.inl := Under.w f
    exact coprod.hom_ext ((coprod.inl_desc _ _).trans w.symm) (coprod.inr_desc _ _)
  · constructor
    intro A
    let : Mono A.hom := (CategoryTheory.mono_iff_injective _).mpr (fun _ _ _ => Subsingleton.elim _ _)
    let X := ↥(Set.range A.hom)ᶜ
    let c : ColimitCocone (pair (Unit : Type) X) :=
      ⟨_,Types.isCoprodOfMono A.hom⟩
    let i : Unit ⨿ X ≅ A.right := colimit.isoColimitCocone c
    refine ⟨Kleisli.mk _ X,⟨Under.isoMk i ?_⟩⟩
    exact colimit.isoColimitCocone_ι_hom c ⟨WalkingPair.left⟩

def claim_72 : Prop :=
  Nonempty (Kleisli (coprodMonad (Unit : Type)) ≌ PartialFun.{0}) ∧
    Nonempty (Kleisli (coprodMonad (Unit : Type)) ≌ Monad.Algebra (coprodMonad (Unit : Type)))

theorem prove_claim_72 : claim_72 := by
  have a := qOrdinaryK_equiv
  exact ⟨⟨qOrdinaryK.asEquivalence.trans qPartialEq.symm⟩,
    ⟨qOrdinaryK.asEquivalence.trans (algebraEquivUnder (Unit : Type)).symm⟩⟩

noncomputable def qToKleisli (Q : Type) [Qnt Q] :
    QKleisli Q ⥤ Kleisli (qAdj Q).toMonad where
  obj X := Kleisli.mk _ ⟨X.obj⟩
  map f := ⟨f⟩
  map_id _ := Kleisli.hom_ext (Subtype.ext rfl)
  map_comp {X Y Z} f g := by
    apply Kleisli.hom_ext
    apply Subtype.ext
    change qDia g.val f.val = qc (qc (qM Q Z.obj) (qT g.val)) f.val
    rw [q_Kleisli]
    rfl

def claim_73 : Prop :=
  ∀ (Q : Type) [Qnt Q], (qToKleisli Q).IsEquivalence ∧
    Nonempty (Kleisli (qAdj Q).toMonad ≌ EMQ Q)

theorem prove_claim_73 : claim_73 := by
  intro Q _
  have a : (qToKleisli Q).IsEquivalence := by
    constructor
    · constructor
      intro X Y f g h
      exact congrArg (fun t => t.of) h
    · constructor
      intro X Y f
      exact ⟨f.of,rfl⟩
    · constructor
      intro X
      exact ⟨⟨X.of.obj⟩,⟨Iso.refl X⟩⟩
  exact ⟨a,⟨(qToKleisli Q).asEquivalence.symm.trans (prove_claim_44 Q).2.1.some⟩⟩

def claim_74 : Prop :=
  ∀ (Q : Type) [Qnt Q],
    Nonempty ((enterQ Q ⋙ qMark Q) ⊣ Under.forget (⟨Unit⟩ : QBase Q)) ∧
    Nonempty (MonadicRightAdjoint (Under.forget (⟨Unit⟩ : QBase Q)))

theorem prove_claim_74 : claim_74 := by
  intro Q _
  have h := (prove_claim_65 Q).1
  let e := (qMark Q).asEquivalence
  let U := Under.forget (⟨Unit⟩ : QBase Q)
  have i : e.inverse ⋙ returnQ Q ≅ U := by
    rw [← (prove_claim_65 Q).2.2.2]
    exact (Functor.associator e.inverse e.functor U).symm ≪≫
      Functor.isoWhiskerRight e.counitIso U ≪≫ Functor.leftUnitor U
  let a := ((qAdj Q).comp e.toAdjunction).ofNatIsoRight i
  let : Monad.CreatesColimitOfIsSplitPair U := ⟨fun f g => by
    unfold U
    infer_instance⟩
  exact ⟨⟨a⟩,⟨Monad.monadicOfCreatesGSplitCoequalizers a⟩⟩

def QPartition {Q X : Type} [Qnt Q] (S : Set (X → Q)) : Prop :=
  (∀ x (s t : S), s ≠ t → s.val x * t.val x = ⊥) ∧
  (∀ x, (⨆ s : S, s.val x) = 1) ∧ (∀ s : S, (⨆ x, s.val x) = 1)

def QOnto {Q X Y : Type} [Qnt Q] (f : QR Q X Y) : Prop :=
  QArrow f ∧ qc f (qs f) = qId Q Y

noncomputable def QCol {Q X Y : Type} [Qnt Q] (f : QR Q X Y) (y : Y) (x : X) : Q :=
  f x y * qs f y x

noncomputable def QParts {Q X Y : Type} [Qnt Q] (f : QR Q X Y) := Set.range (QCol f)

def QEval {Q X : Type} (S : Set (X → Q)) : QR Q X S := fun x t => t.val x

theorem qcolSum {Q X Y : Type} [Qnt Q] {f : QR Q X Y} (h : QArrow f) (x : X) :
    (⨆ y, QCol f y x) = 1 := by
  simpa only [QCol,mul_comm] using q_qMap_diag_iSup h x

theorem qcolOrth {Q X Y : Type} [Qnt Q] (f : QR Q X Y) (x : X) (i j : Y)
    (h : i ≠ j) : QCol f i x * QCol f j x = ⊥ := by
  unfold QCol
  rw [q_mul_four, mul_comm (qs f i x), q_qMap_offDiag_mul_eq_bot f x h, q_bot_mul]

theorem qcolIdem {Q X Y : Type} [Qnt Q] {f : QR Q X Y} (h : QArrow f) (y : Y) (x : X) :
    QCol f y x * QCol f y x = QCol f y x :=
  q_orthJoin_idemp (p := fun i => QCol f i x) (qcolSum h x) (qcolOrth f x) y

theorem qcolTotal {Q X Y : Type} [Qnt Q] {f : QR Q X Y} (h : QOnto f) (y : Y) :
    (⨆ x, QCol f y x) = 1 := by
  change qc f (qs f) y y = 1
  rw [h.2,q_id_self]

theorem qEvalIdem {Q X : Type} [Qnt Q] {S : Set (X → Q)} (h : QPartition S)
    (t : S) (x : X) : QEval S x t * QEval S x t = QEval S x t :=
  q_orthJoin_idemp (p := fun s : S => s.val x) (h.2.1 x) (h.1 x) t

theorem qhoOrth {Q X Y : Type} [Qnt Q] (f : QR Q X Y)
    (h : ∀ x, (⨆ y, f x y) = 1)
    (k : ∀ x y z, y ≠ z → f x y * f x z = ⊥)
    (l : ∀ y, (⨆ x, f x y) = 1) :
    QOnto f ∧ qs f = qo f ∧ QCol f = qo f := by
  have ii (x : X) (y : Y) : f x y * f x y = f x y :=
    q_orthJoin_idemp (h x) (k x) y
  have u : qId Q X ≤ qc (qo f) f := by
    intro x t
    by_cases e : x = t
    · subst t
      rw [q_id_self]
      change 1 ≤ ⨆ y, f x y * f x y
      exact (h x).ge.trans (iSup_mono fun y => (ii x y).ge)
    · rw [q_id_of_ne e]
      exact bot_le
  have v : qc f (qo f) = qId Q Y := by
    funext y z
    by_cases e : y = z
    · subst z
      rw [q_id_self]
      change (⨆ x, f x y * f x y) = 1
      simp only [ii,l]
    · rw [q_id_of_ne e]
      exact le_bot_iff.mp (iSup_le fun x => (k x z y (Ne.symm e)).le)
  have t := (q_rightAdjoint_eq_star u v.le).symm
  refine ⟨⟨⟨qo f,u,v.le⟩,by rw [t,v]⟩,t,?_⟩
  funext y x
  rw [QCol,t]
  exact ii x y

def claim_75 : Prop :=
  ∀ (Q : Type) [Qnt Q] (p q : Q), p ⊔ q = 1 → p * q = ⊥ →
    p * p = p ∧ q * q = q

theorem prove_claim_75 : claim_75 := by
  intro Q _ p q a b
  have f (x y : Q) (h : x ⊔ y = 1) (k : x * y = ⊥) : x * x = x := by
    calc x * x = x * x ⊔ x * y := by rw [k,sup_bot_eq]
         _ = x * (x ⊔ y) := (q_mul_sup ..).symm
         _ = x := by rw [h,mul_one]
  exact ⟨f _ _ a b,f _ _ (by rw [sup_comm,a]) (by rw [mul_comm,b])⟩


def claim_76 : Prop :=
  ∀ (Q X Y : Type) [Qnt Q] (f : QR Q X Y), QOnto f →
    QPartition (QParts f) ∧ Function.Injective (QCol f) ∧
    ∀ y x, QCol f y x * QCol f y x = QCol f y x

theorem prove_claim_76 : claim_76 := by
  intro Q X Y _ f h
  refine ⟨⟨?_,?_,?_⟩,?_,qcolIdem h.1⟩
  · rintro x ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ k
    exact qcolOrth f x i j fun e => k (Subtype.ext (congrArg (QCol f) e))
  · intro x
    refine le_antisymm ?_ ((qcolSum h.1 x).ge.trans ?_)
    · apply iSup_le
      rintro ⟨_,i,rfl⟩
      exact (le_iSup (fun j => QCol f j x) i).trans (qcolSum h.1 x).le
    · exact iSup_le fun i => le_iSup (fun s : QParts f => s.val x)
        ⟨QCol f i,i,rfl⟩
  · rintro ⟨_,i,rfl⟩
    exact qcolTotal h i
  · intro i j e
    by_contra n
    have k : (1 : Q) ≤ ⊥ := by
      refine (qcolTotal h i).ge.trans (iSup_le fun x => ?_)
      exact (qcolIdem h.1 i x).ge.trans ((congrArg (fun v => QCol f i x * v)
        (congrFun e x)).le.trans (qcolOrth f x i j n).le)
    exact q_not_one_le_bot k


def claim_77 : Prop :=
  ∀ (Q X : Type) [Qnt Q] (S : Set (X → Q)), QPartition S →
    QOnto (QEval S) ∧ qs (QEval S) = qo (QEval S) ∧
    ∀ t x, QEval S x t * QEval S x t = QEval S x t

theorem prove_claim_77 : claim_77 := by
  intro Q X _ S h
  have a := qhoOrth (QEval S) h.2.1 h.1 h.2.2
  exact ⟨a.1,a.2.1,qEvalIdem h⟩


def claim_78 : Prop :=
  ∀ (Q X : Type) [Qnt Q] (S : Set (X → Q)), QPartition S → QParts (QEval S) = S

theorem prove_claim_78 : claim_78 := by
  intro Q X _ S h
  rw [QParts,(qhoOrth (QEval S) h.2.1 h.1 h.2.2).2.2]
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro ht
    exact ⟨⟨t,ht⟩,rfl⟩

def qFmat (x y : Bool) : LF1 := if x = y then LF1.p else LF1.q

theorem noGraphRow {Q X Y : Type} [Qnt Q] (f : QR Q X Y)
    (x : X) (h : ∀ y, f x y ≠ 1) : ¬ GraphQ f := by
  rintro ⟨g,rfl⟩
  exact h _ (q_graph_self g x)

def claim_79 : Prop :=
  ∀ (X : Type) [Nonempty X], @IsLean (Set X) (qFrame (Set X)) ↔ ∃ a : X, ∀ x, x = a

theorem prove_claim_79 : claim_79 := by
  intro X _
  let := qFrame (Set X)
  obtain ⟨a⟩ := ‹Nonempty X›
  constructor
  · intro h
    have u : ({a} : Set X) ⊔ ({a} : Set X)ᶜ = (1 : Set X) :=
      sup_compl_eq_top
    have k : ({a} : Set X) * ({a} : Set X)ᶜ = (⊥ : Set X) := inf_compl_eq_bot
    rcases h.1 _ _ u k with e|e
    · exact ⟨a,fun x => (show x ∈ ({a} : Set X) from e.symm ▸
        (show x ∈ (1 : Set X) from Set.mem_univ _))⟩
    · have z : a ∈ ({a} : Set X)ᶜ := e.symm ▸ (show a ∈ (1 : Set X) from Set.mem_univ _)
      exact (z rfl).elim
  · rintro ⟨t,ht⟩
    apply (q_integral_lean_iff (Q := Set X) rfl).mpr
    intro p q j _
    have a1 : t ∈ p ∨ t ∈ q := (show t ∈ p ⊔ q from j.symm ▸ Set.mem_univ t)
    rcases a1 with e|e
    · exact Or.inl (top_le_iff.mp fun u _ => (ht u).symm ▸ e)
    · exact Or.inr (top_le_iff.mp fun u _ => (ht u).symm ▸ e)


def claim_80 : Prop :=
  QArrow (q_pairRel LF1.p LF1.q) ∧ ¬ GraphQ (q_pairRel LF1.p LF1.q) ∧
    QOnto qFmat ∧ ¬ GraphQ qFmat ∧ QCol qFmat = qFmat ∧ QPartition (QParts qFmat)

theorem prove_claim_80 : claim_80 := by
  have a : QOnto qFmat ∧ qs qFmat = qo qFmat ∧ QCol qFmat = qo qFmat := by
    apply qhoOrth
    · intro x
      rw [iSup_bool_eq]
      cases x <;> rfl
    · intro x y z n
      cases x <;> cases y <;> cases z <;> first | rfl | exact (n rfl).elim
    · intro x
      rw [iSup_bool_eq]
      cases x <;> rfl
  refine ⟨q_pairRel_isQMap rfl rfl,q_pairRel_not_isGraph (by decide) (by decide),
    a.1,noGraphRow _ false ?_,a.2.2.trans ?_,(prove_claim_76 _ _ _ _ a.1).1⟩
  · intro y
    cases y <;> decide
  · funext x y
    cases x <;> cases y <;> rfl


def claim_81 : Prop :=
  QArrow (q_pairRel LM3.a ⊥) ∧ ¬ GraphQ (q_pairRel LM3.a ⊥) ∧
    qs (q_pairRel LM3.a ⊥) = qo (q_pairRel LM3.b ⊥) ∧ ¬ QSymm (q_pairRel LM3.a ⊥)

theorem prove_claim_81 : claim_81 := by
  let p := q_pairFun LM3.a ⊥
  let q := q_pairFun LM3.b ⊥
  have k : (⨆ i, p i * q i) = 1 := by
    refine le_antisymm (iSup_le ?_) (le_iSup_of_le TwoQ.left le_rfl)
    intro i
    cases i
    · exact le_rfl
    · exact bot_le
  have d : ∀ i j, i ≠ j → p i * q j = ⊥ := by
    intro i j n
    cases i <;> cases j <;> first | rfl | exact (n rfl).elim
  have e : qs (q_pairRel LM3.a ⊥) = qo (q_pairRel LM3.b ⊥) := by
    funext i x
    exact q_decompRel_star k d i x
  refine ⟨q_decompRel_isQMap k d,q_pairRel_not_isGraph (by decide) q_bot_ne_one,e,?_⟩
  intro h
  have z := congrFun (congrFun (e.symm.trans h) TwoQ.left) OneQ.star
  cases z

def qTripA (i : Fin 3) : Set (Fin 3) :=
  {x | (i = 0 ∧ x = 0) ∨ (i = 1 ∧ x ≠ 0)}

def qTripB (i : Fin 3) : Set (Fin 3) := {i}

def qTripC (i : Fin 3) (b : Bool) : Set (Fin 3) :=
  {x | if b then x ≠ i else x = i}

def qTripD (i j : Fin 3) : Set (Fin 3) :=
  {x | i = j ∨ (x ≠ i ∧ x ≠ j)}

theorem tripUnion {X : Type} (f : X → Set (Fin 3))
    (h : ∀ t, ∃ i, t ∈ f i) : (⨆ i, f i) = ⊤ := by
  ext x
  rw [Set.iSup_eq_iUnion,Set.mem_iUnion]
  exact iff_of_true (h x) (Set.mem_univ x)

def claim_82 : Prop :=
  letI := qFrame (Set (Fin 3))
  QArrow (q_decompRel qTripA) ∧ ¬ GraphQ (q_decompRel qTripA) ∧
  QArrow (q_decompRel qTripB) ∧ ¬ GraphQ (q_decompRel qTripB)

theorem prove_claim_82 : claim_82 := by
  let := qFrame (Set (Fin 3))
  have test (f : Fin 3 → Set (Fin 3)) (a : ∀ x, ∃ i, x ∈ f i)
      (b : ∀ i j, i ≠ j → ∀ x, x ∈ f i → x ∉ f j)
      (c : ∀ i, ∃ x, x ∉ f i) : QArrow (q_decompRel f) ∧ ¬ GraphQ (q_decompRel f) := by
    refine ⟨q_orthJoin_isQMap (tripUnion f a) ?_,q_orthJoin_not_isGraph ?_⟩
    · intro i j hn
      exact le_bot_iff.mp fun x h => (b i j hn x h.1 h.2).elim
    · intro i e
      obtain ⟨x,hx⟩ := c i
      exact hx (e.symm ▸ (show x ∈ (Set.univ : Set (Fin 3)) from Set.mem_univ _))
  have h := test qTripA (by simp only [qTripA,Set.mem_ofPred_eq]; decide)
    (by simp only [qTripA,Set.mem_ofPred_eq]; decide) (by simp only [qTripA,Set.mem_ofPred_eq]; decide)
  exact ⟨h.1,h.2,test qTripB (by simp only [qTripB,Set.mem_singleton_iff]; decide)
    (by simp only [qTripB,Set.mem_singleton_iff]; decide)
    (by simp only [qTripB,Set.mem_singleton_iff]; decide)⟩


def claim_83 : Prop :=
  letI := qFrame (Set (Fin 3))
  QOnto qTripC ∧ ¬ GraphQ qTripC ∧ qc qTripC (qo qTripC) = qId (Set (Fin 3)) Bool ∧
    qc (qo qTripC) qTripC = qTripD ∧ qId (Set (Fin 3)) (Fin 3) ≤ qTripD ∧
    QCol qTripC = qo qTripC ∧ QPartition (QParts qTripC)

theorem prove_claim_83 : claim_83 := by
  let := qFrame (Set (Fin 3))
  have a : ∀ i x, ∃ b, x ∈ qTripC i b := by
    simp only [qTripC,Set.mem_ofPred_eq]
    decide
  have b : ∀ i p q, p ≠ q → ∀ x, x ∈ qTripC i p → x ∉ qTripC i q := by
    simp only [qTripC,Set.mem_ofPred_eq]
    decide
  have c : ∀ j x, ∃ i, x ∈ qTripC i j := by
    simp only [qTripC,Set.mem_ofPred_eq]
    decide
  have d := qhoOrth qTripC (fun i => tripUnion _ (a i))
    (fun i p q n => le_bot_iff.mp fun x h => (b i p q n x h.1 h.2).elim)
    (fun j => tripUnion _ (c j))
  have z : ∀ i j x, (∃ y, x ∈ qTripC j y ∧ x ∈ qTripC i y) ↔ x ∈ qTripD i j := by
    simp only [qTripC,qTripD,Set.mem_ofPred_eq]
    decide
  have e : qc (qo qTripC) qTripC = qTripD := by
    funext i j
    ext x
    unfold qc
    rw [Set.iSup_eq_iUnion,Set.mem_iUnion]
    exact z i j x
  refine ⟨d.1,noGraphRow _ 0 ?_,by rw [← d.2.1,d.1.2],e,?_,d.2.2,
    (prove_claim_76 _ _ _ _ d.1).1⟩
  · intro y he
    have no : ∀ b, ∃ x, x ∉ qTripC 0 b := by
      simp only [qTripC,Set.mem_ofPred_eq]
      decide
    obtain ⟨x,hx⟩ := no y
    exact hx (he.symm ▸ (show x ∈ (Set.univ : Set (Fin 3)) from Set.mem_univ _))
  · rw [← e,← d.2.1]
    exact (q_isQMap_iff_id_le_star_comp qTripC).mp d.1.1

def qVDiag {Q : Type} [Qnt Q] (a b : Q) (x y : Bool) : Q :=
  if x = y then (if x then b else a) else ⊥

theorem qVDiagInv {Q : Type} [Qnt Q] {a b : Q} (k : a * b = 1) :
    qc (qVDiag b a) (qVDiag a b) = qId Q Bool := by
  funext i j
  rw [qc,iSup_bool_eq]
  have k' : b * a = 1 := (mul_comm ..).trans k
  cases i <;> cases j <;>
    simp [qVDiag,qId,q_mul_bot,q_bot_mul,k,k']

theorem qVDiagCol {Q : Type} [Qnt Q] {a b : Q} (k : a * b = 1) (n : a ≠ 1) :
    QOnto (qVDiag a b) ∧ ¬ GraphQ (qVDiag a b) ∧
    qs (qVDiag a b) = qVDiag b a ∧ QCol (qVDiag a b) = qId Q Bool := by
  have u := qVDiagInv k
  have v := qVDiagInv ((mul_comm b a).trans k)
  have w := (q_rightAdjoint_eq_star u.ge v.le).symm
  refine ⟨⟨⟨_,u.ge,v.le⟩,by rw [w,v]⟩,noGraphRow _ false ?_,w,?_⟩
  · intro y
    cases y
    · exact n
    · exact q_bot_ne_one
  · funext i j
    rw [QCol,w]
    have k' : b * a = 1 := (mul_comm ..).trans k
    cases i <;> cases j <;> simp [qVDiag,qId,q_mul_bot,k,k']

def claim_84 : Prop :=
  letI := qExtended
  let a := OrderDual.toDual (((-1 : ℝ) : EReal))
  let b := OrderDual.toDual (((1 : ℝ) : EReal))
  let f := qVDiag a b
  let g := qVDiag b a
  QOnto f ∧ QOnto g ∧ ¬ GraphQ f ∧ ¬ GraphQ g ∧
  qc f g = qId ERealᵒᵈ Bool ∧ qc g f = qId ERealᵒᵈ Bool ∧
  QCol f = qId ERealᵒᵈ Bool ∧ QPartition (QParts f)

theorem prove_claim_84 : claim_84 := by
  let a := OrderDual.toDual (((-1 : ℝ) : EReal))
  let b := OrderDual.toDual (((1 : ℝ) : EReal))
  have k : @HMul.hMul ERealᵒᵈ ERealᵒᵈ ERealᵒᵈ
      (@instHMul ERealᵒᵈ qExtended.toMul) a b = OrderDual.toDual (0 : EReal) := by
    change qPlus (((-1 : ℝ) : EReal)) (((1 : ℝ) : EReal)) = 0
    rw [prove_claim_56.1,neg_add_cancel,EReal.coe_zero]
  have n : a ≠ OrderDual.toDual (0 : EReal) := by
    change (((-1 : ℝ) : EReal)) ≠ 0
    norm_num
  have m : b ≠ OrderDual.toDual (0 : EReal) := by
    change (((1 : ℝ) : EReal)) ≠ 0
    norm_num
  have k' := (@mul_comm ERealᵒᵈ qExtended.toCommMagma b a).trans k
  have f := @qVDiagCol _ qExtended a b k n
  have g := @qVDiagCol _ qExtended b a k' m
  exact ⟨f.1,g.1,f.2.1,g.2.1,@qVDiagInv _ qExtended b a k',
    @qVDiagInv _ qExtended a b k, f.2.2.2, (@prove_claim_76 _ _ _ qExtended _ f.1).1⟩

def claim_85 : Prop :=
  ¬ Nonempty (Kleisli (coprodMonad (Bool : Type)) ≌
    Monad.Algebra (coprodMonad (Bool : Type)))

theorem prove_claim_85 : claim_85 := by
  rintro ⟨e⟩
  let j := e.trans (algebraEquivUnder (Bool : Type))
  let T := coprodMonad (Bool : Type)
  let : HasTerminal (Kleisli T) := hasTerminal_of_equivalence j.functor
  let W := ⊤_ (Kleisli T)
  let X := Kleisli.mk T (Bool : Type)
  let k := TypeCat.ofHom (fun _ : Bool => false)
  let i : (Bool : Type) ⟶ (Bool : Type) ⨿ W.of := coprod.inl
  let r : (Bool : Type) ⨿ W.of ⟶ (Bool : Type) :=
    coprod.desc (𝟙 _) (TypeCat.ofHom fun _ => false)
  have h : i ≫ r = 𝟙 _ := coprod.inl_desc _ _
  have f : (⟨i⟩ : X ⟶ W) = ⟨k ≫ i⟩ := (terminalIsTerminal (C := Kleisli T)).hom_ext (Y := X) _ _
  have g : i = k ≫ i := congrArg (fun z : X ⟶ W => z.of) f
  have u := congrArg (fun z => z ≫ r) g
  simp only [Category.assoc,h,Category.comp_id] at u
  have v := congrArg (fun z => z true) u
  cases v


def claim_86 : Prop :=
  ∀ (Q X Y Z : Type) [Qnt Q] [Fintype X] [Fintype Y] [Fintype Z]
    (f : QR Q X Y) (g : QR Q Y Z),
    (Matrix.of fun z x => qc g f x z) =
      (Matrix.of fun z x => ⨆ y, (Matrix.of fun i j => g j i) z y *
        (Matrix.of fun i j => f j i) y x)

theorem prove_claim_86 : claim_86 := fun _ _ _ _ _ _ _ _ _ _ => rfl

end Audit.A5553
