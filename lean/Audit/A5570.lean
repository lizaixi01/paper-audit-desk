import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5570

class DQ (Q : Type) extends CompleteLattice Q, Monoid Q where
  ql : Q → Q → Q
  qr : Q → Q → Q
  la : ∀ a b c : Q, a * b ≤ c ↔ a ≤ ql c b
  ra : ∀ a b c : Q, a * b ≤ c ↔ b ≤ qr a c

open DQ

variable {Q : Type} [DQ Q] {a b c d e p q r t m : Q}

def QComm (Q : Type) [DQ Q] : Prop := ∀ a b : Q, a * b = b * a

def QInt (Q : Type) [DQ Q] : Prop := (1 : Q) = ⊤

def QDiv (Q : Type) [DQ Q] : Prop :=
  ∀ {a p : Q}, a ≤ p → ql a p * p = a ∧ p * qr p a = a

def QMV (Q : Type) [DQ Q] : Prop :=
  QComm Q ∧ ∀ a b : Q, qr (qr a b) b = a ⊔ b

def QFrame (Q : Type) [DQ Q] : Prop := ∀ a b : Q, a * b = a ⊓ b

structure QInv (Q : Type) [DQ Q] where
  u : Q ≃o Q
  unit : u 1 = 1
  rev : ∀ a b : Q, u (a * b) = u b * u a
  inv : Function.Involutive u

def Cyc (m : Q) : Prop := ∀ p : Q, ql m p = qr p m

def DualQ (m : Q) : Prop := ∀ p : Q, qr (ql m p) m = p ∧ ql m (qr p m) = p

def QGir (Q : Type) [DQ Q] : Prop := ∃ m : Q, Cyc m ∧ DualQ m

def QA (p q d : Q) : Prop := ql d p * p = d ∧ q * qr q d = d

def QB (p q b : Q) : Prop := ql p (qr b p) = b ∧ qr (ql q b) q = b

def QD (p q d : Q) : Prop := QA p q d ∧ d ≤ p ⊓ q

def QK (p q b : Q) : Prop := QB p q b ∧ p ⊔ q ≤ b

def dc (q e d : Q) := ql e q * d

def bc (q c b : Q) := ql b (qr c q)

def QSim {X : Type} (s : QInv Q) (f : X → X → Q) : Prop :=
  (∀ x y, f x y ≤ f x x ⊓ f y y) ∧
  (∀ x y, QA (f x x) (f y y) (f x y)) ∧
  (∀ x y, f x y = s.u (f y x)) ∧
  (∀ x y z, dc (f y y) (f y z) (f x y) = f y z * qr (f y y) (f x y) ∧
    dc (f y y) (f y z) (f x y) ≤ f x z)

def QDis {X : Type} (s : QInv Q) (f : X → X → Q) : Prop :=
  (∀ x y, f x x ⊔ f y y ≤ f x y) ∧
  (∀ x y, QB (f x x) (f y y) (f x y)) ∧
  (∀ x y, f x y = s.u (f y x)) ∧
  (∀ x y z, bc (f y y) (f y z) (f x y) = qr (ql (f y y) (f x y)) (f y z) ∧
    f x z ≤ bc (f y y) (f y z) (f x y))

theorem qlgc (b : Q) : GaloisConnection (fun a : Q => a * b) (fun c => ql c b) :=
  fun a c => la a b c

theorem qrgc (a : Q) : GaloisConnection (fun b : Q => a * b) (qr a) :=
  fun b c => ra a b c

theorem qlm {a b : Q} (c : Q) (h : a ≤ b) : a * c ≤ b * c := (qlgc c).monotone_l h

theorem qrm (a : Q) {b c : Q} (h : b ≤ c) : a * b ≤ a * c := (qrgc a).monotone_l h

theorem qle (a b : Q) : ql a b * b ≤ a := (la ..).mpr le_rfl

theorem qre (a b : Q) : a * qr a b ≤ b := (ra ..).mpr le_rfl

theorem qla (a : Q) (h : b ≤ c) : ql a c ≤ ql a b :=
  (la ..).mp ((qrm _ h).trans (qle ..))

theorem qra (a : Q) (h : b ≤ c) : qr c a ≤ qr b a :=
  (ra ..).mp ((qlm _ h).trans (qre ..))

theorem qlmul (a b c : Q) : ql c (a * b) = ql (ql c b) a := by
  apply eq_of_forall_le_iff
  intro x
  rw [← la, ← la, ← la, mul_assoc]

theorem qrmul (a b c : Q) : qr (a * b) c = qr b (qr a c) := by
  apply eq_of_forall_le_iff
  intro x
  rw [← ra, ← ra, ← ra, mul_assoc]

theorem qlr (a b c : Q) : ql (qr a c) b = qr a (ql c b) := by
  apply eq_of_forall_le_iff
  intro x
  rw [← la, ← ra, ← ra, ← la, mul_assoc]

theorem qlone (a : Q) : ql a 1 = a := by
  apply eq_of_forall_le_iff
  intro x
  rw [← la, mul_one]

theorem qrone (a : Q) : qr 1 a = a := by
  apply eq_of_forall_le_iff
  intro x
  rw [← ra, one_mul]

theorem qcy (h : QComm Q) (a : Q) : Cyc a := by
  intro b
  apply eq_of_forall_le_iff
  intro x
  rw [← la, ← ra, h x b]

theorem qdint (h : QDiv Q) : QInt Q := by
  have hh := (h (show (1 : Q) ≤ ⊤ from le_top)).1
  apply le_antisymm le_top
  calc (⊤ : Q) = 1 * ⊤ := (one_mul _).symm
       _ = ql 1 ⊤ * ⊤ * ⊤ := by rw [hh]
       _ = ql 1 ⊤ * (⊤ * ⊤) := mul_assoc ..
       _ ≤ ql 1 ⊤ * ⊤ := qrm _ le_top
       _ = 1 := hh

theorem qoneL (p : Q) : 1 ≤ ql p p := (la ..).mp (le_of_eq (one_mul _))

theorem qoneR (p : Q) : 1 ≤ qr p p := (ra ..).mp (le_of_eq (mul_one _))

theorem qBotL (p : Q) : ⊥ * p = ⊥ := le_antisymm ((la ..).mpr bot_le) bot_le

theorem qBotR (p : Q) : p * ⊥ = ⊥ := le_antisymm ((ra ..).mpr bot_le) bot_le

theorem qturnL (s : QInv Q) (p q : Q) : s.u (ql p q) = qr (s.u q) (s.u p) := by
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨x, rfl⟩ := s.u.surjective x
  rw [s.u.le_iff_le, ← la, ← ra, ← s.rev, s.u.le_iff_le]

theorem qturnR (s : QInv Q) (p q : Q) : s.u (qr p q) = ql (s.u q) (s.u p) := by
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨x, rfl⟩ := s.u.surjective x
  rw [s.u.le_iff_le, ← la, ← ra, ← s.rev, s.u.le_iff_le]

def trivI (h : QComm Q) : QInv Q where
  u := OrderIso.refl _
  unit := rfl
  rev := h
  inv _ := rfl

theorem qabsL (h : QInt Q) (a b : Q) : a * b ≤ b := by
  have h' : a ≤ 1 := h.symm ▸ (show a ≤ (⊤ : Q) from le_top)
  exact (qlm b h').trans_eq (one_mul b)

theorem qabsR (h : QInt Q) (a b : Q) : a * b ≤ a := by
  have h' : b ≤ 1 := h.symm ▸ (show b ≤ (⊤ : Q) from le_top)
  exact (qrm a h').trans_eq (mul_one a)

theorem qbl (a b : Q) : b ≤ ql a (qr b a) := (la ..).mp (qre ..)

theorem qbr (a b : Q) : b ≤ qr (ql a b) a := (ra ..).mp (qle ..)

theorem qtril (a b : Q) : ql a (qr (ql a b) a) = ql a b :=
  le_antisymm (qla _ (qbr ..)) (qbl ..)

theorem qtrir (a b : Q) : qr (ql a (qr b a)) a = qr b a :=
  le_antisymm (qra _ (qbl ..)) (qbr ..)

def claim_1 : Prop :=
  ∀ (T : Type) [DQ T] (a b c : T) (I : Type) (f : I → T),
    a * (⨆ i, f i) = ⨆ i, a * f i ∧ (⨆ i, f i) * b = ⨆ i, f i * b ∧
    ql c b = sSup {x : T | x * b ≤ c} ∧ qr a c = sSup {x : T | a * x ≤ c} ∧
    (a * b ≤ c ↔ a ≤ ql c b) ∧ (a * b ≤ c ↔ b ≤ qr a c)

theorem prove_claim_1 : claim_1 := by
  intro T _ a b c I f
  exact ⟨(qrgc a).l_iSup, (qlgc b).l_iSup,
    le_antisymm (le_sSup (show ql c b ∈ {x : T | x * b ≤ c} from qle ..))
      (sSup_le fun _ hx => (la ..).mp hx),
    le_antisymm (le_sSup (show qr a c ∈ {x : T | a * x ≤ c} from qre ..))
      (sSup_le fun _ hx => (ra ..).mp hx), la .., ra ..⟩


def claim_2 : Prop :=
  ∀ (T : Type) [DQ T], QDiv T → QInt T

theorem prove_claim_2 : claim_2 := fun _ _ h => qdint h


def claim_3 : Prop :=
  ∀ (T : Type) [DQ T] (s : QInv T) (p q : T) (I : Type) (f : I → T),
    s.u (ql p q) = qr (s.u q) (s.u p) ∧ s.u 1 = 1 ∧
    s.u ⊤ = ⊤ ∧ s.u ⊥ = ⊥ ∧ s.u (⨆ i, f i) = ⨆ i, s.u (f i)

theorem prove_claim_3 : claim_3 := fun _ _ s p q _ f => ⟨qturnL s p q, s.unit, s.u.map_top, s.u.map_bot, s.u.map_iSup f⟩


def claim_4 : Prop :=
  ∀ (T : Type) [DQ T], QComm T → (∀ a b : T, ql b a = qr a b) ∧ ∃ s : QInv T, ∀ a, s.u a = a

theorem prove_claim_4 : claim_4 := fun _ _ h => ⟨fun a b => qcy h b a, trivI h, fun _ => rfl⟩

theorem qDJ (h : QA p q d) (k : QA q r e) :
    dc q e d = e * qr q d := by
  calc dc q e d = ql e q * (q * qr q d) := congrArg (ql e q * ·) h.2.symm
       _ = e * qr q d := by rw [← mul_assoc,k.1]

theorem qBJ (h : QB p q b) (k : QB q r c) :
    bc q c b = qr (ql q b) c := by
  apply eq_of_forall_le_iff
  intro t
  rw [bc,← la,← ra]
  calc t * qr c q ≤ b ↔ t * qr c q ≤ qr (ql q b) q := by rw [h.2]
       _ ↔ ql q b * t ≤ ql q (qr c q) := by rw [← ra,← la,mul_assoc]
       _ ↔ ql q b * t ≤ c := by rw [k.1]

theorem qdf (a p : Q) : ql (a * p) p * p = a * p :=
  le_antisymm (qle ..) (qlm _ ((la ..).mp le_rfl))

theorem qdg (q a : Q) : q * qr q (q * a) = q * a :=
  le_antisymm (qre ..) (qrm _ ((ra ..).mp le_rfl))

theorem qdi (p : Q) : QA p p p := by
  constructor
  · simpa only [one_mul] using qdf 1 p
  · simpa only [mul_one] using qdg p 1

theorem qbi (p : Q) : QB p p p := by
  constructor
  · simpa only [qlone] using qtril p 1
  · simpa only [qrone] using qtrir p 1

theorem qdsu {I : Type} {f : I → Q} (h : ∀ i, QA p q (f i)) : QA p q (⨆ i, f i) := by
  constructor
  · refine le_antisymm (qle ..) (iSup_le fun i => ?_)
    exact (h i).1.ge.trans (qlm p ((qlgc p).monotone_u (le_iSup f i)))
  · refine le_antisymm (qre ..) (iSup_le fun i => ?_)
    exact (h i).2.ge.trans (qrm q ((qrgc q).monotone_u (le_iSup f i)))

theorem qbin {I : Type} {f : I → Q} (h : ∀ i, QB p q (f i)) : QB p q (⨅ i, f i) := by
  constructor
  · exact le_antisymm (le_iInf fun i =>
      (qla p (qra p (iInf_le f i))).trans_eq (h i).1) (qbl ..)
  · exact le_antisymm (le_iInf fun i =>
      (qra q (qla q (iInf_le f i))).trans_eq (h i).2) (qbr ..)

theorem qdinv (s : QInv Q) (h : QA p q d) : QA (s.u q) (s.u p) (s.u d) := by
  constructor
  · rw [← qturnR,← s.rev,h.2]
  · rw [← qturnL,← s.rev,h.1]

theorem qbinv (s : QInv Q) (h : QB p q b) : QB (s.u q) (s.u p) (s.u b) := by
  constructor
  · rw [← qturnL,← qturnR,h.2]
  · rw [← qturnR,← qturnL,h.1]

theorem qdc (h : QA p q d) (k : QA q r e) : QA p r (dc q e d) := by
  constructor
  · have w : dc q e d = ql e q * ql d p * p := by rw [mul_assoc,h.1,dc]
    rw [w,qdf]
  · have w : dc q e d = r * (qr r e * qr q d) := by rw [← mul_assoc,k.2,qDJ h k]
    rw [w,qdg]

theorem qbc (h : QB p q b) (k : QB q r c) : QB p r (bc q c b) := by
  constructor
  · have w : bc q c b = ql p (qr c q * qr b p) := by rw [qlmul,h.1,bc]
    rw [w,qtril]
  · have w : bc q c b = qr (ql r c * ql q b) r := by rw [qrmul,k.2,qBJ h k]
    rw [w,qtrir]

theorem qdac (h : QA p q d) (k : QA q r e) (j : QA r t a) :
    dc r a (dc q e d) = dc q (dc r a e) d := by
  rw [qDJ h (qdc k j),qDJ h k,dc,dc,mul_assoc]

theorem qbac (h : QB p q b) (k : QB q r c) (j : QB r t a) :
    bc r a (bc q c b) = bc q (bc r a c) b := by
  rw [qBJ h (qbc k j),qBJ h k,bc,bc,qlr]

theorem qdJ (h : QD p q d) (k : QD q r e) : QD p r (dc q e d) := by
  have w : dc q e d ≤ d := by
    rw [qDJ h.1 k.1]
    exact (qlm _ (le_inf_iff.mp k.2).1).trans_eq h.1.2
  have v : dc q e d ≤ e :=
    (qrm (ql e q) (le_inf_iff.mp h.2).2).trans (qle ..)
  exact ⟨qdc h.1 k.1,le_inf (w.trans (le_inf_iff.mp h.2).1)
    (v.trans (le_inf_iff.mp k.2).2)⟩

theorem qbJ (h : QK p q b) (k : QK q r c) : QK p r (bc q c b) := by
  have w : b ≤ bc q c b := by
    calc b = bc q q b := by rw [qBJ h.1 (qbi q),h.1.2]
         _ ≤ bc q c b := qla b (qra q (sup_le_iff.mp k.2).1)
  have v : c ≤ bc q c b := by
    rw [qBJ h.1 k.1]
    calc c = qr (ql q q) c := by rw [← qBJ (qbi q) k.1,bc,k.1.1]
         _ ≤ _ := qra c (qla q (sup_le_iff.mp h.2).2)
  exact ⟨qbc h.1 k.1,sup_le ((sup_le_iff.mp h.2).1.trans w)
    ((sup_le_iff.mp k.2).2.trans v)⟩

theorem qdsm (h : QInt Q) (k : QA p q d) : d ≤ p ⊓ q :=
  le_inf (k.1.ge.trans (qabsL h ..)) (k.2.ge.trans (qabsR h ..))

theorem qksm (h : QInt Q) (k : QB p q b) : p ⊔ q ≤ b :=
  sup_le (((la ..).mp (qabsR h p (qr b p))).trans_eq k.1)
    (((ra ..).mp (qabsL h (ql q b) q)).trans_eq k.2)

theorem qddiv (h : QDiv Q) (k : d ≤ p ⊓ q) : QD p q d :=
  ⟨⟨(h (le_inf_iff.mp k).1).1,(h (le_inf_iff.mp k).2).2⟩,k⟩

theorem qfcomm (h : QFrame Q) : QComm Q := by
  intro x y
  rw [h,h,inf_comm]

theorem qfdiv (h : QFrame Q) : QDiv Q := by
  intro a p w
  have f : a * p = a := (h a p).trans (inf_eq_left.mpr w)
  have g : p * a = a := (h p a).trans (inf_eq_right.mpr w)
  exact ⟨le_antisymm (qle ..) (f.ge.trans (qlm p ((la ..).mp f.le))),
    le_antisymm (qre ..) (g.ge.trans (qrm p ((ra ..).mp g.le)))⟩

theorem qfdc (h : QFrame Q) (k : QD p q d) (l : QD q r e) :
    dc q e d = d ⊓ e := by
  have a : d ≤ q := (le_inf_iff.mp k.2).2
  have w := l.1.1
  rw [h] at w
  rw [dc,h,inf_comm]
  calc d ⊓ ql e q = (d ⊓ q) ⊓ ql e q := by rw [inf_eq_left.mpr a]
       _ = d ⊓ e := by rw [inf_assoc,inf_comm q,w]

theorem qdul (h : QA p q d) : dc p d p = d ∧ dc q q d = d :=
  ⟨h.1,(qDJ h (qdi q)).trans h.2⟩

theorem qbul (h : QB p q b) : bc p b p = b ∧ bc q q b = b :=
  ⟨h.1,(qBJ h (qbi q)).trans h.2⟩

theorem qdSum {I : Type} (q e : Q) (f : I → Q) :
    dc q e (⨆ i, f i) = ⨆ i, dc q e (f i) := (qrgc (ql e q)).l_iSup

theorem qbSum {I : Type} (q c : Q) (f : I → Q) :
    bc q c (⨅ i, f i) = ⨅ i, bc q c (f i) := (qlgc (qr c q)).u_iInf

theorem qdSuR {I : Type} {f : I → Q} (h : QA p q d) (k : ∀ i, QA q r (f i)) :
    dc q (⨆ i, f i) d = ⨆ i, dc q (f i) d := by
  rw [qDJ h (qdsu k)]
  exact ((qlgc (qr q d)).l_iSup (f := f)).trans (iSup_congr fun i => (qDJ h (k i)).symm)

theorem qbSuR {I : Type} {f : I → Q} (h : QB p q b) (k : ∀ i, QB q r (f i)) :
    bc q (⨅ i, f i) b = ⨅ i, bc q (f i) b := by
  rw [qBJ h (qbin k)]
  exact ((qrgc (ql q b)).u_iInf (f := f)).trans (iInf_congr fun i => (qBJ h (k i)).symm)

def claim_5 : Prop :=
  ∀ (T : Type) [DQ T] (p q : T), QA p q ⊥ ∧ QA q q q ∧
    (∀ (I : Type) (f : I → T), (∀ i, QA p q (f i)) → QA p q (⨆ i, f i)) ∧
    ∀ (s : QInv T) (a : T), QA p q a → QA (s.u q) (s.u p) (s.u a)

theorem prove_claim_5 : claim_5 := fun _ _ _ q => ⟨⟨le_bot_iff.mp (qle ..),le_bot_iff.mp (qre ..)⟩,qdi q,
    fun _ _ h => qdsu h,fun s _ h => qdinv s h⟩


def claim_6 : Prop :=
  ∀ (T : Type) [DQ T] (p q r t d e a : T),
    (QA p q d → QA q r e →
      dc q e d = e * qr q d ∧ QA p r (dc q e d) ∧ dc p d p = d ∧ dc q q d = d ∧
      (QA r t a → dc r a (dc q e d) = dc q (dc r a e) d)) ∧
    ∀ (I : Type) (f : I → T),
      dc q e (⨆ i, f i) = ⨆ i, dc q e (f i) ∧
      (QA p q d → (∀ i, QA q r (f i)) → dc q (⨆ i, f i) d = ⨆ i, dc q (f i) d)

theorem prove_claim_6 : claim_6 := fun _ _ _ q _ _ _ e _ => ⟨fun h k =>
    ⟨qDJ h k,qdc h k,(qdul h).1,(qdul h).2,qdac h k⟩,
    fun _ f => ⟨qdSum q e f,fun h k => qdSuR h k⟩⟩


def claim_7 : Prop :=
  ∀ (T : Type) [DQ T] (p q : T), QB p q ⊤ ∧ QB q q q ∧
    (∀ (I : Type) (f : I → T), (∀ i, QB p q (f i)) → QB p q (⨅ i, f i)) ∧
    ∀ (s : QInv T) (a : T), QB p q a → QB (s.u q) (s.u p) (s.u a)

theorem prove_claim_7 : claim_7 := fun _ _ _ q => ⟨⟨top_le_iff.mp (qbl ..),top_le_iff.mp (qbr ..)⟩,qbi q,
    fun _ _ h => qbin h,fun s _ h => qbinv s h⟩


def claim_8 : Prop :=
  ∀ (T : Type) [DQ T] (p q r t b c a : T),
    (QB p q b → QB q r c →
      bc q c b = qr (ql q b) c ∧ QB p r (bc q c b) ∧ bc p b p = b ∧ bc q q b = b ∧
      (QB r t a → bc r a (bc q c b) = bc q (bc r a c) b)) ∧
    ∀ (I : Type) (f : I → T),
      bc q c (⨅ i, f i) = ⨅ i, bc q c (f i) ∧
      (QB p q b → (∀ i, QB q r (f i)) → bc q (⨅ i, f i) b = ⨅ i, bc q (f i) b)

theorem prove_claim_8 : claim_8 := fun _ _ _ q _ _ _ c _ => ⟨fun h k =>
    ⟨qBJ h k,qbc h k,(qbul h).1,(qbul h).2,qbac h k⟩,
    fun _ f => ⟨qbSum q c f,fun h k => qbSuR h k⟩⟩


def claim_9 : Prop :=
  ∀ (T : Type) [DQ T] (p q r d e : T) (I : Type) (f : I → T),
    QD p p p ∧ QK p p p ∧
    (QD p q d → QD q r e → QD p r (dc q e d)) ∧
    (QK p q d → QK q r e → QK p r (bc q e d)) ∧
    ((∀ i, QD p q (f i)) → QD p q (⨆ i, f i)) ∧
    ((∀ i, QK p q (f i)) → QK p q (⨅ i, f i)) ∧
    (QInt T → (QA p q d ↔ QD p q d) ∧ (QB p q d ↔ QK p q d)) ∧
    (QDiv T → (QA p q d ↔ d ≤ p ⊓ q))

theorem prove_claim_9 : claim_9 := by
  intro T _ p q r d e I f
  exact ⟨⟨qdi p,le_inf le_rfl le_rfl⟩,⟨qbi p,sup_le le_rfl le_rfl⟩,
    fun h k => qdJ h k,fun h k => qbJ h k,
    fun h => ⟨qdsu (fun i => (h i).1),iSup_le fun i => (h i).2⟩,
    fun h => ⟨qbin (fun i => (h i).1),le_iInf fun i => (h i).2⟩,
    fun h => ⟨⟨fun k => ⟨k,qdsm h k⟩,And.left⟩,⟨fun k => ⟨k,qksm h k⟩,And.left⟩⟩,
    fun h => ⟨fun k => qdsm (qdint h) k,fun k => (qddiv h k).1⟩⟩

def QEnr {Q X : Type} (H : Q → Q → Q → Prop) (C : Q → Q → Q → Q)
    (le : Q → Q → Prop) (u : X → Q) (f : X → X → Q) : Prop :=
  (∀ x y, H (u x) (u y) (f x y)) ∧ (∀ x, le (u x) (f x x)) ∧
  (∀ x y z, le (C (u y) (f y z) (f x y)) (f x z))

def QFtor {Q X Y : Type} (le : Q → Q → Prop) (u : X → Q) (f : X → X → Q)
    (v : Y → Q) (g : Y → Y → Q) (F : X → Y) : Prop :=
  (∀ x, u x = v (F x)) ∧ ∀ x y, le (f x y) (g (F x) (F y))

def QSym {X : Type} (s : QInv Q) (f : X → X → Q) : Prop :=
  ∀ x y, f x y = s.u (f y x)

def QDiag {X : Type} (f : X → X → Q) (x : X) := f x x

def ED {X : Type} (u : X → Q) (f : X → X → Q) := QEnr QD dc (· ≤ ·) u f

def EB {X : Type} (u : X → Q) (f : X → X → Q) := QEnr QK bc (· ≥ ·) u f

theorem qtagD {X : Type} {u : X → Q} {f : X → X → Q} (h : ED u f) :
    u = QDiag f := by
  funext x
  exact le_antisymm (h.2.1 x) ((h.1 x x).2.trans inf_le_left)

theorem qtagB {X : Type} {u : X → Q} {f : X → X → Q} (h : EB u f) :
    u = QDiag f := by
  funext x
  exact le_antisymm (le_sup_left.trans (h.1 x x).2) (h.2.1 x)

theorem qsimD {X : Type} {s : QInv Q} {f : X → X → Q} :
    QSim s f ↔ ED (QDiag f) f ∧ QSym s f := by
  constructor
  · rintro ⟨p,h,k,l⟩
    exact ⟨⟨fun x y => ⟨h x y,p x y⟩,fun _ => le_rfl,fun x y z => (l x y z).2⟩,k⟩
  · rintro ⟨⟨a,_,c⟩,d⟩
    exact ⟨fun x y => (a x y).2,fun x y => (a x y).1,d,
      fun x y z => ⟨qDJ (a x y).1 (a y z).1,c x y z⟩⟩

theorem qdisB {X : Type} {s : QInv Q} {f : X → X → Q} :
    QDis s f ↔ EB (QDiag f) f ∧ QSym s f := by
  constructor
  · rintro ⟨p,h,k,l⟩
    exact ⟨⟨fun x y => ⟨h x y,p x y⟩,fun _ => le_rfl,fun x y z => (l x y z).2⟩,k⟩
  · rintro ⟨⟨a,_,c⟩,d⟩
    exact ⟨fun x y => (a x y).2,fun x y => (a x y).1,d,
      fun x y z => ⟨qBJ (a x y).1 (a y z).1,c x y z⟩⟩

theorem qsymR {X : Type} {s : QInv Q} {f : X → X → Q}
    (h : QSym s f) (x y : X) : s.u (f x y) = f y x := (h y x).symm

theorem qdsides {X : Type} {s : QInv Q} {f : X → X → Q} (h : QSym s f)
    (k : ∀ x y, f x y = ql (f x y) (f x x) * f x x) (x y : X) :
    QA (f x x) (f y y) (f x y) := by
  have a := congrArg s.u (k y x)
  rw [s.rev,qturnL,qsymR h,qsymR h] at a
  exact ⟨(k x y).symm,a.symm⟩

theorem qbsides {X : Type} {s : QInv Q} {f : X → X → Q} (h : QSym s f)
    (k : ∀ x y, f x y = ql (f x x) (qr (f x y) (f x x))) (x y : X) :
    QB (f x x) (f y y) (f x y) := by
  have a := congrArg s.u (k y x)
  rw [qturnL,qturnR,qsymR h,qsymR h] at a
  exact ⟨(k x y).symm,a.symm⟩

theorem qsimDiv {X : Type} (k : QDiv Q) (s : QInv Q) (f : X → X → Q) :
    QSim s f ↔ (∀ x y, f x y ≤ f x x ⊓ f y y) ∧ QSym s f ∧
      ∀ x y z, dc (f y y) (f y z) (f x y) ≤ f x z := by
  constructor
  · rintro ⟨a,_,c,d⟩
    exact ⟨a,c,fun x y z => (d x y z).2⟩
  · rintro ⟨a,c,d⟩
    exact qsimD.mpr ⟨⟨fun x y => qddiv k (a x y),fun _ => le_rfl,d⟩,c⟩

theorem qsimFr {X : Type} (k : QFrame Q) (f : X → X → Q) :
    QSim (trivI (qfcomm k)) f ↔ (∀ x y, f x y = f y x) ∧
    ∀ x y z, f y z ⊓ f x y ≤ f x z := by
  rw [qsimDiv (qfdiv k)]
  have tr (a : ∀ x y, f x y ≤ f x x ⊓ f y y) (x y z : X) :
      dc (f y y) (f y z) (f x y) = f y z ⊓ f x y :=
    (qfdc k (qddiv (qfdiv k) (a x y)) (qddiv (qfdiv k) (a y z))).trans (inf_comm ..)
  constructor
  · rintro ⟨a,c,d⟩
    exact ⟨c,fun x y z => (tr a x y z).ge.trans (d x y z)⟩
  · rintro ⟨c,d⟩
    have a (x y : X) : f x y ≤ f x x ⊓ f y y := by
      have u := d x y x
      have v := d y x y
      rw [c y x,inf_idem] at u v
      exact le_inf u v
    exact ⟨a,c,fun x y z => (tr a x y z).le.trans (d x y z)⟩

def claim_10 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T),
    (QSim s f ↔ (∀ x y, f x y ≤ f x x ⊓ f y y) ∧ QSym s f ∧
      (∀ x y, f x y = ql (f x y) (f x x) * f x x) ∧
      ∀ x y z, ql (f y z) (f y y) * f x y ≤ f x z) ∧
    (QSim s f → ∀ x, s.u (f x x) = f x x)

theorem prove_claim_10 : claim_10 := by
  intro T X _ s f
  refine ⟨⟨?_,?_⟩,fun h x => (h.2.2.1 x x).symm⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,c,fun x y => (b x y).1.symm,fun x y z => (d x y z).2⟩
  · rintro ⟨a,c,b,d⟩
    exact qsimD.mpr ⟨⟨fun x y => ⟨qdsides c b x y,a x y⟩,fun _ => le_rfl,d⟩,c⟩


def claim_11 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T),
    (QDis s f ↔ (∀ x y, f x x ⊔ f y y ≤ f x y) ∧ QSym s f ∧
      (∀ x y, f x y = ql (f x x) (qr (f x y) (f x x))) ∧
      ∀ x y z, f x z ≤ ql (f x y) (qr (f y z) (f y y))) ∧
    (QDis s f → ∀ x, s.u (f x x) = f x x)

theorem prove_claim_11 : claim_11 := by
  intro T X _ s f
  refine ⟨⟨?_,?_⟩,fun h x => (h.2.2.1 x x).symm⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,c,fun x y => (b x y).1.symm,fun x y z => (d x y z).2⟩
  · rintro ⟨a,c,b,d⟩
    exact qdisB.mpr ⟨⟨fun x y => ⟨qbsides c b x y,a x y⟩,fun _ => le_rfl,d⟩,c⟩


def claim_12 : Prop :=
  ∀ (T X : Type) [DQ T], QDiv T → ∀ (s : QInv T) (f : X → X → T),
    (∀ p q d : T, QA p q d ↔ d ≤ p ⊓ q) ∧
    (QSim s f ↔ (∀ x y, f x y ≤ f x x ⊓ f y y) ∧ QSym s f ∧
      ∀ x y z, dc (f y y) (f y z) (f x y) ≤ f x z)

theorem prove_claim_12 : claim_12 := fun _ _ _ h s f => ⟨fun _ _ _ => ⟨fun k => qdsm (qdint h) k,
    fun k => (qddiv h k).1⟩,qsimDiv h s f⟩


def claim_13 : Prop :=
  ∀ (T X : Type) [DQ T] (h : QFrame T) (f : X → X → T),
    QSim (trivI (qfcomm h)) f ↔ (∀ x y, f x y = f y x) ∧
      ∀ x y z, f y z ⊓ f x y ≤ f x z

theorem prove_claim_13 : claim_13 := fun _ _ _ h f => qsimFr h f


def claim_14 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T),
    (QSim s f ↔ ∃ u, ED u f ∧ QSym s f) ∧
    ∀ u, ED u f → u = QDiag f ∧ (QSym s f → ∀ x, s.u (u x) = u x)

theorem prove_claim_14 : claim_14 := by
  intro T X _ s f
  refine ⟨⟨fun h => ⟨QDiag f,qsimD.mp h⟩,?_⟩,fun u h => ⟨qtagD h,?_⟩⟩
  · rintro ⟨u,h,k⟩
    rw [qtagD h] at h
    exact qsimD.mpr ⟨h,k⟩
  · rw [qtagD h]
    exact fun k x => qsymR k x x


def claim_15 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T),
    (QDis s f ↔ ∃ u, EB u f ∧ QSym s f) ∧
    ∀ u, EB u f → u = QDiag f ∧ (QSym s f → ∀ x, s.u (u x) = u x)

theorem prove_claim_15 : claim_15 := by
  intro T X _ s f
  refine ⟨⟨fun h => ⟨QDiag f,qdisB.mp h⟩,?_⟩,fun u h => ⟨qtagB h,?_⟩⟩
  · rintro ⟨u,h,k⟩
    rw [qtagB h] at h
    exact qdisB.mpr ⟨h,k⟩
  · rw [qtagB h]
    exact fun k x => qsymR k x x


def claim_16 : Prop :=
  ∀ (T X : Type) [DQ T], QInt T → ∀ (s : QInv T) (f : X → X → T),
    (∀ x, f x x = 1) →
    (QSim s f ↔ QSym s f ∧ ∀ x y z, f y z * f x y ≤ f x z)

theorem prove_claim_16 : claim_16 := by
  intro T X _ h s f k
  constructor
  · intro a
    exact ⟨a.2.2.1,fun x y z => by
      simpa only [dc,k,qlone] using (a.2.2.2 x y z).2⟩
  · rintro ⟨a,b⟩
    refine qsimD.mpr ⟨⟨?_,fun _ => le_rfl,?_⟩,a⟩
    · intro x y
      simp only [QDiag,k]
      exact ⟨⟨by rw [qlone,mul_one],by rw [qrone,one_mul]⟩,
        le_inf (le_top.trans h.ge) (le_top.trans h.ge)⟩
    · intro x y z
      simpa only [QDiag,k,dc,qlone] using b x y z


def claim_17 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T),
    (∀ b : T, (QK ⊥ ⊥ b ↔ QB ⊥ ⊥ b) ∧ ⊥ ≤ b) ∧
    ((QDis s f ∧ (∀ x, f x x = ⊥)) ↔ EB (fun _ => ⊥) f ∧ QSym s f) ∧
    ((∀ x, f x x = ⊥) → (QDis s f ↔ QSym s f ∧ (∀ x y, QB ⊥ ⊥ (f x y)) ∧
      ∀ x y z, f x z ≤ bc ⊥ (f y z) (f x y)))

theorem prove_claim_17 : claim_17 := by
  intro T X _ s f
  refine ⟨fun b => ⟨⟨And.left,fun k => ⟨k,sup_le bot_le bot_le⟩⟩,bot_le⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨h,k⟩
    have a : QDiag f = fun _ => ⊥ := funext k
    exact a ▸ qdisB.mp h
  · rintro ⟨h,k⟩
    have a := qtagB h
    exact ⟨qdisB.mpr ⟨a ▸ h,k⟩,fun x => (congrFun a x).symm⟩
  · intro u
    rw [qdisB, show QDiag f = fun _ => ⊥ from funext u]
    constructor
    · rintro ⟨⟨a,_,b⟩,k⟩
      exact ⟨k,fun x y => (a x y).1,b⟩
    · rintro ⟨k,a,b⟩
      exact ⟨⟨fun x y => ⟨a x y,sup_le bot_le bot_le⟩,fun x => (u x).le,b⟩,k⟩

def NG (m x : Q) := ql m x

def CDQ (m : Q) := Cyc m ∧ DualQ m

theorem ngi (h : CDQ m) (x : Q) : NG m (NG m x) = x := by
  unfold NG
  rw [h.1 x]
  exact (h.2 x).2

theorem nganti (m : Q) : Antitone (NG m) := fun _ _ h => qla m h

theorem ngle (h : CDQ m) (x y : Q) : NG m x ≤ NG m y ↔ y ≤ x :=
  ⟨fun k => by simpa only [ngi h] using nganti m k,fun k => nganti m k⟩

theorem nginj (h : CDQ m) : Function.Injective (NG m) :=
  Function.Involutive.injective (ngi h)

theorem ngprod (m a b : Q) : NG m (a * b) = ql (NG m b) a :=
  qlmul ..

theorem ngprodR (h : Cyc m) (a b : Q) : NG m (a * b) = qr b (NG m a) := by
  unfold NG
  rw [h (a * b),qrmul,h a]

theorem ngxl (h : CDQ m) (a b : Q) : NG m (ql a b) = b * NG m a := by
  apply nginj h
  rw [ngi h,ngprod,ngi h]

theorem ngxr (h : CDQ m) (a b : Q) : NG m (qr a b) = NG m b * a := by
  apply nginj h
  rw [ngi h,ngprodR h.1,ngi h]

theorem ngturn (h : CDQ m) (a b : Q) : ql (NG m a) (NG m b) = qr a b := by
  apply nginj h
  rw [ngxl h,ngi h,ngxr h]

theorem ngturnR (h : CDQ m) (a b : Q) : qr (NG m a) (NG m b) = ql a b := by
  rw [← ngturn h (NG m a),ngi h,ngi h]

theorem ngsup (h : CDQ m) {I : Type} (f : I → Q) : NG m (⨆ i, f i) = ⨅ i, NG m (f i) := by
  refine le_antisymm (le_iInf fun i => nganti m (le_iSup f i)) ?_
  rw [← ngle h,ngi h]
  exact iSup_le fun i => (ngi h _).ge.trans (nganti m (iInf_le _ i))

theorem nginf (h : CDQ m) {I : Type} (f : I → Q) : NG m (⨅ i, f i) = ⨆ i, NG m (f i) := by
  apply nginj h
  rw [ngi h,ngsup h]
  simp only [ngi h]

theorem ngdc (h : CDQ m) (q e d : Q) :
    NG m (dc q e d) = bc (NG m q) (NG m e) (NG m d) := by
  rw [dc,bc,ngprod,ngturnR h]

theorem ngbc (h : CDQ m) (q c b : Q) :
    NG m (bc q c b) = dc (NG m q) (NG m c) (NG m b) := by
  rw [dc,bc,ngxl h,ngturn h]

theorem ngqb (h : CDQ m) (p q b : Q) :
    QB p q b ↔ QA (NG m p) (NG m q) (NG m b) := by
  rw [QA,ngturn h,ngturnR h,QB,← ngxl h,← ngxr h]
  exact and_congr (nginj h).eq_iff.symm (nginj h).eq_iff.symm

theorem ngqa (h : CDQ m) (p q d : Q) :
    QA p q d ↔ QB (NG m p) (NG m q) (NG m d) := by
  rw [ngqb h,ngi h,ngi h,ngi h]

theorem ngqk (h : CDQ m) (p q b : Q) :
    QK p q b ↔ QD (NG m p) (NG m q) (NG m b) := by
  rw [QK,QD,ngqb h,le_inf_iff,sup_le_iff,ngle h,ngle h]

theorem ngqd (h : CDQ m) (p q d : Q) :
    QD p q d ↔ QK (NG m p) (NG m q) (NG m d) := by
  rw [ngqk h,ngi h,ngi h,ngi h]

theorem ngsym (h : Cyc m) (s : QInv Q) (a : s.u m = m) (x : Q) :
    s.u (NG m x) = NG m (s.u x) := by
  rw [NG,NG,qturnL,a,h]

def bdLax (g : Q → Q) : Prop :=
  Antitone g ∧ (∀ {p q b}, QK p q b → QD (g p) (g q) (g b)) ∧
  ∀ {p q r b c}, QK p q b → QK q r c → dc (g q) (g c) (g b) ≤ g (bc q c b)

def dbLax (g : Q → Q) : Prop :=
  Antitone g ∧ (∀ {p q d}, QD p q d → QK (g p) (g q) (g d)) ∧
  ∀ {p q r d e}, QD p q d → QD q r e → g (dc q e d) ≤ bc (g q) (g e) (g d)

def bdHom (g : Q → Q) : Prop :=
  bdLax g ∧ (∀ {p q r b c}, QK p q b → QK q r c → dc (g q) (g c) (g b) = g (bc q c b)) ∧
  ∀ (p q : Q) (I : Type) (f : I → Q), (∀ i, QK p q (f i)) →
    g (⨅ i, f i) = ⨆ i, g (f i)

def dbHom (g : Q → Q) : Prop :=
  dbLax g ∧ (∀ {p q r d e}, QD p q d → QD q r e → g (dc q e d) = bc (g q) (g e) (g d)) ∧
  ∀ (p q : Q) (I : Type) (f : I → Q), (∀ i, QD p q (f i)) →
    g (⨆ i, f i) = ⨅ i, g (f i)

theorem ngbd (h : CDQ m) : bdHom (NG m) :=
  ⟨⟨nganti _,fun k => (ngqk h ..).mp k,fun _ _ => (ngbc h ..).ge⟩,
    fun _ _ => (ngbc h ..).symm,fun _ _ _ f _ => nginf h f⟩

theorem ngdb (h : CDQ m) : dbHom (NG m) :=
  ⟨⟨nganti _,fun k => (ngqd h ..).mp k,fun _ _ => (ngdc h ..).le⟩,
    fun _ _ => ngdc h ..,fun _ _ _ f _ => ngsup h f⟩

def QMap {X : Type} (g : Q → Q) (f : X → X → Q) := fun x y => g (f x y)

def QMapF {X Y : Type} (F : X → Y) := F

def QLift {Q R : Type} (H : Q → Q → Q → Prop) (K : R → R → R → Prop)
    (C : Q → Q → Q → Q) (D : R → R → R → R)
    (o : Q → Q → Prop) (l : R → R → Prop) (u : Q → R) (g : Q → Q → Q → R) : Prop :=
  (∀ {p q a}, H p q a → K (u p) (u q) (g p q a)) ∧
  (∀ {p q a b}, H p q a → H p q b → o a b → l (g p q a) (g p q b)) ∧
  (∀ {p q r a b}, H p q a → H q r b → l (D (u q) (g q r b) (g p q a)) (g p r (C q b a))) ∧
  ∀ p, l (u p) (g p p p)

def QExt {Q R X : Type} (g : Q → Q → Q → R) (v : X → Q) (f : X → X → Q) :=
  fun x y => g (v x) (v y) (f x y)

theorem qliftD {g : Q → Q} (h : dbLax g) {X : Type} {u : X → Q} {f : X → X → Q}
    (k : ED u f) : EB (g ∘ u) (QMap g f) :=
  ⟨fun x y => h.2.1 (k.1 x y),fun x => h.1 (k.2.1 x),
   fun x y z => (h.1 (k.2.2 x y z)).trans (h.2.2 (k.1 x y) (k.1 y z))⟩

theorem qliftB {g : Q → Q} (h : bdLax g) {X : Type} {u : X → Q} {f : X → X → Q}
    (k : EB u f) : ED (g ∘ u) (QMap g f) :=
  ⟨fun x y => h.2.1 (k.1 x y),fun x => h.1 (k.2.1 x),
   fun x y z => (h.2.2 (k.1 x y) (k.1 y z)).trans (h.1 (k.2.2 x y z))⟩

theorem qsymM {g : Q → Q} {s : QInv Q} (h : ∀ a, s.u (g a) = g (s.u a))
    {X : Type} {f : X → X → Q} (k : QSym s f) : QSym s (QMap g f) := by
  intro x y
  rw [QMap,QMap,h,← k]

theorem qliftS {g : Q → Q} {s : QInv Q} (h : dbLax g)
    (l : ∀ a, s.u (g a) = g (s.u a)) {X : Type} {f : X → X → Q}
    (k : QSim s f) : QDis s (QMap g f) :=
  qdisB.mpr ⟨qliftD h (qsimD.mp k).1,qsymM l (qsimD.mp k).2⟩

theorem qliftK {g : Q → Q} {s : QInv Q} (h : bdLax g)
    (l : ∀ a, s.u (g a) = g (s.u a)) {X : Type} {f : X → X → Q}
    (k : QDis s f) : QSim s (QMap g f) :=
  qsimD.mpr ⟨qliftB h (qdisB.mp k).1,qsymM l (qdisB.mp k).2⟩

theorem qdualbot (h : QInt Q) (k : DualQ m) : m = ⊥ := by
  have u : ql m ⊥ = 1 := by
    rw [h]
    exact top_unique ((la ..).mp (by rw [qBotR]; exact bot_le))
  simpa only [u,qrone] using (k ⊥).1

def QIso (H K : Q → Q → Q → Prop) : Prop :=
  ∃ (u : Q ≃ Q) (g : Q → Q → Q → Q),
    (∀ p q, Set.BijOn (g p q) {a | H p q a} {b | K (u p) (u q) b}) ∧
    (∀ p q a b, H p q a → H p q b → (a ≤ b ↔ g p q b ≤ g p q a)) ∧
    (∀ p, g p p p = u p) ∧
    (∀ p q r a b, H p q a → H q r b → g p r (dc q b a) = bc (u q) (g q r b) (g p q a))

theorem ngiso (h : CDQ m) {H K : Q → Q → Q → Prop}
    (k : ∀ p q a, H p q a ↔ K (NG m p) (NG m q) (NG m a)) : QIso H K := by
  refine ⟨⟨NG m,NG m,ngi h,ngi h⟩,fun _ _ => NG m,?_,?_,fun _ => rfl,?_⟩
  · intro p q
    refine ⟨fun x a => (k p q x).mp a,(nginj h).injOn,?_⟩
    intro y a
    exact ⟨NG m y,(k p q _).mpr (by rw [ngi h]; exact a),ngi h _⟩
  · exact fun _ _ a b _ _ => (ngle h b a).symm
  · exact fun _ q _ a b _ _ => ngdc h q b a

theorem ngmap2 (h : CDQ m) {X : Type} (f : X → X → Q) :
    QMap (NG m) (QMap (NG m) f) = f :=
  funext fun _ => funext fun _ => ngi h _

def claim_18 : Prop :=
  ∀ (T R X Y Z : Type) (H : T → T → T → Prop) (K : R → R → R → Prop)
    (C : T → T → T → T) (D : R → R → R → R)
    (o : T → T → Prop) (l : R → R → Prop) (u : T → R) (g : T → T → T → R),
    IsTrans R l → (∀ {p q r a b}, H p q a → H q r b → H p r (C q b a)) → QLift H K C D o l u g →
    ∀ (v : X → T) (f : X → X → T) (w : Y → T) (e : Y → Y → T),
    QEnr H C o v f → QEnr H C o w e → (∀ p, H p p p) →
    QEnr K D l (u ∘ v) (QExt g v f) ∧
    (∀ F, QFtor o v f w e F → QFtor l (u ∘ v) (QExt g v f) (u ∘ w) (QExt g w e) (QMapF F)) ∧
    QMapF (id : X → X) = id ∧ ∀ (F : X → Y) (G : Y → Z), QMapF (G ∘ F) = QMapF G ∘ QMapF F

theorem prove_claim_18 : claim_18 := by
  intro T R X Y Z H K C D o l u g tr cp h v f w e a b j
  refine ⟨⟨fun x y => h.1 (a.1 x y),fun x => tr.trans _ _ _ (h.2.2.2 (v x))
    (h.2.1 (j _) (a.1 x x) (a.2.1 x)),?_⟩,?_,rfl,fun _ _ => rfl⟩
  · intro x y z
    exact tr.trans _ _ _ (h.2.2.1 (a.1 x y) (a.1 y z))
      (h.2.1 (cp (a.1 x y) (a.1 y z)) (a.1 x z) (a.2.2 x y z))
  · intro F k
    refine ⟨fun x => congrArg u (k.1 x),?_⟩
    intro x y
    have c := a.1 x y
    rw [k.1 x,k.1 y] at c
    simp only [QExt,QMapF,k.1 x,k.1 y]
    exact h.2.1 c (b.1 _ _) (k.2 x y)


def claim_19 : Prop :=
  ∀ (T X : Type) [DQ T] (g : T → T) (s : QInv T), (∀ a, s.u (g a) = g (s.u a)) →
    ∀ f : X → X → T, (bdLax g → QDis s f → QSim s (QMap g f)) ∧
      (dbLax g → QSim s f → QDis s (QMap g f))

theorem prove_claim_19 : claim_19 := fun _ _ _ _ _ l _ => ⟨fun h => qliftK h l,fun h => qliftS h l⟩


def claim_20 : Prop :=
  ∀ (T : Type) [DQ T] (m : T), (QComm T → Cyc m) ∧
    (QInt T → DualQ m → m = ⊥) ∧ (CDQ m → Antitone (NG m) ∧
      Function.Involutive (NG m) ∧ ∀ p, NG m p = qr p m ∧
      (QInt T → NG m p = ql ⊥ p ∧ NG m p = qr p ⊥))

theorem prove_claim_20 : claim_20 := by
  intro T _ m
  refine ⟨fun h => qcy h m,fun h k => qdualbot h k,fun h => ⟨nganti _,ngi h,fun p => ⟨h.1 p,?_⟩⟩⟩
  intro k
  rw [← qdualbot k h.2]
  exact ⟨rfl,h.1 p⟩


def claim_21 : Prop :=
  ∀ (T : Type) [DQ T] (m : T), CDQ m → bdHom (NG m)

theorem prove_claim_21 : claim_21 := fun _ _ _ => ngbd


def claim_22 : Prop :=
  ∀ (T : Type) [DQ T] (m : T), CDQ m → dbHom (NG m)

theorem prove_claim_22 : claim_22 := fun _ _ _ => ngdb

def claim_23 : Prop :=
  ∀ (T : Type) [DQ T], QGir T →
    QIso (Q := T) QA QB ∧ QIso (Q := T) QD QK

theorem prove_claim_23 : claim_23 := by
  rintro T _ ⟨m,h⟩
  exact ⟨ngiso h (ngqa h),ngiso h (ngqd h)⟩


def claim_24 : Prop :=
  ∀ (T X Y Z : Type) [DQ T] (m : T), CDQ m →
    ∀ (u : X → T) (f : X → X → T) (v : Y → T) (e : Y → Y → T),
    (ED u f ↔ EB (NG m ∘ u) (QMap (NG m) f)) ∧
    (EB u f ↔ ED (NG m ∘ u) (QMap (NG m) f)) ∧
    NG m ∘ (NG m ∘ u) = u ∧ QMap (NG m) (QMap (NG m) f) = f ∧
    (∀ F, QFtor (· ≤ ·) u f v e F ↔ QFtor (· ≥ ·) (NG m ∘ u)
      (QMap (NG m) f) (NG m ∘ v) (QMap (NG m) e) (QMapF F)) ∧
    QMapF (id : X → X) = id ∧ ∀ (F : X → Y) (G : Y → Z), QMapF (G ∘ F) = QMapF G ∘ QMapF F

theorem prove_claim_24 : claim_24 := by
  intro T X Y Z _ m h u f v e
  have a : NG m ∘ (NG m ∘ u) = u := funext fun _ => ngi h _
  refine ⟨⟨qliftD (ngdb h).1,fun k => ?_⟩,⟨qliftB (ngbd h).1,fun k => ?_⟩,a,
    ngmap2 h f,?_,rfl,fun _ _ => rfl⟩
  · simpa only [a,ngmap2 h] using qliftB (ngbd h).1 k
  · simpa only [a,ngmap2 h] using qliftD (ngdb h).1 k
  · intro F
    exact ⟨fun k => ⟨fun x => congrArg (NG m) (k.1 x),fun x y => nganti _ (k.2 x y)⟩,
      fun k => ⟨fun x => nginj h (k.1 x),fun x y => (ngle h _ _).mp (k.2 x y)⟩⟩


def claim_25 : Prop :=
  ∀ (T X : Type) [DQ T] (m : T) (s : QInv T), CDQ m → s.u m = m →
    (∀ x, s.u (NG m x) = NG m (s.u x)) ∧ ∀ f : X → X → T,
    (QSim s f → QDis s (QMap (NG m) f)) ∧ (QDis s f → QSim s (QMap (NG m) f)) ∧
    QMap (NG m) (QMap (NG m) f) = f

theorem prove_claim_25 : claim_25 := by
  intro T X _ m s h a
  have k := ngsym h.1 s a
  exact ⟨k,fun f => ⟨qliftS (ngdb h).1 k,qliftK (ngbd h).1 k,ngmap2 h f⟩⟩

def qj (q x : Q) := NG q (NG q x)

theorem qext (h : Cyc q) (a : Q) : a ≤ qj q a := by
  unfold qj NG
  rw [h a]
  exact qbl ..

theorem qtri (h : Cyc q) (a : Q) : qj q (NG q a) = NG q a :=
  le_antisymm (nganti _ (qext h a)) (qext h _)

theorem qjmono (q : Q) : Monotone (qj q) :=
  fun _ _ k => nganti _ (nganti _ k)

theorem qfix (h : Cyc q) (a : Q) : QB q q a ↔ qj q a = a := by
  rw [QB,qj,NG,NG,← h a,← h (ql q a),and_self]

theorem qjimp (h : Cyc q) {z : Q} (k : QB q q z) (a : Q) :
    qj q a ≤ z ↔ a ≤ z :=
  ⟨fun l => (qext h a).trans l, fun l => (qjmono q l).trans_eq ((qfix h z).mp k)⟩

theorem qnegmem (h : Cyc q) (a : Q) : QB q q (NG q a) :=
  (qfix h _).mpr (qtri h a)

def qblres (q a b : Q) := ql q (qr a b)

def qbrres (q b a : Q) := qr (ql b a) q

theorem qblo (h : Cyc q) (hb : QB q q b) (hc : QB q q c) :
    a ≤ bc q c b ↔ qblres q a b ≤ c := by
  rw [qBJ hb hc,← ra,← qjimp h hc,qj,NG,NG,h (ql q b * a),qrmul,hb.2,qblres]

theorem qbro (h : Cyc q) (hb : QB q q b) (hc : QB q q c) :
    a ≤ bc q b c ↔ qbrres q b a ≤ c := by
  rw [bc,← la,← qjimp h hc,qj,NG,NG,qlmul,hb.1,h (ql b a),qbrres]

theorem qmqb (h : Cyc q) (k : QB q q b) :
    ql b (NG q q) = b ∧ qr (NG q q) b = b := by
  constructor
  · calc ql b (NG q q) = ql (qr (ql q b) q) (qr q q) := by rw [k.2,NG,h q]
         _ = b := by rw [qlr,(qbi q).1,k.2]
  · calc qr (NG q q) b = qr (ql q q) (ql q (qr b q)) := by rw [k.1]; rfl
         _ = b := by rw [← qlr,(qbi q).2,k.1]

theorem qmqL (h : Cyc q) (k : QB q q b) :
    qblres q (NG q q) b = NG q b := by rw [qblres,(qmqb h k).2]; rfl

theorem qmqR (h : Cyc q) (k : QB q q b) :
    qbrres q b (NG q q) = NG q b := by rw [qbrres,(qmqb h k).1,← h b]; rfl

def qBGir (q m : Q) : Prop :=
  QB q q m ∧ (∀ a b : Q, QB q q a → QB q q b →
    QB q q (qblres q a b) ∧ QB q q (qbrres q b a) ∧
    ∀ c, QB q q c → (a ≤ bc q c b ↔ qblres q a b ≤ c) ∧
      (a ≤ bc q b c ↔ qbrres q b a ≤ c)) ∧
    ∀ b, QB q q b → qblres q m b = qbrres q b m ∧
      qblres q m (qbrres q b m) = b ∧ qbrres q (qblres q m b) m = b

theorem qbgir (h : Cyc q) : qBGir q (NG q q) := by
  refine ⟨qnegmem h _,fun a b _ hb =>
    ⟨qnegmem h _,?_,fun _ hc => ⟨qblo h hb hc,qbro h hb hc⟩⟩,?_⟩
  · rw [qbrres,← h]
    exact qnegmem h _
  · intro b hb
    rw [qmqL h hb,qmqR h hb,qmqL h (qnegmem h _),qmqR h (qnegmem h _)]
    exact ⟨rfl,(qfix h _).mp hb,(qfix h _).mp hb⟩

theorem qaa (a : Q) : QA 1 1 a := by
  exact ⟨by rw [qlone,mul_one],by rw [qrone,one_mul]⟩

theorem qdc1 (a b : Q) : dc 1 a b = a * b := by rw [dc,qlone]

theorem qconv (k : QComm Q) (h : QIso (Q := Q) QA QB) : QGir Q := by
  obtain ⟨u,g,bi,ord,_,comp⟩ := h
  let f := g 1 1
  let z := u 1
  have cz : Cyc z := qcy k z
  have mem (a : Q) : QB z z (f a) := (bi 1 1).1 (qaa a)
  have onto (c : Q) (hc : QB z z c) : ∃ a : Q, f a = c := by
    obtain ⟨a,_,l⟩ := (bi 1 1).2.2 hc
    exact ⟨a,l⟩
  have rev (a b : Q) : a ≤ b ↔ f b ≤ f a := ord 1 1 a b (qaa a) (qaa b)
  have mul (a b : Q) : f (a * b) = bc z (f a) (f b) := by
    simpa only [qdc1] using comp 1 1 1 b a (qaa b) (qaa a)
  obtain ⟨m,hm⟩ := onto _ (qnegmem cz z)
  have fl (a : Q) : f (ql m a) = NG z (f a) := by
    have t (b : Q) : f (ql m a) ≤ f b ↔ NG z (f a) ≤ f b := by
      rw [← rev,← la,rev,mul,hm,qblo cz (mem a) (mem b),qmqL cz (mem a)]
    obtain ⟨x,hx⟩ := onto _ (qnegmem cz (f a))
    exact le_antisymm (hx ▸ (t x).mpr hx.ge) ((t (ql m a)).mp le_rfl)
  have inj : Function.Injective f := fun a b l => le_antisymm ((rev a b).mpr l.ge)
      ((rev b a).mpr l.le)
  refine ⟨m,qcy k _,?_⟩
  intro a
  rw [← qcy k m (ql m a),← qcy k m a,and_self]
  apply inj
  rw [fl,fl]
  exact (qfix cz _).mp (mem a)

theorem qintd (h : QInt Q) : QD (Q := Q) = QA := by
  funext p q a
  exact propext ⟨And.left,fun k => ⟨k,qdsm h k⟩⟩

theorem qintb (h : QInt Q) : QK (Q := Q) = QB := by
  funext p q a
  exact propext ⟨And.left,fun k => ⟨k,qksm h k⟩⟩

theorem qjla (h : Cyc q) (k : QB q q c) (b : Q) : QB q q (ql c b) := by
  have a : ql c b = NG q (b * NG q c) := by
    rw [ngprod,show NG q (NG q c) = c from (qfix h c).mp k]
  rw [a]
  exact qnegmem h _

theorem qjra (h : Cyc q) (k : QB q q c) (b : Q) : QB q q (qr b c) := by
  have a : qr b c = NG q (NG q c * b) := by
    rw [ngprodR h,show NG q (NG q c) = c from (qfix h c).mp k]
  rw [a]
  exact qnegmem h _

theorem qjmul (h : Cyc q) (a b : Q) : qj q a * qj q b ≤ qj q (a * b) := by
  have k : QB q q (qj q (a * b)) := qnegmem h _
  rw [ra,qjimp h (qjra h k _),← ra,la,qjimp h (qjla h k _),← la]
  exact qext h _

theorem qjprod (h : Cyc q) (k : QB q q a) (b : Q) :
    NG q (qj q (a * b)) = bc q (NG q a) (NG q b) := by
  change qj q (NG q (a * b)) = _
  rw [qtri h,ngprod,bc,show qr (NG q a) q = a from k.2]

theorem qjdual (h : Cyc q) (a b : Q) :
    qj q (a * b) = qblres q b (NG q a) := by
  change NG q (NG q (a * b)) = _
  rw [ngprodR h]
  rfl

theorem qngone (m : Q) : NG m 1 = m := qlone _

theorem qngm (h : CDQ m) : NG m m = 1 :=
  (congrArg (NG m) (qngone m)).symm.trans (ngi h 1)

def qdualop (m a b : Q) := NG m (NG m a * NG m b)

theorem qdualopL (h : CDQ m) (a b : Q) : qdualop m a b = ql b (NG m a) := by
  rw [qdualop,ngprod,ngi h]

theorem qdualopR (h : CDQ m) (a b : Q) : qdualop m a b = qr (NG m b) a := by
  rw [qdualop,ngprodR h.1,ngi h]

theorem qdualone (h : CDQ m) (a b : Q) :
    (1 ≤ qdualop m a b ↔ NG m a ≤ b) ∧ (1 ≤ qdualop m b a ↔ NG m a ≤ b) := by
  constructor
  · rw [qdualopL h,← la,one_mul]
  · rw [qdualopR h,← ra,mul_one]

def claim_26 : Prop :=
  ∀ (T : Type) [DQ T] (q : T), Cyc q → ∀ a b, QB q q a → QB q q b →
    QB q q (qblres q a b) ∧ QB q q (qbrres q b a) ∧
    ∀ c, QB q q c → (a ≤ bc q c b ↔ ql q (qr a b) ≤ c) ∧
      (a ≤ bc q b c ↔ qr (ql b a) q ≤ c)

theorem prove_claim_26 : claim_26 := fun _ _ _ h => (qbgir h).2.1


def claim_27 : Prop :=
  ∀ (T : Type) [DQ T] (q : T),
    (Cyc q → qBGir q (ql q q) ∧
      ∀ b, QB q q b → qblres q (ql q q) b = ql q b ∧ qbrres q b (ql q q) = qr b q) ∧
    (QComm T → qBGir q (ql q q))

theorem prove_claim_27 : claim_27 := by
  intro T _ q
  refine ⟨fun h => ⟨qbgir h,fun b k => ⟨qmqL h k,(qmqR h k).trans (h b)⟩⟩,
    fun k => qbgir (qcy k q)⟩


def claim_28 : Prop :=
  ∀ (T : Type) [DQ T] (q : T), Cyc q →
    Monotone (qj q) ∧ (∀ a, qj q a = qr (qr a q) q ∧ a ≤ qj q a ∧
      qj q (qj q a) = qj q a ∧ (QB q q a ↔ qj q a = a)) ∧
    (∀ a b, qj q a * qj q b ≤ qj q (a * b)) ∧ qj q 1 = qr q q

theorem prove_claim_28 : claim_28 := by
  intro T _ q h
  refine ⟨qjmono _,fun a => ⟨?_,qext h _,qtri h _,qfix h _⟩,qjmul h,?_⟩
  · unfold qj NG
    rw [h a,h]
  · rw [qj,qngone]; exact h q


def claim_29 : Prop :=
  ∀ (T : Type) [DQ T] (m : T), CDQ m →
    Function.Involutive (NG m) ∧ NG m 1 = m ∧ NG m m = 1 ∧
    ∀ a b, (NG m a ≤ NG m b ↔ b ≤ a) ∧ NG m (a * b) = qdualop m (NG m a) (NG m b) ∧
      qdualop m a b = ql b (NG m a) ∧ qdualop m a b = qr (NG m b) a ∧
      qdualop m m a = a ∧ qdualop m a m = a ∧
      (1 ≤ qdualop m a b ↔ NG m a ≤ b) ∧ (1 ≤ qdualop m b a ↔ NG m a ≤ b)

theorem prove_claim_29 : claim_29 := by
  intro T _ m h
  refine ⟨ngi h,qngone _,qngm h,fun a b => ⟨ngle h _ _,?_,qdualopL h ..,
    qdualopR h ..,?_,?_,qdualone h ..⟩⟩
  · rw [qdualop,ngi h,ngi h]
  · rw [qdualopL h,qngm h,qlone]
  · rw [qdualopR h,qngm h,qrone]


def claim_30 : Prop :=
  ∀ (T : Type) [DQ T] (q : T), Cyc q →
    qBGir q (NG q q) ∧ NG q (NG q q) = q ∧ ∀ a b, QB q q a → QB q q b →
      QB q q (NG q a) ∧ NG q (NG q a) = a ∧ (a ≤ b ↔ NG q b ≤ NG q a) ∧
      qj q (a * b) = qblres q b (qblres q (NG q q) a) ∧
      NG q (qj q (a * b)) = bc q (NG q a) (NG q b) ∧
      qj q (a * b) = NG q (bc q (NG q a) (NG q b))

theorem prove_claim_30 : claim_30 := by
  intro T _ q h
  refine ⟨qbgir h,(qfix h q).mp (qbi _),fun a b x y =>
    ⟨qnegmem h _,(qfix h _).mp x,⟨fun l => nganti _ l,?_⟩,?_,qjprod h x _,?_⟩⟩
  · intro l
    exact (qext h a).trans ((nganti q l).trans_eq ((qfix h b).mp y))
  · rw [qmqL h x,qjdual h]
  · rw [← qjprod h x b]
    exact (qtri h _).symm


def claim_31 : Prop :=
  ∀ (T : Type) [DQ T], QComm T →
    (∀ a b : T, QA 1 1 a ∧ dc 1 a b = a * b) ∧ (QIso (Q := T) QA QB ↔ QGir T)

theorem prove_claim_31 : claim_31 := fun T _ h => ⟨fun a b => ⟨qaa a,qdc1 a b⟩,qconv h,fun k => (prove_claim_23 T k).1⟩


def claim_32 : Prop :=
  ∀ (T : Type) [DQ T], QComm T → QInt T → (QIso (Q := T) QD QK ↔ QGir T)

theorem prove_claim_32 : claim_32 := by
  intro T _ h k
  rw [qintd k,qintb k]
  exact (prove_claim_31 T h).2

def NL (a : Q) := ql ⊥ a

def NR (a : Q) := qr a ⊥

theorem qngD {g : Q → Q} (h : QDiv Q) (l : Antitone g) (k : QK p q b) :
    QD (g p) (g q) (g b) :=
  qddiv h (le_inf (l (le_sup_left.trans k.2)) (l (le_sup_right.trans k.2)))

theorem qnlg (h : QDiv Q) (k : QK q r c) :
    NL q * c = NL (qr c q) := by
  have a : q ≤ c := le_sup_left.trans k.2
  have g : NL (qr c q) ≤ c :=
    ((qlgc _).monotone_u bot_le).trans_eq k.1.1
  calc NL q * c = NL (c * qr c q) * c := by rw [(h a).2]
       _ = NL (qr c q) := by unfold NL; rw [qlmul]; exact (h g).1

theorem qnrg (h : QDiv Q) (k : QK p q b) :
    b * NR q = NR (ql q b) := by
  have a : q ≤ b := le_sup_right.trans k.2
  have g : NR (ql q b) ≤ b :=
    ((qrgc _).monotone_u bot_le).trans_eq k.1.2
  calc b * NR q = b * NR (ql q b * b) := by rw [(h a).1]
       _ = NR (ql q b) := by unfold NR; rw [qrmul]; exact (h g).2

theorem qngL (h : QDiv Q) : bdLax (NL (Q := Q)) := by
  have l : Antitone (NL (Q := Q)) := fun _ _ a => qla _ a
  refine ⟨l,fun k => qngD h l k,?_⟩
  intro p q r b c _ k
  have u : ql (NL c) (NL q) = NL (NL (qr c q)) := by
    rw [← qnlg h k]
    exact (qlmul ..).symm
  rw [dc,u,bc]
  apply (la ..).mp
  rw [mul_assoc]
  have w : NL b * ql b (qr c q) ≤ NL (qr c q) := by
    apply (la ..).mp
    rw [mul_assoc]
    exact (qrm (NL b) (qle ..)).trans (qle ..)
  exact (qrm _ w).trans (qle ..)

theorem qngR (h : QDiv Q) : bdLax (NR (Q := Q)) := by
  have l : Antitone (NR (Q := Q)) := fun _ _ a => qra _ a
  refine ⟨l,fun k => qngD h l k,?_⟩
  intro p q r b c j k
  have u : qr (NR q) (NR b) = NR (NR (ql q b)) := by
    rw [← qnrg h j]
    exact (qrmul ..).symm
  rw [qDJ (qngD h l j).1 (qngD h l k).1,u,qBJ j.1 k.1]
  apply (ra ..).mp
  rw [← mul_assoc]
  have w : qr (ql q b) c * NR c ≤ NR (ql q b) := by
    apply (ra ..).mp
    rw [← mul_assoc]
    exact (qlm _ (qre ..)).trans (qre ..)
  exact (qlm _ w).trans (qre ..)

def QBDtransport (g : Q → Q) : Prop :=
  ∀ (X Y : Type) (u : X → Q) (f : X → X → Q) (v : Y → Q) (e : Y → Y → Q),
    (EB u f → ED (g ∘ u) (QMap g f)) ∧
    ∀ F, QFtor (· ≥ ·) u f v e F → QFtor (· ≤ ·) (g ∘ u) (QMap g f)
      (g ∘ v) (QMap g e) F

def QDBtransport (g : Q → Q) : Prop :=
  ∀ (X Y : Type) (u : X → Q) (f : X → X → Q) (v : Y → Q) (e : Y → Y → Q),
    (ED u f → EB (g ∘ u) (QMap g f)) ∧
    ∀ F, QFtor (· ≤ ·) u f v e F → QFtor (· ≥ ·) (g ∘ u) (QMap g f)
      (g ∘ v) (QMap g e) F

theorem qtbd {g : Q → Q} (h : bdLax g) : QBDtransport g :=
  fun _ _ _ _ _ _ => ⟨qliftB h,fun _ k =>
    ⟨fun x => congrArg g (k.1 x),fun x y => h.1 (k.2 x y)⟩⟩

theorem qtdb {g : Q → Q} (h : dbLax g) : QDBtransport g :=
  fun _ _ _ _ _ _ => ⟨qliftD h,fun _ k =>
    ⟨fun x => congrArg g (k.1 x),fun x y => h.1 (k.2 x y)⟩⟩

theorem qnlS (h : Cyc (⊥ : Q)) (s : QInv Q) (a : Q) : s.u (NL a) = NL (s.u a) :=
  ngsym h s (s.u.map_bot) a

theorem qngsup {I : Type} (m : Q) (f : I → Q) :
    NG m (⨆ i, f i) = ⨅ i, NG m (f i) := by
  apply eq_of_forall_le_iff
  intro a
  simp only [NG,← la,(qrgc a).l_iSup,iSup_le_iff,le_iInf_iff]

theorem qfrmKL (h : Cyc (⊥ : Q)) (k : QA p q d) :
    QB (NL p) (NL q) (NL d) := by
  have u : NL d = ql (NL p) (ql d p) := by
    calc NL d = NG ⊥ (ql d p * p) := by rw [k.1]; rfl
         _ = _ := ngprod ..
  have v : NL d = qr (qr q d) (NL q) := by
    calc NL d = NG ⊥ (q * qr q d) := by rw [k.2]; rfl
         _ = _ := ngprodR h ..
  constructor
  · rw [u,qtril]
  · rw [v,qtrir]

theorem qfrmK (h : Cyc (⊥ : Q)) (k : QD p q d) :
    QK (NL p) (NL q) (NL d) :=
  ⟨qfrmKL h k.1,sup_le (qla _ (k.2.trans inf_le_left)) (qla _ (k.2.trans inf_le_right))⟩

theorem qfrmB (h : QFrame Q) (k : QK p q b) (l : QK q r c) :
    dc (NL q) (NL c) (NL b) = NL (bc q c b) := by
  have v : QDiv Q := qfdiv h
  have t : ql (NL c) (NL q) = NL (NL (qr c q)) := by
    rw [← qnlg v l]
    exact (qlmul ..).symm
  refine le_antisymm ((qngL v).2.2 k l) ?_
  rw [dc,t,h]
  refine le_inf (qla _ ((qlgc _).monotone_u bot_le)) (qla _ ?_)
  exact (la ..).mp (qabsR (qdint v) ..)

theorem qfrmD (h : QFrame Q) (k : QD p q d) (l : QD q r e) :
    NL (dc q e d) = bc (NL q) (NL e) (NL d) := by
  have z : Cyc (⊥ : Q) := qcy (qfcomm h) _
  rw [qBJ (qfrmK z k).1 (qfrmK z l).1,qfdc h k l,← h]
  have u : d ≤ ql (NL q) (NL d) := by
    apply (la ..).mp
    rw [qfcomm h]
    exact (qle ..).trans bot_le
  have v : NL q ≤ NL e := qla _ (l.2.trans inf_le_left)
  change NG ⊥ (d * e) = _
  rw [ngprod]
  refine le_antisymm ?_ ?_
  · apply (ra ..).mp
    have v' : ql (NG ⊥ e) d * e ≤ NL d := by
      apply (la ..).mp
      rw [mul_assoc,qfcomm h e,← mul_assoc]
      exact (qlm _ (qle ..)).trans (qle ..)
    apply (la ..).mp
    have cmp : ql (NL q) (NL d) * ql (NG ⊥ e) d * e ≤ e :=
      qabsL (qdint (qfdiv h)) _ _
    have cmp' : ql (NL q) (NL d) * ql (NG ⊥ e) d * e ≤ NL e := by
      rw [mul_assoc]
      exact (qrm _ v').trans ((qle ..).trans v)
    have y := le_inf cmp' cmp
    rw [← h] at y
    exact y.trans (qle ..)
  · rw [qcy (qfcomm h) (NG ⊥ e) d]
    exact qra _ u

theorem qfrmH (h : QFrame Q) : dbHom (NL (Q := Q)) :=
  ⟨⟨fun _ _ k => qla _ k,fun k => qfrmK (qcy (qfcomm h) _) k,
    fun k l => (qfrmD h k l).le⟩,fun k l => qfrmD h k l,fun _ _ _ f _ => qngsup _ f⟩

def claim_33 : Prop :=
  ∀ (T : Type) [DQ T], QDiv T → bdLax (NL (Q := T)) ∧ bdLax (NR (Q := T))

theorem prove_claim_33 : claim_33 := fun _ _ h => ⟨qngL h,qngR h⟩


def claim_34 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T), QDiv T → Cyc (⊥ : T) →
    (∀ a : T, NL a = NR a ∧ s.u (NL a) = NL (s.u a)) ∧
    ∀ f : X → X → T, QDis s f → QSim s (QMap NL f)

theorem prove_claim_34 : claim_34 := fun _ _ _ s h z => ⟨fun a => ⟨z a,qnlS z s a⟩,fun _ => qliftK (qngL h) (qnlS z s)⟩


def claim_35 : Prop :=
  ∀ (T : Type) [DQ T], QDiv T →
    QBDtransport (NL (Q := T)) ∧ QBDtransport (NR (Q := T))

theorem prove_claim_35 : claim_35 := fun _ _ h => ⟨qtbd (qngL h),qtbd (qngR h)⟩


def claim_36 : Prop :=
  ∀ (T : Type) [DQ T], QFrame T → dbHom (NL (Q := T))

theorem prove_claim_36 : claim_36 := fun _ _ => qfrmH


def claim_37 : Prop :=
  ∀ (T : Type) [DQ T], QFrame T → bdLax (NL (Q := T)) ∧
    ∀ p q r b c : T, QK p q b → QK q r c → dc (NL q) (NL c) (NL b) = NL (bc q c b)

theorem prove_claim_37 : claim_37 := fun _ _ h => ⟨qngL (qfdiv h),fun _ _ _ _ _ k l => qfrmB h k l⟩


def claim_38 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T), QFrame T → ∀ f : X → X → T,
    (QDis s f → QSim s (QMap NL f)) ∧ (QSim s f → QDis s (QMap NL f))

theorem prove_claim_38 : claim_38 := by
  intro T X _ s h f
  have k := qnlS (qcy (qfcomm h) ⊥) s
  exact ⟨qliftK (qngL (qfdiv h)) k,qliftS (qfrmH h).1 k⟩


def claim_39 : Prop :=
  ∀ (T : Type) [DQ T], QFrame T →
    QBDtransport (NL (Q := T)) ∧ QDBtransport (NL (Q := T))

theorem prove_claim_39 : claim_39 := fun _ _ h => ⟨qtbd (qngL (qfdiv h)),qtdb (qfrmH h).1⟩


def claim_40 : Prop :=
  ∀ (T : Type) [DQ T], QFrame T → ∀ a b : T, qj ⊥ (a ⊓ b) = qj ⊥ a ⊓ qj ⊥ b

theorem prove_claim_40 : claim_40 := by
  intro T _ h a b
  refine le_antisymm (le_inf (qjmono _ inf_le_left) (qjmono _ inf_le_right)) ?_
  rw [← h,← h]
  exact qjmul (qcy (qfcomm h) ⊥) a b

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

instance : DecidableLE LF2 := fun x y => inferInstanceAs (Decidable (LF2.leBool x y = true))

def LF2.imp : LF2 → LF2 → LF2
  | .bot, .bot => .top
  | .bot, .p => .top
  | .bot, .q => .top
  | .bot, .r => .top
  | .bot, .top => .top
  | .p, .bot => .q
  | .p, .p => .top
  | .p, .q => .q
  | .p, .r => .top
  | .p, .top => .top
  | .q, .bot => .p
  | .q, .p => .p
  | .q, .q => .top
  | .q, .r => .top
  | .q, .top => .top
  | .r, .bot => .bot
  | .r, .p => .p
  | .r, .q => .q
  | .r, .r => .top
  | .r, .top => .top
  | .top, .bot => .bot
  | .top, .p => .p
  | .top, .q => .q
  | .top, .r => .r
  | .top, .top => .top

noncomputable instance LF2Q : DQ LF2 where
  toCompleteLattice := qFinish LF2
  one := .top
  mul := LF2.inf
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  ql a b := LF2.imp b a
  qr := LF2.imp
  la := by decide
  ra := by decide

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

instance : DecidableLE LC3 := fun x y => inferInstanceAs (Decidable (LC3.leBool x y = true))

def LC3.imp : LC3 → LC3 → LC3
  | .bot, .bot => .top
  | .bot, .k => .top
  | .bot, .top => .top
  | .k, .bot => .bot
  | .k, .k => .k
  | .k, .top => .top
  | .top, .bot => .bot
  | .top, .k => .bot
  | .top, .top => .top

noncomputable instance LC3Q : DQ LC3 where
  toCompleteLattice := qFinish LC3
  one := .k
  mul := LC3.mul
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  ql a b := LC3.imp b a
  qr := LC3.imp
  la := by decide
  ra := by decide

def forkTwo (i : Bool) : LF2 := if i then .p else .q

theorem qfork : (∀ i, QK ⊥ ⊥ (forkTwo i)) ∧
    NL (⨅ i, forkTwo i) = LF2.top ∧ (⨆ i, NL (forkTwo i)) = LF2.r := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i <;> unfold QK QB <;> decide
  · rw [iInf_bool_eq]
    rfl
  · rw [iSup_bool_eq]
    rfl

theorem q3comm : QComm LC3 := by unfold QComm; decide

theorem q3nl (a : LC3) : NL a = if a = ⊥ then ⊤ else ⊥ := by
  cases a <;> rfl

theorem q3inf {I : Type} (f : I → LC3) : NL (⨅ i, f i) = ⨆ i, NL (f i) := by
  by_cases h : ∃ i, f i = ⊥
  · obtain ⟨i,k⟩ := h
    have g : (⨅ i, f i) = ⊥ := bot_unique ((iInf_le _ i).trans_eq k)
    apply le_antisymm
    · exact le_iSup_of_le i (by rw [k,g])
    · exact iSup_le fun j => qla _ (iInf_le f j)
  · have g : (1 : LC3) ≤ ⨅ i, f i := by
      refine le_iInf fun i => ?_
      have p : f i ≠ ⊥ := fun k => h ⟨i,k⟩
      revert p
      cases f i <;> decide
    have k : (⨅ i, f i) ≠ ⊥ := fun e => (show ¬ (1 : LC3) ≤ ⊥ by decide) (g.trans_eq e)
    apply le_antisymm
    · rw [q3nl,ite_eq_right k]; exact bot_le
    · exact iSup_le fun j => qla _ (iInf_le f j)

theorem q3bd : bdHom (NL (Q := LC3)) := by
  have k : ∀ p q b : LC3, QK p q b → QD (NL p) (NL q) (NL b) := by
    unfold QK QB QD QA
    decide
  have l : ∀ p q r b c : LC3, QK p q b → QK q r c →
      dc (NL q) (NL c) (NL b) = NL (bc q c b) := by
    unfold QK QB
    decide
  exact ⟨⟨fun _ _ a => qla _ a,fun j => k _ _ _ j,fun j t => (l _ _ _ _ _ j t).le⟩,
    fun j t => l _ _ _ _ _ j t,fun _ _ _ f _ => q3inf f⟩

theorem q3db : dbHom (NL (Q := LC3)) := by
  have l : ∀ p q r d e : LC3, QD p q d → QD q r e →
      NL (dc q e d) = bc (NL q) (NL e) (NL d) := by
    unfold QD QA
    decide
  exact ⟨⟨fun _ _ a => qla _ a,fun j => qfrmK (qcy q3comm _) j,
    fun j t => (l _ _ _ _ _ j t).le⟩,
    fun j t => l _ _ _ _ _ j t,fun _ _ _ f _ => qngsup _ f⟩

theorem q3cdq : CDQ (1 : LC3) := by
  refine ⟨qcy q3comm _,?_⟩
  unfold DualQ
  decide

def claim_41 : Prop :=
  ∀ (T : Type) [DQ T], QFrame T → bdHom (NL (Q := T))

theorem refute_claim_41 : ¬ claim_41 := by
  intro h
  have k := (h LF2 (fun _ _ => rfl)).2.2 ⊥ ⊥ Bool forkTwo qfork.1
  rw [qfork.2.1,qfork.2.2] at k
  cases k


def claim_42 : Prop :=
  QComm LC3 ∧ ¬ QInt LC3 ∧ (⊤ : LC3) * ⊤ = ⊤ ∧
    qr (⊤ : LC3) ⊤ = ⊤ ∧ qr (⊤ : LC3) ⊥ = ⊥ ∧ qr (⊤ : LC3) 1 = ⊥

theorem prove_claim_42 : claim_42 := ⟨q3comm,by unfold QInt; decide,rfl,rfl,rfl,rfl⟩


def claim_43 : Prop :=
  ¬ QDiv LC3 ∧ ∀ a b c : LC3, NL a = (if a = ⊥ then ⊤ else ⊥) ∧
    (QD a b c ↔ c = ⊥ ∨ a = b ∧ b = c) ∧ (QK a b c ↔ c = ⊤ ∨ a = b ∧ b = c)

theorem prove_claim_43 : claim_43 := by
  refine ⟨fun h => prove_claim_42.2.1 (qdint h),?_⟩
  unfold QD QA QK QB
  decide


def claim_44 : Prop :=
  bdHom (NL (Q := LC3)) ∧ dbHom (NL (Q := LC3)) ∧ ∀ (X : Type) (f : X → X → LC3),
    (QSim (trivI q3comm) f → QDis (trivI q3comm) (QMap NL f)) ∧
    (QDis (trivI q3comm) f → QSim (trivI q3comm) (QMap NL f))

theorem prove_claim_44 : claim_44 := ⟨q3bd,q3db,fun _ _ =>
    ⟨qliftS q3db.1 (fun _ => rfl),qliftK q3bd.1 (fun _ => rfl)⟩⟩


def claim_45 : Prop :=
  (∀ m : LC3, CDQ m ↔ m = 1) ∧ NG (1 : LC3) 1 ≠ NL 1 ∧
    ∀ (X : Type) (f : X → X → LC3), (QSim (trivI q3comm) f → QDis (trivI q3comm) (QMap (NG 1) f)) ∧
    (QDis (trivI q3comm) f → QSim (trivI q3comm) (QMap (NG 1) f)) ∧
    QMap (NG 1) (QMap (NG 1) f) = f

theorem prove_claim_45 : claim_45 := by
  refine ⟨?_,by decide,fun X => (prove_claim_25 LC3 X 1 (trivI q3comm) q3cdq rfl).2⟩
  unfold CDQ Cyc DualQ
  decide

theorem qmvneg (h : QMV Q) : CDQ (⊥ : Q) := by
  have k := qcy h.1 (⊥ : Q)
  refine ⟨k,fun p => ?_⟩
  rw [k p,k (qr p ⊥),h.2,sup_bot_eq]
  exact ⟨rfl,rfl⟩

theorem qmvdiv (h : QMV Q) : QDiv Q := by
  intro a p u
  have k := qmvneg h
  have v : NG ⊥ p ≤ NG ⊥ a := nganti _ u
  have l := h.2 (NG ⊥ a) (NG ⊥ p)
  rw [ngturnR k,sup_eq_left.mpr v] at l
  have x : ql a p * p = a := by
    apply nginj k
    rw [h.1,ngprodR k.1]
    exact l
  exact ⟨x,by rw [h.1,← qcy h.1 a p,x]⟩

theorem qcdqbot (k : QInt Q) (h : QGir Q) : CDQ (⊥ : Q) := by
  obtain ⟨m,z,r⟩ := h
  rw [← qdualbot k r]
  exact ⟨z,r⟩

theorem qmvcon (c : QComm Q) (h : QDiv Q) (z : QGir Q) : QMV Q := by
  have k := qcdqbot (qdint h) z
  refine ⟨c,fun a b => le_antisymm ?_ ?_⟩
  · rw [← ngle k,ngxr k]
    have v : NG ⊥ (a ⊔ b) ≤ NG ⊥ b := nganti _ le_sup_right
    have w : NG ⊥ (a ⊔ b) ≤ NG ⊥ a := nganti _ le_sup_left
    have d := (h v).2
    rw [← d]
    apply qrm
    rw [← qcy c b a,← ngturnR k b a]
    exact (qrgc _).monotone_u w
  · apply sup_le
    · rw [← qcy c b (qr a b)]
      exact qbl ..
    · exact (ra ..).mp (qabsL (qdint h) ..)

theorem qfrmiff : QFrame Q ↔ QComm Q ∧ QDiv Q ∧ ∀ a : Q, a * a = a := by
  constructor
  · intro h
    exact ⟨qfcomm h,qfdiv h,fun a => (h a a).trans (inf_idem _)⟩
  · rintro ⟨_,k,l⟩
    intro a b
    refine le_antisymm (le_inf (qabsR (qdint k) ..) (qabsL (qdint k) ..)) ?_
    exact (l (a ⊓ b)).ge.trans ((qlm _ inf_le_left).trans (qrm _ inf_le_right))

theorem qnlinf (h : QFrame Q) (a : Q) : NL a ⊓ a = ⊥ :=
  bot_unique ((h (NL a) a).ge.trans (qle ..))

theorem qnltop (h : QInt Q) : NL (⊤ : Q) = ⊥ := by
  rw [← h]; exact qlone _

theorem qnlbot : NL (⊥ : Q) = ⊤ :=
  top_unique ((la ..).mp (by rw [qBotR]))

theorem qnlsup (a b : Q) : NL (a ⊔ b) = NL a ⊓ NL b := by
  apply eq_of_forall_le_iff
  intro x
  rw [NL,NL,NL,← la,le_inf_iff,← la,← la,(qrgc x).l_sup,sup_le_iff]

def qBoolFrame (Q : Type) [DQ Q] : Prop :=
  ∀ a : Q, ∃ b : Q, b ⊓ a = ⊥ ∧ a ⊔ b = ⊤

theorem qfrbool (h : QFrame Q) : QGir Q ↔ qBoolFrame Q := by
  have k := qcy (qfcomm h) (⊥ : Q)
  constructor
  · intro u a
    have z := qcdqbot (qdint (qfdiv h)) u
    refine ⟨NL a,qnlinf h a,nginj z ?_⟩
    change NL (a ⊔ NL a) = NL ⊤
    rw [qnlsup,qnltop (qdint (qfdiv h)),inf_comm,qnlinf h]
  · intro u
    have d (a : Q) : NL (NL a) = a := by
      obtain ⟨b,x,y⟩ := u a
      have l : b ≤ NL a := (la ..).mp (by rw [h,x])
      have g : NL (NL a) * b ≤ ⊥ := (qrm _ l).trans (qle ..)
      refine le_antisymm ?_ (qext k a)
      calc NL (NL a) = NL (NL a) * (a ⊔ b) := by rw [y,← qdint (qfdiv h),mul_one]
           _ ≤ a := by rw [(qrgc _).l_sup]; exact sup_le (qabsL (qdint (qfdiv h)) ..) (g.trans bot_le)
    refine ⟨⊥,k,fun a => ?_⟩
    rw [← k a,← k (ql ⊥ a)]
    exact ⟨d a,d a⟩

noncomputable abbrev qHey (T : Type) [Order.Frame T] : DQ T where
  toCompleteLattice := inferInstance
  one := ⊤
  mul := (· ⊓ ·)
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_assoc := inf_assoc
  ql c b := b ⇨ c
  qr a c := a ⇨ c
  la _ _ _ := le_himp_iff.symm
  ra a b c := by change a ⊓ b ≤ c ↔ _; rw [inf_comm a b]; exact le_himp_iff.symm

theorem qheyfr (T : Type) [Order.Frame T] : @QFrame T (qHey T) :=
  fun _ _ => rfl

theorem qinvfix (s : QInv Q) (h : QA p q d) (k : QA q r e) :
    s.u (dc q e d) = dc (s.u q) (s.u d) (s.u e) := by
  rw [qDJ h k,s.rev,qturnR,dc]

theorem qinvbfix (s : QInv Q) (h : QB p q b) (k : QB q r c) :
    s.u (bc q c b) = bc (s.u q) (s.u b) (s.u c) := by
  rw [qBJ h k,qturnR,qturnL,bc]

def QPre {X : Type} (f : X → X → Q) :=
  QEnr QA dc (· ≤ ·) (QDiag f) f

def QOneS {X : Type} (f : X → X → Q) :=
  (∀ x y, ql (f x y) (f x x) * f x x = f x y) ∧
  (∀ x y z, dc (f y y) (f y z) (f x y) ≤ f x z)

def qR34 (x _ : Bool) : LC3 := if x then .top else .bot

theorem qtyped {O A X : Type} {dom cod : A → O} {u : X → O} {a : X → X → A}
    (i : A → A) (j : O → O) (s : ∀ t, dom (i t) = j (cod t))
    (h : ∀ x y, dom (a x y) = u x ∧ cod (a x y) = u y)
    (r : ∀ x y, a x y = i (a y x)) (x : X) : u x = j (u x) :=
  (h x x).1.symm.trans ((congrArg dom (r x x)).trans ((s _).trans (congrArg j (h x x).2)))

def claim_46 : Prop :=
  ∀ (T : Type) [DQ T], QMV T → QDiv T ∧ CDQ (⊥ : T) ∧ QInt T

theorem prove_claim_46 : claim_46 := fun _ _ h => ⟨qmvdiv h,qmvneg h,qdint (qmvdiv h)⟩


def claim_47 : Prop :=
  (∀ (T : Type) [DQ T], QFrame T ↔ QComm T ∧ QDiv T ∧ ∀ a : T, a * a = a) ∧
    (∀ (T : Type) [Order.Frame T], @QFrame T (qHey T)) ∧ @QFrame Prop (qHey Prop) ∧
    (∀ (X : Type) [TopologicalSpace X], @QFrame (TopologicalSpace.Opens X) (qHey _))

theorem prove_claim_47 : claim_47 := ⟨fun _ _ => qfrmiff,fun T _ => qheyfr T,qheyfr _,fun _ _ => qheyfr _⟩


def claim_48 : Prop :=
  ∀ (T : Type) [DQ T], QFrame T → (QGir T ↔ qBoolFrame T)

theorem prove_claim_48 : claim_48 := fun _ _ => qfrbool


def claim_49 : Prop :=
  ∀ (T : Type) [DQ T], QComm T → QDiv T → (QGir T ↔ QMV T)

theorem prove_claim_49 : claim_49 := fun _ _ c h => ⟨qmvcon c h,fun k => ⟨⊥,qmvneg k⟩⟩


def claim_50 : Prop :=
  ∀ (T X : Type) [DQ T] (f : X → X → T), QOneS f → QPre f

theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  have a : QOneS qR34 := by unfold QOneS; decide
  have k := (h LC3 Bool qR34 a).1 true false
  exact (show ¬ QA (qR34 true true) (qR34 false false) (qR34 true false) by unfold QA; decide) k


def claim_51 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T),
    (QOneS f → QSym s f → QPre f) ∧ (QSim s f → QPre f) ∧
    ((∀ x, f x x = 1) → (QPre f ↔ ∀ x y z, f y z * f x y ≤ f x z))

theorem prove_claim_51 : claim_51 := by
  intro T X _ s f
  refine ⟨fun h k => ⟨qdsides k (fun x y => (h.1 x y).symm),fun _ => le_rfl,h.2⟩,
    fun h => ⟨h.2.1,fun _ => le_rfl,fun x y z => (h.2.2.2 x y z).2⟩,?_⟩
  intro a
  constructor
  · exact fun h x y z => by simpa only [QDiag,dc,a,qlone] using h.2.2 x y z
  · exact fun h => ⟨fun x y => by simp only [QDiag,a]; exact qaa _,fun _ => le_rfl,
      fun x y z => by simpa only [QDiag,dc,a,qlone] using h x y z⟩


def claim_52 : Prop :=
  ∀ (O A X : Type) (dom cod : A → O) (u : X → O) (a : X → X → A)
    (i : A → A) (j : O → O), (∀ t, dom (i t) = j (cod t)) →
    (∀ x y, dom (a x y) = u x ∧ cod (a x y) = u y) →
    ((∀ x y, a x y = i (a y x)) ↔
      (∀ x, u x = j (u x)) ∧ ∀ x y, a x y = i (a y x))

theorem prove_claim_52 : claim_52 := fun _ _ _ _ _ _ _ i j s h => ⟨fun r => ⟨qtyped i j s h r,r⟩,And.right⟩


def claim_53 : Prop :=
  ∀ (T : Type) [DQ T] (s : QInv T) (p q r a b : T) (I : Type) (f : I → T),
    (QA p q a → QA q r b → s.u (dc q b a) = dc (s.u q) (s.u a) (s.u b)) ∧
    (QB p q a → QB q r b → s.u (bc q b a) = bc (s.u q) (s.u a) (s.u b)) ∧
    s.u (⨆ i, f i) = (⨆ i, s.u (f i)) ∧ s.u (⨅ i, f i) = (⨅ i, s.u (f i)) ∧ s.u (s.u a) = a

theorem prove_claim_53 : claim_53 := fun _ _ s _ _ _ a _ _ f => ⟨fun h k => qinvfix s h k,fun h k => qinvbfix s h k,
    map_iSup s.u f,map_iInf s.u f,s.inv a⟩

theorem qmvreg (h : QMV Q) (p q b : Q) : QB p q b ↔ p ⊔ q ≤ b := by
  constructor
  · exact qksm (qdint (qmvdiv h))
  · intro l
    rw [QB,qcy h.1 p (qr b p),qcy h.1 q b,h.2,h.2,
      sup_eq_left.mpr (le_sup_left.trans l),sup_eq_left.mpr (le_sup_right.trans l)]
    exact ⟨rfl,rfl⟩

def qmup (r a b : Q) := a * b ⊔ r

theorem qmupr (k : QInt Q) (r a b c : Q) (hc : r ≤ c) :
    r ≤ qmup r a b ∧ r ≤ ql c b ∧ r ≤ qr a c ∧
    (qmup r a b ≤ c ↔ a ≤ ql c b) ∧ (qmup r a b ≤ c ↔ b ≤ qr a c) := by
  refine ⟨le_sup_right,(la ..).mp ((qabsR k ..).trans hc),
    (ra ..).mp ((qabsL k ..).trans hc),?_,?_⟩
  · rw [qmup,sup_le_iff,and_iff_left hc,la]
  · rw [qmup,sup_le_iff,and_iff_left hc,ra]

theorem qmupa (k : QInt Q) (r a b c : Q) :
    qmup r (qmup r a b) c = qmup r a (qmup r b c) := by
  rw [qmup,qmup,qmup,qmup,(qlgc c).l_sup,(qrgc a).l_sup,mul_assoc,
    sup_assoc,sup_assoc (_ * _), sup_eq_right.mpr (qabsR k r c),sup_eq_right.mpr (qabsL k a r)]

noncomputable abbrev qOver (k : QInt Q) (r : Q) : DQ (Set.Ici r) where
  toCompleteLattice := inferInstanceAs (CompleteLattice (Set.Iic (OrderDual.toDual r))ᵒᵈ)
  one := ⟨1,le_top.trans k.ge⟩
  mul a b := ⟨qmup r a.val b.val,le_sup_right⟩
  one_mul a := Subtype.ext (by change 1 * a.val ⊔ r = a.val; rw [one_mul,sup_eq_left.mpr a.property])
  mul_one a := Subtype.ext (by change a.val * 1 ⊔ r = a.val; rw [mul_one,sup_eq_left.mpr a.property])
  mul_assoc a b c := Subtype.ext (qmupa k r a.val b.val c.val)
  ql c b := ⟨ql c.val b.val,(qmupr k r 1 b.val c.val c.property).2.1⟩
  qr a c := ⟨qr a.val c.val,(qmupr k r a.val 1 c.val c.property).2.2.1⟩
  la a b c := (qmupr k r a.val b.val c.val c.property).2.2.2.1
  ra a b c := (qmupr k r a.val b.val c.val c.property).2.2.2.2

theorem qoppS {X : Type} {s : QInv Q} {f : X → X → Q} (a : QSym s f)
    (h : ∀ x y z, dc (f y y) (f y z) (f x y) ≤ f x z) (x y z : X) :
    f y z * qr (f y y) (f x y) ≤ f x z := by
  have l := s.u.monotone (h z y x)
  rw [dc,s.rev,qturnL,qsymR a,qsymR a,qsymR a,qsymR a] at l
  exact l

theorem qoppB {X : Type} {s : QInv Q} {f : X → X → Q} (a : QSym s f)
    (h : ∀ x y z, f x z ≤ bc (f y y) (f y z) (f x y)) (x y z : X) :
    f x z ≤ qr (ql (f y y) (f x y)) (f y z) := by
  have l := s.u.monotone (h z y x)
  rw [bc,qturnL,qturnR,qsymR a,qsymR a,qsymR a,qsymR a] at l
  exact l

def claim_54 : Prop :=
  ∀ (T : Type) [DQ T] (p q b : T),
    (QInt T → QB p q b → p ⊔ q ≤ b) ∧ (QMV T → (QB p q b ↔ p ⊔ q ≤ b))

theorem prove_claim_54 : claim_54 := fun _ _ p q b => ⟨fun h k => qksm h k,fun h => qmvreg h p q b⟩


def claim_55 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (f : X → X → T), QSym s f →
    ((∀ x y, f x y = ql (f x y) (f x x) * f x x) → ∀ x y, QA (f x x) (f y y) (f x y)) ∧
    ((∀ x y z, dc (f y y) (f y z) (f x y) ≤ f x z) →
      ∀ x y z, f y z * qr (f y y) (f x y) ≤ f x z) ∧
    ((∀ x y, f x y = ql (f x x) (qr (f x y) (f x x))) → ∀ x y, QB (f x x) (f y y) (f x y)) ∧
    ((∀ x y z, f x z ≤ bc (f y y) (f y z) (f x y)) →
      ∀ x y z, f x z ≤ qr (ql (f y y) (f x y)) (f y z))

theorem prove_claim_55 : claim_55 := fun _ _ _ _ _ l => ⟨qdsides l,qoppS l,qbsides l,qoppB l⟩


def claim_56 : Prop :=
  ∀ (T : Type) [DQ T] (h : QInt T) (r : T), letI := qOver h r
    (∀ a b : Set.Ici r, (a*b).val = a.val * b.val ⊔ r) ∧
    ((⊥ : Set.Ici r).val = r) ∧
    ∀ a : Set.Ici r, QB ⊥ ⊥ a ↔ QB r r a.val

theorem prove_claim_56 : claim_56 := by
  intro T _ h r
  let _ := qOver h r
  refine ⟨fun _ _ => rfl,rfl,fun a => ?_⟩
  exact ⟨fun k => ⟨congrArg Subtype.val k.1,congrArg Subtype.val k.2⟩,
    fun k => ⟨Subtype.ext k.1,Subtype.ext k.2⟩⟩


def claim_57 : Prop :=
  ∀ (T : Type) [DQ T] (a b c q : T), a ≤ bc q c b ↔ a * qr c q ≤ b

theorem prove_claim_57 : claim_57 := fun _ _ _ _ _ _ => (la ..).symm

def Ap {X T : Type} [CompleteLattice T] (E : X → T) (a : X → X → T) :=
  (∀ x y, a x y ≤ E x ⊓ E y) ∧ (∀ x, a x x = ⊥) ∧ (∀ x y, a x y = a y x) ∧
  ∀ x y z, a x z ⊓ E y ≤ a x y ⊔ a z y

def qPE {X T : Type} [CompleteLattice T] (a : X → X → T) :=
  (∀ x y, a x y = a y x) ∧ ∀ x y z, a y z ⊓ a x y ≤ a x z

def capFlip {X T : Type} [CompleteBooleanAlgebra T] (E : X → T) (a : X → X → T) :=
  fun x y => E x ⊓ E y ⊓ (a x y)ᶜ

def qCO {X T : Type} [CompleteBooleanAlgebra T] (a : X → X → T) :=
  fun x y => (a x y)ᶜ

def qZdiag {X T : Type} (a : X → X → T) := fun x => a x x

theorem qapBound {X T : Type} [CompleteLattice T] {a : X → X → T} (h : qPE a) (x y : X) :
    a x y ≤ a x x ⊓ a y y := by
  have u := h.2 x y x
  have v := h.2 y x y
  rw [h.1 y x,inf_idem] at u v
  exact le_inf u v

theorem qflipinv {X T : Type} [CompleteBooleanAlgebra T] (E : X → T) (a : X → X → T)
    (k : ∀ x y, a x y ≤ E x ⊓ E y) : capFlip E (capFlip E a) = a := by
  funext x y
  simp only [capFlip,compl_inf,compl_compl]
  change (E x ⊓ E y) ⊓ ((E x)ᶜ ⊔ (E y)ᶜ ⊔ a x y) = a x y
  rw [← compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,inf_eq_right.mpr (k x y)]

theorem qapTo {X T : Type} [CompleteBooleanAlgebra T] {E : X → T} {a : X → X → T}
    (h : Ap E a) : qPE (capFlip E a) ∧ qZdiag (capFlip E a) = E := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    simp only [capFlip,h.2.2.1 x y,inf_comm (E x) (E y)]
  · intro x y z
    let b := capFlip E a
    have l (u v : X) : b u v ≤ E u := inf_le_left.trans inf_le_left
    have r (u v : X) : b u v ≤ E v := inf_le_left.trans inf_le_right
    have n (u v : X) : b u v ≤ (a u v)ᶜ := inf_le_right
    change b y z ⊓ b x y ≤ E x ⊓ E z ⊓ (a x z)ᶜ
    refine le_inf (le_inf (inf_le_right.trans (l _ _)) (inf_le_left.trans (r _ _))) ?_
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have v : b y z ⊓ b x y ⊓ a x z ≤ a x y ⊔ a z y :=
      (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans (l _ _)))).trans (h.2.2.2 x y z)
    have u : b y z ⊓ b x y ⊓ a x z ≤ (a x y ⊔ a z y)ᶜ := by
      rw [compl_sup,h.2.2.1 z y]
      exact inf_le_left.trans (le_inf (inf_le_right.trans (n _ _)) (inf_le_left.trans (n _ _)))
    exact (le_inf v u).trans_eq inf_compl_eq_bot
  · funext x
    simp only [qZdiag,capFlip,inf_idem,h.2.1,compl_bot,inf_top_eq]

theorem qapFrom {X T : Type} [CompleteBooleanAlgebra T] {a : X → X → T}
    (h : qPE a) : Ap (qZdiag a) (capFlip (qZdiag a) a) := by
  refine ⟨fun _ _ => inf_le_left,?_,?_,?_⟩
  · intro x
    simp only [qZdiag,capFlip,inf_idem,inf_compl_eq_bot]
  · intro x y
    unfold capFlip qZdiag
    rw [inf_comm (a x x) (a y y),h.1 x y]
  · intro x y z
    let E := qZdiag a
    let D := E x ⊓ E z ⊓ E y
    have h0 : a x y ⊓ a z y ≤ a x z := by rw [h.1 z y,inf_comm]; exact h.2 x y z
    have h1 : (a x z)ᶜ ≤ (a x y)ᶜ ⊔ (a z y)ᶜ := by
      rw [← compl_inf]; exact compl_le_compl_iff_le.mpr h0
    have h2 : D ≤ E x ⊓ E y :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have h3 : D ≤ E z ⊓ E y :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    calc capFlip E a x z ⊓ E y ≤ D ⊓ ((a x y)ᶜ ⊔ (a z y)ᶜ) :=
           le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
             (inf_le_left.trans (inf_le_right.trans h1))
         _ = _ := inf_sup_left _ _ _
         _ ≤ _ := sup_le_sup (inf_le_inf h2 le_rfl) (inf_le_inf h3 le_rfl)

theorem qApAll {X T : Type} [CompleteLattice T] (a : X → X → T) :
    Ap (fun _ => ⊤) a ↔ (∀ x, a x x = ⊥) ∧ (∀ x y, a x y = a y x) ∧
      ∀ x y z, a x z ≤ a x y ⊔ a y z := by
  constructor
  · rintro ⟨_,h,k,l⟩
    refine ⟨h,k,fun x y z => ?_⟩
    simpa only [inf_top_eq,k z y] using l x y z
  · rintro ⟨h,k,l⟩
    refine ⟨fun _ _ => le_inf le_top le_top,h,k,fun x y z => ?_⟩
    rw [inf_top_eq,k z y]
    exact l x y z

theorem qheyNL {T : Type} [CompleteBooleanAlgebra T] (a : T) :
    @NL T (qHey T) a = aᶜ := by
  change a ⇨ ⊥ = aᶜ
  rw [himp_eq,bot_sup_eq]

theorem qheyC {T : Type} [CompleteBooleanAlgebra T] : @CDQ T (qHey T) ⊥ := by
  let _ := qHey T
  have z := qcy (qfcomm (qheyfr T)) ⊥
  refine ⟨z,fun a => ?_⟩
  rw [← z a,← z (ql ⊥ a)]
  change NL (NL a) = a ∧ NL (NL a) = a
  rw [qheyNL,qheyNL,compl_compl]
  exact ⟨rfl,rfl⟩

def qStdS {X T : Type} [Order.Frame T] (a : X → X → T) :=
  let _ := qHey T
  @QSim T (qHey T) X (trivI (qfcomm (qheyfr T))) a

def qStdD {X T : Type} [Order.Frame T] (a : X → X → T) :=
  let _ := qHey T
  @QDis T (qHey T) X (trivI (qfcomm (qheyfr T))) a

theorem qStdPE {X T : Type} [Order.Frame T] (a : X → X → T) :
    qStdS a ↔ qPE a :=
  @qsimFr T (qHey T) X (qheyfr T) a

theorem qstdDual {X T : Type} [CompleteBooleanAlgebra T] (a : X → X → T) :
    (qStdS a → qStdD (qCO a)) ∧ (qStdD a → qStdS (qCO a)) := by
  let _ := qHey T
  have u : QMap NL a = qCO a := funext fun _ => funext fun _ => qheyNL _
  rw [← u]
  have k := prove_claim_38 T X (trivI (qfcomm (qheyfr T))) (qheyfr T) a
  exact ⟨k.2,k.1⟩

theorem qstdRig {X T : Type} [CompleteBooleanAlgebra T] (a : X → X → T)
    (h : ∀ x, a x x = ⊥) :
    qStdD a ↔ Ap (fun _ => ⊤) a := by
  let _ := qHey T
  let s := trivI (qfcomm (qheyfr T))
  have l (b c : T) : bc (⊥ : T) c b = b ⊔ c := by
    change (c ⇨ ⊥) ⇨ b = b ⊔ c
    rw [himp_eq,himp_eq,bot_sup_eq,compl_compl]
  have j (b : T) : QB ⊥ ⊥ b := ⟨(qheyC.2 b).2,(qheyC.2 b).1⟩
  change QDis s a ↔ _
  rw [(prove_claim_17 T X s a).2.2 h,qApAll]
  constructor
  · rintro ⟨u,_,v⟩
    exact ⟨h,u,fun x y z => (v x y z).trans_eq (l ..)⟩
  · rintro ⟨_,u,v⟩
    exact ⟨u,fun _ _ => j _,fun x y z => (v x y z).trans_eq (l ..).symm⟩

theorem qcapComp {T : Type} [CompleteBooleanAlgebra T] (u a : T) (k : a ≤ u) :
    a ⊓ (u ⊓ aᶜ) = ⊥ ∧ a ⊔ (u ⊓ aᶜ) = u := by
  constructor
  · rw [← inf_assoc,inf_eq_left.mpr k,inf_compl_eq_bot]
  · rw [sup_inf_left,sup_compl_eq_top,inf_top_eq,sup_eq_right.mpr k]

def qAsym (x y : Bool) : Prop := x = false ∧ y = true

def qApart2 (x y : Bool) : Prop := x ≠ y

def qPERel {X : Type} (a : X → X → Prop) : Prop :=
  (∀ x y, a x y → a x x ∧ a y y) ∧
    Equivalence (fun x y : {z : X // a z z} => a x.val y.val)

theorem q2iff {X : Type} (a : X → X → Prop) : qStdS a ↔ qPERel a := by
  rw [qStdPE]
  constructor
  · intro h
    refine ⟨fun x y => qapBound h x y,⟨fun x => x.property,?_,?_⟩⟩
    · intro x y k
      exact (h.1 _ _).mp k
    · intro x y z k l
      exact h.2 _ _ _ ⟨l,k⟩
  · rintro ⟨h,k⟩
    have u {x y} (l : a x y) : a y x :=
      k.symm (x := ⟨x,(h x y l).1⟩) (y := ⟨y,(h x y l).2⟩) l
    refine ⟨fun _ _ => propext ⟨u,u⟩,?_⟩
    intro x y z
    change a y z ∧ a x y → a x z
    rintro ⟨l,t⟩
    exact k.trans (x := ⟨x,(h x y t).1⟩) (y := ⟨y,(h x y t).2⟩)
      (z := ⟨z,(h y z l).2⟩) t l

theorem qcoInv {X T : Type} [CompleteBooleanAlgebra T] (a : X → X → T) :
    qCO (qCO a) = a := funext fun _ => funext fun _ => compl_compl _

def claim_58 : Prop :=
  ∀ (X : Type) (a : X → X → Prop), qStdS a ↔ qPERel a

theorem prove_claim_58 : claim_58 := fun _ => q2iff


def claim_59 : Prop :=
  ∀ (X : Type) (a : X → X → Prop), (qStdD a ↔ qPERel (fun x y => ¬ a x y)) ∧
    (qStdS a → qStdD (fun x y => ¬ a x y)) ∧ (qStdD a → qStdS (fun x y => ¬ a x y))

theorem prove_claim_59 : claim_59 := by
  intro X a
  refine ⟨⟨fun k => (q2iff (qCO a)).mp ((qstdDual a).2 k),?_⟩,qstdDual a⟩
  intro k
  have h := (qstdDual (qCO a)).1 ((q2iff _).mpr k)
  rwa [qcoInv] at h


def claim_60 : Prop :=
  ∀ (T X : Type) [CompleteBooleanAlgebra T] (a : X → X → T),
    (∀ b c : T, @bc T (qHey T) ⊥ c b = b ⊔ c) ∧
    ((∀ x, a x x = ⊥) → (qStdD a ↔
      (∀ x y, a x y = a y x) ∧ (∀ x y z, a x z ≤ a x y ⊔ a y z)))

theorem prove_claim_60 : claim_60 := by
  intro T X _ a
  refine ⟨fun b c => ?_,fun k => ?_⟩
  · change (c ⇨ ⊥) ⇨ b = b ⊔ c
    rw [himp_eq,himp_eq,bot_sup_eq,compl_compl]
  · rw [qstdRig a k,qApAll,and_iff_right k]


def claim_61 : Prop :=
  ∀ (T X : Type) [CompleteBooleanAlgebra T] (a : X → X → T),
    (∀ x, a x x = ⊥) → (∀ x y z, a x z ≤ a x y ⊔ a y z) → qStdD a

theorem refute_claim_61 : ¬ claim_61 := by
  intro h
  have d : ∀ x, qAsym x x = ⊥ := by intro x; cases x <;> simp [qAsym]
  have t : ∀ x y z, qAsym x z ≤ qAsym x y ⊔ qAsym y z := by
    intro x y z
    change qAsym x z → qAsym x y ∨ qAsym y z
    cases x <;> cases y <;> cases z <;> simp [qAsym]
  have k := ((qstdRig _ d).mp (h Prop Bool qAsym d t)).2.2.1 false true
  exact Bool.noConfusion (k.mp ⟨rfl,rfl⟩).1


def claim_62 : Prop :=
  ∀ (T X : Type) [CompleteBooleanAlgebra T] (a : X → X → T),
    Ap (fun _ => ⊤) a → qStdS a

theorem refute_claim_62 : ¬ claim_62 := by
  intro h
  have d : Ap (fun _ => ⊤) qApart2 := by
    rw [qApAll]
    refine ⟨fun x => propext ⟨fun k => k rfl,False.elim⟩,fun _ _ => propext ne_comm,?_⟩
    intro x y z
    change x ≠ z → x ≠ y ∨ y ≠ z
    cases x <;> cases y <;> cases z <;> decide
  have k := (qStdPE _).mp (h Prop Bool qApart2 d)
  exact (k.2 false true false ⟨by unfold qApart2; decide,by unfold qApart2; decide⟩) rfl


def claim_63 : Prop :=
  ∀ (T X : Type) [CompleteBooleanAlgebra T] (a : X → X → T),
    Ap (fun _ => ⊤) a ↔ qStdD a ∧ ∀ x, a x x = ⊥

theorem prove_claim_63 : claim_63 := fun _ _ _ a => ⟨fun k => ⟨(qstdRig a k.2.1).mpr k,k.2.1⟩,fun k => (qstdRig a k.2).mp k.1⟩

def claim_64 : Prop :=
  ∀ (T X : Type) [CompleteBooleanAlgebra T] (a : X → X → T),
    (qStdS a → qStdD (qCO a)) ∧ (qStdD a → qStdS (qCO a)) ∧
    qCO (qCO a) = a ∧ qStdS (fun x y : T => x ⊓ y) ∧
    (∀ x : T, x ≠ ⊤ → (x ⊓ x)ᶜ ≠ ⊥) ∧
    (Nontrivial T → ∀ E : T → T, ¬ Ap E (fun x y => (x ⊓ y)ᶜ))

theorem prove_claim_64 : claim_64 := by
  intro T X _ a
  refine ⟨(qstdDual a).1,(qstdDual a).2,qcoInv a,(qStdPE _).mpr ⟨inf_comm,?_⟩,?_,?_⟩
  · exact fun _ _ _ => le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  · intro x h
    rw [inf_idem]
    exact mt compl_eq_bot.mp h
  · intro n E k
    have l := k.2.1 ⊥
    simp at l


def claim_65 : Prop :=
  ∀ (T X : Type) [CompleteBooleanAlgebra T] (E : X → T) (a : X → X → T),
    (Ap E a → qStdS (capFlip E a) ∧ qZdiag (capFlip E a) = E ∧ capFlip E (capFlip E a) = a) ∧
    (qStdS a → Ap (qZdiag a) (capFlip (qZdiag a) a) ∧ capFlip (qZdiag a) (capFlip (qZdiag a) a) = a)

theorem prove_claim_65 : claim_65 := by
  intro T X _ E a
  refine ⟨fun h => ⟨(qStdPE _).mpr (qapTo h).1,(qapTo h).2,qflipinv E a h.1⟩,?_⟩
  intro h
  have k := (qStdPE _).mp h
  exact ⟨qapFrom k,qflipinv _ a (qapBound k)⟩


def claim_66 : Prop :=
  ∀ (T : Type) [CompleteBooleanAlgebra T] (u : T),
    (∀ S : Set (Set.Iic u), IsLUB S (sSup S) ∧ IsGLB S (sInf S)) ∧
    (∀ a b c : Set.Iic u, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) ∧
    ∀ a : T, a ≤ u → u ⊓ aᶜ ≤ u ∧ a ⊓ (u ⊓ aᶜ) = ⊥ ∧ a ⊔ (u ⊓ aᶜ) = u

theorem prove_claim_66 : claim_66 := fun _ _ _ => ⟨fun _ => ⟨isLUB_sSup _,isGLB_sInf _⟩,inf_sup_left,
    fun _ k => ⟨inf_le_left,qcapComp _ _ k⟩⟩

abbrev RelQ (X : Type) := Set (X × X)

def rlI (X : Type) : RelQ X := {p | p.1 = p.2}
def rlM (X : Type) : RelQ X := {p | p.1 ≠ p.2}
def rlOp {X : Type} (a : RelQ X) : RelQ X := {p | (p.2,p.1) ∈ a}
def rlMul {X : Type} (a b : RelQ X) : RelQ X :=
  {p | ∃ y, (p.1,y) ∈ b ∧ (y,p.2) ∈ a}
def rlL {X : Type} (c b : RelQ X) : RelQ X :=
  {p | ∀ x, (x,p.1) ∈ b → (x,p.2) ∈ c}
def rlR {X : Type} (a c : RelQ X) : RelQ X :=
  {p | ∀ z, (p.2,z) ∈ a → (p.1,z) ∈ c}

noncomputable abbrev rlQ (X : Type) : DQ (RelQ X) where
  toCompleteLattice := inferInstance
  one := rlI X
  mul := rlMul
  one_mul a := by change rlMul (rlI X) a = a; ext ⟨x,y⟩; simp [rlMul,rlI]
  mul_one a := by change rlMul a (rlI X) = a; ext ⟨x,y⟩; simp [rlMul,rlI]
  mul_assoc a b c := by
    change rlMul (rlMul a b) c = rlMul a (rlMul b c)
    ext ⟨x,z⟩
    exact ⟨fun ⟨u,k,v,h,l⟩ => ⟨v,⟨u,k,h⟩,l⟩,fun ⟨v,⟨u,k,h⟩,l⟩ => ⟨u,k,v,h,l⟩⟩
  ql := rlL
  qr := rlR
  la a b c := by
    change rlMul a b ⊆ c ↔ a ⊆ rlL c b
    constructor
    · rintro k ⟨y,z⟩ l x h
      exact k (show (x,z) ∈ rlMul a b from ⟨y,h,l⟩)
    · rintro k ⟨x,z⟩ ⟨y,h,l⟩
      exact k l x h
  ra a b c := by
    change rlMul a b ⊆ c ↔ b ⊆ rlR a c
    constructor
    · rintro k ⟨x,y⟩ l z h
      exact k (show (x,z) ∈ rlMul a b from ⟨y,l,h⟩)
    · rintro k ⟨x,z⟩ ⟨y,h,l⟩
      exact k h z l

def rlo (X : Type) : RelQ X ≃o RelQ X where
  toFun := rlOp
  invFun := rlOp
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    change rlOp a ⊆ rlOp b ↔ a ⊆ b
    exact ⟨fun h p hp => @h (p.2,p.1) hp,fun h _ hp => h hp⟩

noncomputable def rlInv (X : Type) : @QInv (RelQ X) (rlQ X) :=
  let _ := rlQ X
  { u := rlo X
    unit := by
      change rlOp (rlI X) = rlI X
      ext ⟨x,y⟩
      exact eq_comm
    rev a b := by
      change rlOp (rlMul a b) = rlMul (rlOp b) (rlOp a)
      ext ⟨x,y⟩
      exact ⟨fun ⟨z,k,l⟩ => ⟨z,l,k⟩,fun ⟨z,k,l⟩ => ⟨z,l,k⟩⟩
    inv _ := rfl }

theorem rlNL {X : Type} (a : RelQ X) : rlL (rlM X) a = (rlOp a)ᶜ := by
  ext ⟨x,y⟩
  change (∀ z, (z,x) ∈ a → z ≠ y) ↔ (y,x) ∉ a
  exact ⟨fun h k => h y k rfl,fun k z h e => k (e ▸ h)⟩

theorem rlNR {X : Type} (a : RelQ X) : rlR a (rlM X) = (rlOp a)ᶜ := by
  ext ⟨x,y⟩
  change (∀ z, (y,z) ∈ a → x ≠ z) ↔ (y,x) ∉ a
  exact ⟨fun h k => h x k rfl,fun k z h e => k (e.symm ▸ h)⟩

theorem rlCDQ (X : Type) : @CDQ (RelQ X) (rlQ X) (rlM X) := by
  refine ⟨fun a => (rlNL a).trans (rlNR a).symm,fun a => ?_⟩
  change rlR (rlL (rlM X) a) (rlM X) = a ∧ rlL (rlM X) (rlR a (rlM X)) = a
  rw [rlNL,rlNR a,rlNR,rlNL]
  have u : (rlOp (rlOp a)ᶜ)ᶜ = a := by
    ext ⟨x,y⟩
    exact not_not
  exact ⟨u,u⟩

def claim_67 : Prop :=
  ∀ X : Type, letI := rlQ X
    (∀ a b : RelQ X, a * b = rlMul a b ∧ (rlInv X).u a = rlOp a) ∧
    (1 : RelQ X) = rlI X ∧ (Nontrivial X → ¬ QComm (RelQ X) ∧ ¬ QInt (RelQ X))

theorem prove_claim_67 : claim_67 := by
  intro X
  let _ := rlQ X
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,rfl,?_⟩
  intro n
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  constructor
  · intro k
    have l := k ({(x,y)} : RelQ X) {(y,x)}
    change rlMul {(x,y)} {(y,x)} = rlMul {(y,x)} {(x,y)} at l
    have j : (y,y) ∈ rlMul {(x,y)} {(y,x)} := ⟨x,rfl,rfl⟩
    rw [l] at j
    obtain ⟨z,t,_⟩ := j
    exact h (congrArg Prod.fst (show (y,z) = (x,y) from t)).symm
  · intro k
    have j : (x,y) ∈ (1 : RelQ X) := by rw [k]; exact Set.mem_univ _
    exact h j


def claim_68 : Prop :=
  ∀ X : Type, letI := rlQ X
    CDQ (rlM X) ∧ (rlInv X).u (rlM X) = rlM X ∧
    (∀ a : RelQ X, NG (rlM X) a = (rlOp a)ᶜ) ∧
    (Nontrivial X → NG (rlM X) 1 ≠ NL 1)

theorem prove_claim_68 : claim_68 := by
  intro X
  let _ := rlQ X
  refine ⟨rlCDQ X,?_,rlNL,?_⟩
  · change rlOp (rlM X) = rlM X
    ext ⟨x,y⟩
    exact ne_comm
  · intro n
    obtain ⟨x,y,h⟩ := exists_pair_ne X
    rw [qngone,NL,qlone]
    intro k
    have l : (x,y) ∈ rlM X := h
    rw [k] at l
    exact l

structure PC (X : Type) [TopologicalSpace X] where
  dom : TopologicalSpace.Opens X
  val : ↥dom → ℝ
  cont : Continuous val

variable {X₀ : Type} [TopologicalSpace X₀]

def sameAt (f g : PC X₀) : Set X₀ :=
  {x | ∃ (h : x ∈ f.dom) (k : x ∈ g.dom), f.val ⟨x,h⟩ = g.val ⟨x,k⟩}

def oa (f g : PC X₀) : TopologicalSpace.Opens X₀ :=
  ⟨interior (sameAt f g),isOpen_interior⟩

def oneg (u : TopologicalSpace.Opens X₀) : TopologicalSpace.Opens X₀ :=
  ⟨interior (u : Set X₀)ᶜ,isOpen_interior⟩

def ob (f g : PC X₀) := oneg (oa f g)

def voidpc (X : Type) [TopologicalSpace X] : PC X where
  dom := ⊥
  val _ := 0
  cont := continuous_const

theorem oflip (f g : PC X₀) : sameAt f g = sameAt g f := by
  ext x
  exact ⟨fun ⟨h,k,l⟩ => ⟨k,h,l.symm⟩,fun ⟨h,k,l⟩ => ⟨k,h,l.symm⟩⟩

theorem odiag (f : PC X₀) : oa f f = f.dom := by
  have k : sameAt f f = (f.dom : Set X₀) := by
    ext x
    exact ⟨fun ⟨h,_,_⟩ => h,fun h => ⟨h,h,rfl⟩⟩
  apply SetLike.coe_injective
  change interior (sameAt f f) = _
  rw [k,f.dom.isOpen.interior_eq]

theorem oas (X : Type) [TopologicalSpace X] : qStdS (oa (X₀ := X)) := by
  apply (qStdPE _).mpr
  constructor
  · intro f g
    apply TopologicalSpace.Opens.ext
    exact congrArg interior (oflip f g)
  · intro f g h
    let U := oa g h ⊓ oa f g
    change (U : Set X) ⊆ interior (sameAt f h)
    apply interior_maximal _ U.isOpen
    rintro x ⟨a,b⟩
    have m : x ∈ sameAt g h := interior_subset a
    have n : x ∈ sameAt f g := interior_subset b
    obtain ⟨r,t,w⟩ := m
    obtain ⟨p,_,v⟩ := n
    exact ⟨p,t,v.trans w⟩

theorem onegAdj (u v : TopologicalSpace.Opens X₀) :
    v ≤ oneg u ↔ v ⊓ u ≤ ⊥ := by
  constructor
  · intro h x k
    have j : x ∈ interior (u : Set X₀)ᶜ := h k.1
    exact (interior_subset j) k.2
  · intro h
    change (v : Set X₀) ⊆ interior (u : Set X₀)ᶜ
    exact interior_maximal (fun _ k l => h ⟨k,l⟩) v.isOpen

theorem onegNL (u : TopologicalSpace.Opens X₀) :
    oneg u = @NL _ (qHey _) u := by
  change oneg u = (u ⇨ ⊥)
  exact eq_of_forall_le_iff fun v => (onegAdj u v).trans le_himp_iff.symm

theorem obs (X : Type) [TopologicalSpace X] : qStdD (ob (X₀ := X)) := by
  let _ := qHey (TopologicalSpace.Opens X)
  have e : ob (X₀ := X) = QMap NL oa := funext fun _ => funext fun _ => onegNL _
  rw [e]
  have f := qheyfr (TopologicalSpace.Opens X)
  exact (prove_claim_38 _ _ (trivI (qfcomm f)) f oa).2 (oas X)

theorem oreg (u : TopologicalSpace.Opens X₀) :
    ((oneg (oneg u) : TopologicalSpace.Opens X₀) : Set X₀) = interior (closure (u : Set X₀)) := by
  change interior (interior (u : Set X₀)ᶜ)ᶜ = _
  rw [← closure_eq_compl_interior_compl]

def claim_69 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], qStdS (oa (X₀ := X)) ∧ ∀ f : PC X, oa f f = f.dom

theorem prove_claim_69 : claim_69 := fun X _ => ⟨oas X,odiag⟩


def claim_70 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], qStdD (ob (X₀ := X)) ∧
    (∀ f g : PC X, ob f g = @NL _ (qHey _) (oa f g)) ∧
    (∀ (f : PC X) (U : TopologicalSpace.Opens X), U ≤ ob f f ↔ Disjoint U f.dom)

theorem prove_claim_70 : claim_70 := by
  intro X _
  refine ⟨obs X,fun _ _ => onegNL _,fun f U => ?_⟩
  rw [ob,odiag,onegAdj,disjoint_iff_inf_le]


def claim_71 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (u : TopologicalSpace.Opens X),
    @QB _ (qHey _) ⊥ ⊥ u ↔ interior (closure (u : Set X)) = u

theorem prove_claim_71 : claim_71 := by
  intro X _ u
  let _ := qHey (TopologicalSpace.Opens X)
  rw [qfix (qcy (qfcomm (qheyfr _)) ⊥),← oreg u]
  change NL (NL u) = u ↔ _
  rw [← onegNL,← onegNL]
  exact SetLike.coe_injective.eq_iff.symm


def claim_72 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], (∃ E, Ap E (ob (X₀ := X))) ↔ IsEmpty X

theorem prove_claim_72 : claim_72 := by
  intro X _
  constructor
  · rintro ⟨E,h⟩
    refine ⟨fun x => ?_⟩
    have p := h.2.1 (voidpc X)
    rw [ob,odiag] at p
    have u : x ∈ oneg (voidpc X).dom := by
      change x ∈ interior (∅ : Set X)ᶜ
      simp
    rw [p] at u
    exact u
  · intro h
    have l (u v : TopologicalSpace.Opens X) : u = v := by
      ext x; exact isEmptyElim x
    exact ⟨fun _ => ⊥,fun _ _ => (l _ _).le,fun _ => l _ _,fun _ _ => l _ _,
      fun _ _ _ => (l _ _).le⟩

abbrev UIT := ↥unitInterval
abbrev SUI := sSupHom UIT UIT

noncomputable def sUjoined (S : Set SUI) : SUI where
  toFun x := ⨆ f : S, f.val x
  map_sSup' A := by
    apply le_antisymm
    · refine iSup_le fun f => ?_
      rw [map_sSup]
      refine sSup_le ?_
      rintro _ ⟨x,hx,rfl⟩
      exact (le_iSup (fun g : S => g.val x) f).trans
        (le_sSup (Set.mem_image_of_mem _ hx))
    · refine sSup_le ?_
      rintro _ ⟨x,hx,rfl⟩
      exact iSup_le fun f => (OrderHomClass.mono f.val (le_sSup hx)).trans
        (le_iSup (fun g : S => g.val (sSup A)) f)

theorem sUjoinIs (S : Set SUI) : IsLUB S (sUjoined S) :=
  ⟨fun f hf x => le_iSup (fun g : S => g.val x) ⟨f,hf⟩,
    fun _ k x => iSup_le fun f : S => k f.property x⟩

noncomputable abbrev sUlat : CompleteLattice SUI :=
  @completeLatticeOfSup SUI inferInstance ⟨sUjoined⟩ sUjoinIs

noncomputable def sUstar (f : SUI) (y : UIT) : UIT := sSup {x | f x ≤ y}

theorem sUgc (f : SUI) : GaloisConnection f (sUstar f) := by
  intro x y
  constructor
  · intro k
    exact le_sSup (s := {a | f a ≤ y}) k
  · intro k
    refine (OrderHomClass.mono f k).trans ?_
    rw [sUstar,map_sSup]
    refine sSup_le ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hz

noncomputable def sUL (c b : SUI) := sUjoined {a : SUI | a.comp b ≤ c}

noncomputable def sUR (a c : SUI) := sUjoined {b : SUI | a.comp b ≤ c}

theorem sULa (a b c : SUI) : a.comp b ≤ c ↔ a ≤ sUL c b := by
  constructor
  · intro k
    exact (sUjoinIs {f : SUI | f.comp b ≤ c}).1 k
  · intro k x
    exact (k (b x)).trans (iSup_le fun f : {g : SUI | g.comp b ≤ c} => f.property x)

theorem sURa (a b c : SUI) : a.comp b ≤ c ↔ b ≤ sUR a c := by
  constructor
  · intro k
    exact (sUjoinIs {f : SUI | a.comp f ≤ c}).1 k
  · intro k x
    refine (OrderHomClass.mono a (k x)).trans ?_
    change a (⨆ f : {g : SUI | a.comp g ≤ c}, f.val x) ≤ c x
    rw [map_iSup]
    exact iSup_le fun f => f.property x

noncomputable abbrev sUQ : DQ SUI where
  toCompleteLattice := sUlat
  one := sSupHom.id UIT
  mul := sSupHom.comp
  one_mul := sSupHom.id_comp
  mul_one := sSupHom.comp_id
  mul_assoc := sSupHom.comp_assoc
  ql := sUL
  qr := sUR
  la := sULa
  ra := sURa

theorem sUflip (x y : UIT) : unitInterval.symm x ≤ y ↔ unitInterval.symm y ≤ x := by
  change (1 : ℝ) - x.val ≤ y.val ↔ (1 : ℝ) - y.val ≤ x.val
  constructor <;> intro h <;> linarith

theorem sUflip' (x y : UIT) : x ≤ unitInterval.symm y ↔ y ≤ unitInterval.symm x := by
  change x.val ≤ (1 : ℝ) - y.val ↔ y.val ≤ (1 : ℝ) - x.val
  constructor <;> intro h <;> linarith

theorem sUgcj (f : SUI) :
    GaloisConnection (fun x => unitInterval.symm (sUstar f (unitInterval.symm x)))
      (fun y => unitInterval.symm (f (unitInterval.symm y))) := by
  intro x y
  rw [sUflip,← sUgc,sUflip']

noncomputable def sUj (f : SUI) : SUI where
  toFun x := unitInterval.symm (sUstar f (unitInterval.symm x))
  map_sSup' _ := (sUgcj f).l_sSup_eq_sSup_image

theorem sUjj (f : SUI) : sUj (sUj f) = f := by
  have k : sUstar (sUj f) = fun y => unitInterval.symm (f (unitInterval.symm y)) :=
    funext fun y => eq_of_forall_le_iff fun a =>
      ((sUgc (sUj f) a y).symm.trans (sUgcj f a y))
  apply DFunLike.ext
  intro x
  change unitInterval.symm (sUstar (sUj f) (unitInterval.symm x)) = f x
  rw [k,unitInterval.symm_symm,unitInterval.symm_symm]

theorem sUjle {f g : SUI} (k : f ≤ g) : sUj f ≤ sUj g := by
  intro x
  change unitInterval.symm (sUstar f (unitInterval.symm x)) ≤
    unitInterval.symm (sUstar g (unitInterval.symm x))
  rw [sUflip,unitInterval.symm_symm,← sUgc]
  exact (k _).trans ((sUgc g).l_u_le _)

noncomputable def sUinv : @QInv SUI sUQ :=
  let _ := sUQ
  { u := { toFun := sUj
           invFun := sUj
           left_inv := sUjj
           right_inv := sUjj
           map_rel_iff' := by
             intro f g
             change sUj f ≤ sUj g ↔ f ≤ g
             exact ⟨fun h => by simpa only [sUjj] using sUjle h, sUjle⟩ }
    unit := by
      have k (x : UIT) : sUstar (sSupHom.id UIT) x = x :=
        eq_of_forall_le_iff fun y => (sUgc (sSupHom.id UIT) y x).symm
      change sUj (sSupHom.id UIT) = sSupHom.id UIT
      apply DFunLike.ext
      intro x
      change unitInterval.symm (sUstar (sSupHom.id UIT) (unitInterval.symm x)) = x
      rw [k,unitInterval.symm_symm]
    rev f g := by
      have k (x : UIT) : sUstar (f.comp g) x = sUstar g (sUstar f x) := by
        apply eq_of_forall_le_iff
        intro y
        rw [← sUgc,← sUgc,← sUgc,sSupHom.comp_apply]
      change sUj (f.comp g) = (sUj g).comp (sUj f)
      apply DFunLike.ext
      intro x
      change unitInterval.symm (sUstar (f.comp g) (unitInterval.symm x)) =
        unitInterval.symm (sUstar g (unitInterval.symm (unitInterval.symm (sUstar f (unitInterval.symm x)))))
      rw [k,unitInterval.symm_symm]
    inv := sUjj }

noncomputable def sUenv (g : UIT → UIT) : SUI where
  toFun x := sSup (g '' Set.Iio x)
  map_sSup' A := by
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro _ ⟨x,hx,rfl⟩
      have v : ∃ a ∈ A, x < a := by
        by_contra! k
        exact (not_lt_of_ge (sSup_le k)) hx
      obtain ⟨a,ha,e⟩ := v
      exact (le_sSup (s := g '' Set.Iio a) ⟨x,e,rfl⟩).trans
        (le_sSup (Set.mem_image_of_mem _ ha))
    · rintro _ ⟨x,hx,rfl⟩
      refine sSup_le ?_
      rintro _ ⟨z,hz,rfl⟩
      exact le_sSup ⟨z,lt_of_lt_of_le hz (le_sSup hx),rfl⟩

noncomputable def sUN (f : SUI) := sUenv (sUstar f)

theorem sUNge (f : SUI) {x y : UIT} (k : f x < y) : x ≤ sUN f y :=
  ((sUgc f).le_u_l x).trans (le_sSup (s := sUstar f '' Set.Iio y) ⟨f x,k,rfl⟩)

theorem sUgcL (f : SUI) : (sUN f).comp f ≤ sSupHom.id UIT := by
  intro x
  change sSup (sUstar f '' Set.Iio (f x)) ≤ x
  refine sSup_le ?_
  rintro _ ⟨y,k,rfl⟩
  exact le_of_not_gt fun t => (not_le_of_gt k) ((sUgc f x y).mpr t.le)

theorem sUgcR (f : SUI) : f.comp (sUN f) ≤ sSupHom.id UIT := by
  intro x
  apply (sUgc f _ x).mpr
  change sSup (sUstar f '' Set.Iio x) ≤ sUstar f x
  refine sSup_le ?_
  rintro _ ⟨y,k,rfl⟩
  exact (sUgc f).monotone_u (le_of_lt k)

theorem sUisL {f g : SUI} (k : g.comp f ≤ sSupHom.id UIT) : g ≤ sUN f := by
  intro x
  by_contra! v
  obtain ⟨y,a,b⟩ := exists_between v
  have l : x ≤ f y := le_of_not_gt fun h => a.not_ge (sUNge f h)
  exact b.not_ge ((OrderHomClass.mono g l).trans (k y))

theorem sUisR {f g : SUI} (k : f.comp g ≤ sSupHom.id UIT) : g ≤ sUN f := by
  intro x
  have v : sSup (Set.Iio x) = x := by
    refine le_antisymm (sSup_le fun y h => le_of_lt h) ?_
    by_contra! u
    obtain ⟨y,k',l⟩ := exists_between u
    exact k'.not_ge (le_sSup (s := Set.Iio x) l)
  calc g x = sSup (g '' Set.Iio x) := by rw [← map_sSup,v]
       _ ≤ sUN f x := by
         refine sSup_le ?_
         rintro _ ⟨y,h,rfl⟩
         exact sUNge f (lt_of_le_of_lt (k y) h)

theorem sUleft (f : SUI) : sUL (sSupHom.id UIT) f = sUN f :=
  le_antisymm (sUisL ((sULa ..).mpr le_rfl)) ((sULa ..).mp (sUgcL f))

theorem sUright (f : SUI) : sUR f (sSupHom.id UIT) = sUN f :=
  le_antisymm (sUisR ((sURa ..).mpr le_rfl)) ((sURa ..).mp (sUgcR f))

theorem sUNN (f : SUI) : sUN (sUN f) = f := by
  refine le_antisymm ?_ (sUisL (sUgcR f))
  intro x
  by_contra! v
  obtain ⟨y,a,b⟩ := exists_between v
  exact b.not_ge ((OrderHomClass.mono (sUN (sUN f)) (sUNge f a)).trans (sUgcL (sUN f) y))

theorem sUcdq : @CDQ SUI sUQ (sSupHom.id UIT) := by
  refine ⟨fun f => (sUleft f).trans (sUright f).symm,fun f => ?_⟩
  change sUR (sUL (sSupHom.id UIT) f) (sSupHom.id UIT) = f ∧
    sUL (sSupHom.id UIT) (sUR f (sSupHom.id UIT)) = f
  rw [sUleft,sUright f,sUright,sUleft,sUNN]
  exact ⟨rfl,rfl⟩

noncomputable def sUbump (a : UIT) := sUenv fun _ => a

theorem sUbumpE {x : UIT} (k : ⊥ < x) (a : UIT) : sUbump a x = a := by
  change sSup ((fun _ : UIT => a) '' Set.Iio x) = a
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨⊥,k,rfl⟩)
  rintro _ ⟨_,_,rfl⟩
  exact le_rfl

theorem sUnon : ¬ @QComm SUI sUQ ∧ ¬ @QInt SUI sUQ := by
  obtain ⟨x,k,l⟩ := exists_between (bot_lt_top : (⊥ : UIT) < ⊤)
  constructor
  · intro h
    have r := DFunLike.congr_fun (h (sUbump x) (sUbump ⊤)) x
    change sUbump x (sUbump ⊤ x) = sUbump ⊤ (sUbump x x) at r
    rw [sUbumpE k,sUbumpE bot_lt_top,sUbumpE k,sUbumpE k] at r
    exact l.ne r
  · intro h
    let _ := sUQ
    have a : sUbump ⊤ ≤ (1 : SUI) := le_top.trans h.ge
    have r : sUbump ⊤ x ≤ x := a x
    rw [sUbumpE k] at r
    exact l.not_ge r

def claim_73 : Prop :=
  let _ := sUQ
  ¬ QComm SUI ∧ ¬ QInt SUI ∧ (1 : SUI) = sSupHom.id UIT ∧
    ∀ f g : SUI, f * g = f.comp g ∧ GaloisConnection f (sUstar f) ∧
      ∀ x : UIT, (sUinv.u f x : ℝ) = 1 - (sUstar f (unitInterval.symm x) : ℝ)

theorem prove_claim_73 : claim_73 := ⟨sUnon.1,sUnon.2,rfl,fun f _ => ⟨rfl,sUgc f,fun _ => rfl⟩⟩


def claim_74 : Prop :=
  let _ := sUQ
  CDQ (1 : SUI) ∧ sUinv.u 1 = 1 ∧
    (∀ f : SUI, NG 1 f = sUN f ∧ qr f 1 = sUN f ∧ sUN (sUN f) = f) ∧
    NG (1 : SUI) 1 ≠ NL 1

theorem prove_claim_74 : claim_74 := by
  let _ := sUQ
  refine ⟨sUcdq,sUinv.unit,fun f => ⟨sUleft f,sUright f,sUNN f⟩,?_⟩
  rw [qngone,NL,qlone]
  intro h
  have a : (1 : SUI) = ⊤ := by
    apply top_unique
    exact le_of_eq (show (⊤ : SUI) = 1 from (mul_one _).symm.trans (by rw [h,qBotR]))
  exact sUnon.2 a

open scoped ENNReal

abbrev LvT := Multiplicative (ℝ≥0∞ᵒᵈ)

noncomputable abbrev LvT.quant : DQ LvT where
  toCompleteLattice := inferInstanceAs (CompleteLattice (ℝ≥0∞ᵒᵈ))
  toMonoid := inferInstance
  ql x y := Multiplicative.ofAdd (OrderDual.toDual (x.toAdd.ofDual - y.toAdd.ofDual))
  qr x y := Multiplicative.ofAdd (OrderDual.toDual (y.toAdd.ofDual - x.toAdd.ofDual))
  la x y z := (show z.toAdd.ofDual ≤ x.toAdd.ofDual + y.toAdd.ofDual ↔ _ from tsub_le_iff_right.symm)
  ra x y z := (show z.toAdd.ofDual ≤ x.toAdd.ofDual + y.toAdd.ofDual ↔ _ from tsub_le_iff_left.symm)

def LvT.dual (x : ℝ≥0∞) : LvT := Multiplicative.ofAdd (OrderDual.toDual x)

theorem LvT.comm : @QComm LvT LvT.quant := by
  intro x y
  exact add_comm x.toAdd.ofDual y.toAdd.ofDual

theorem LvT.div : @QDiv LvT LvT.quant := by
  intro x y h
  have q : y.toAdd.ofDual ≤ x.toAdd.ofDual := h
  exact ⟨tsub_add_cancel_of_le q,add_tsub_cancel_of_le q⟩

noncomputable def LvT.inv : @QInv LvT LvT.quant := by
  let _ := LvT.quant
  exact ⟨OrderIso.refl LvT,rfl,LvT.comm,fun _ => rfl⟩

theorem LvT.cond (p q : ℝ≥0∞) : q - p = if p < q then q - p else 0 := by
  split
  · rfl
  exact tsub_eq_zero_of_le (le_of_not_gt (by assumption))

def claim_75 : Prop :=
  let _ := LvT.quant
  QComm LvT ∧ QInt LvT ∧ QDiv LvT ∧
   LvT.dual 0 = ⊤ ∧ LvT.dual ∞ = ⊥ ∧ (1 : LvT) = LvT.dual 0 ∧
   ∀ p q : ℝ≥0∞, (LvT.dual p ≤ LvT.dual q ↔ q ≤ p) ∧
     LvT.dual p * LvT.dual q = LvT.dual (p + q) ∧
     LvT.dual p * LvT.dual ∞ = LvT.dual ∞ ∧ LvT.dual ∞ * LvT.dual p = LvT.dual ∞ ∧
     qr (LvT.dual p) (LvT.dual q) = LvT.dual (if p < q then q - p else 0) ∧
     ql (LvT.dual q) (LvT.dual p) = qr (LvT.dual p) (LvT.dual q) ∧
     (p < ∞ → ∞ - p = ∞) ∧ ((∞ : ℝ≥0∞) - ∞ = 0)

theorem prove_claim_75 : claim_75 :=
  ⟨LvT.comm,rfl,LvT.div,rfl,rfl,rfl,fun p q => ⟨Iff.rfl,rfl,
    congrArg LvT.dual (add_top p),congrArg LvT.dual (top_add p),
    congrArg LvT.dual (LvT.cond p q),rfl,fun h => ENNReal.top_sub h.ne,ENNReal.sub_top⟩⟩

theorem LvT.da (p q x : ℝ≥0∞) :
    @QD LvT LvT.quant (LvT.dual p) (LvT.dual q) (LvT.dual x) ↔ max p q ≤ x := by
  let _ := LvT.quant
  have e : LvT.dual x ≤ LvT.dual p ⊓ LvT.dual q ↔ max p q ≤ x := by
    rw [le_inf_iff,max_le_iff]
    exact Iff.rfl
  exact ⟨fun h => e.mp h.2,fun h => ⟨⟨(LvT.div (show LvT.dual x ≤ LvT.dual p from
    (max_le_iff.mp h).1)).1,(LvT.div (show LvT.dual x ≤ LvT.dual q from
      (max_le_iff.mp h).2)).2⟩,e.mpr h⟩⟩

theorem LvT.swap (e d q : ℝ≥0∞) (a : q ≤ e) (b : q ≤ d) :
    e - q + d = e + (d - q) := by
  calc
    _ = e - q + (q + (d - q)) := by rw [add_tsub_cancel_of_le b]
    _ = _ := by rw [← add_assoc,tsub_add_cancel_of_le a]

def claim_76 : Prop :=
  let _ := LvT.quant
  (∀ p q x, QD (LvT.dual p) (LvT.dual q) (LvT.dual x) ↔ max p q ≤ x) ∧
  ∀ p q r d e, QD (LvT.dual p) (LvT.dual q) (LvT.dual d) →
    QD (LvT.dual q) (LvT.dual r) (LvT.dual e) →
    dc (LvT.dual q) (LvT.dual e) (LvT.dual d) = LvT.dual (e - q + d) ∧
    e - q + d = e + (d - q) ∧ QD (LvT.dual p) (LvT.dual r) (LvT.dual (e - q + d))

theorem prove_claim_76 : claim_76 := by
  refine ⟨LvT.da,?_⟩
  intro p q r d e h k
  obtain ⟨a,b⟩ := max_le_iff.mp ((LvT.da _ _ _).mp h)
  obtain ⟨i,j⟩ := max_le_iff.mp ((LvT.da _ _ _).mp k)
  have v := LvT.swap e d q i b
  refine ⟨rfl,v,(LvT.da _ _ _).mpr (max_le (a.trans le_add_self) ?_)⟩
  rw [v]
  exact j.trans le_self_add

def LvT.fit (p x : ℝ≥0∞) : Prop := x ≤ p ∧ p - (p - x) = x

theorem LvT.bi (p q x : ℝ≥0∞) :
    @QK LvT LvT.quant (LvT.dual p) (LvT.dual q) (LvT.dual x) ↔
    LvT.fit p x ∧ LvT.fit q x := by
  let _ := LvT.quant
  have h : LvT.dual p ⊔ LvT.dual q ≤ LvT.dual x ↔ x ≤ p ∧ x ≤ q :=
    sup_le_iff
  exact ⟨fun ⟨⟨a,b⟩,d⟩ => ⟨⟨(h.mp d).1,a⟩,(h.mp d).2,b⟩,
    fun ⟨⟨a,b⟩,⟨i,j⟩⟩ => ⟨⟨b,j⟩,h.mpr ⟨a,i⟩⟩⟩

theorem LvT.fitFin {p : ℝ≥0∞} (hp : p ≠ ∞) (x) : LvT.fit p x ↔ x ≤ p :=
  ⟨And.left, fun h => ⟨h,ENNReal.sub_sub_cancel hp h⟩⟩

theorem LvT.fitTop (x) : LvT.fit ∞ x ↔ x = 0 ∨ x = ∞ := by
  by_cases h : x = ∞
  · subst x
    simp [LvT.fit]
  simp [LvT.fit,ENNReal.top_sub h,h,eq_comm]

theorem LvT.fitOne {p x : ℝ≥0∞} (hp : p ≠ ∞) :
    LvT.fit p x ∧ LvT.fit ∞ x ↔ x = 0 := by
  rw [LvT.fitFin hp,LvT.fitTop]
  exact ⟨fun h => h.2.resolve_right (ne_top_of_le_ne_top hp h.1),fun h =>
    ⟨h.symm ▸ (show (0 : ℝ≥0∞) ≤ p from zero_le),Or.inl h⟩⟩

def claim_77 : Prop :=
  let _ := LvT.quant
  ∀ p q x, QK (LvT.dual p) (LvT.dual q) (LvT.dual x) ↔
    if p < ∞ ∧ q < ∞ then x ≤ min p q
    else if p = ∞ ∧ q = ∞ then x = 0 ∨ x = ∞ else x = 0

theorem prove_claim_77 : claim_77 := by
  intro p q x
  rw [LvT.bi]
  rcases eq_or_ne p ∞ with rfl|a <;> rcases eq_or_ne q ∞ with rfl|b
  · simp [LvT.fitTop]
  · simp only [lt_self_iff_false,false_and,b,true_and,ite_false,and_comm (a := LvT.fit ∞ x)]
    exact LvT.fitOne b
  · simpa only [lt_self_iff_false,and_false,a,false_and,ite_false] using
      (LvT.fitOne (x := x) a)
  · rw [ite_eq_left ⟨lt_top_iff_ne_top.mpr a,lt_top_iff_ne_top.mpr b⟩,
        LvT.fitFin a,LvT.fitFin b,le_min_iff]

theorem LvT.subPair {q c : ℝ≥0∞} (hq : q ≠ ∞) (hc : c ≤ q) (b : ℝ≥0∞) :
    b - (q - c) = (b + c) - q := by
  apply eq_of_forall_ge_iff
  intro z
  rw [tsub_le_iff_right,tsub_le_iff_right,
      ← ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hq hc) (b := b),add_assoc,
        tsub_add_cancel_of_le hc]

noncomputable def LvT.bProd (q c b : ℝ≥0∞) : ℝ≥0∞ :=
  if min c b < ∞ ∧ q = ∞ then 0
  else if q = ∞ then ∞ else ENNReal.ofReal (max 0 (c.toReal - q.toReal + b.toReal))

theorem LvT.bProdFin {q c b : ℝ≥0∞} (hq : q ≠ ∞) (hc : c ≤ q) (hb : b ≤ q) :
    LvT.bProd q c b = (b + c) - q := by
  have a := ne_top_of_le_ne_top hq hc
  have i := ne_top_of_le_ne_top hq hb
  rw [LvT.bProd,ite_eq_right (fun h => hq h.2),ite_eq_right hq,
    show c.toReal - q.toReal + b.toReal = (b + c).toReal - q.toReal by
      rw [ENNReal.toReal_add i a]; ring,
    ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hq,
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨i,a⟩)]

theorem LvT.bPair {q c b : ℝ≥0∞} (hc : LvT.fit q c) (hb : LvT.fit q b) :
    b - (q - c) = LvT.bProd q c b ∧ c - (q - b) = LvT.bProd q c b := by
  by_cases h : q = ∞
  · subst q
    rcases (LvT.fitTop _).mp hc with rfl|rfl <;>
      rcases (LvT.fitTop _).mp hb with rfl|rfl <;> simp [LvT.bProd]
  rw [LvT.bProdFin h hc.1 hb.1,LvT.subPair h hc.1,LvT.subPair h hb.1,add_comm c b]
  exact ⟨rfl,rfl⟩

theorem LvT.fitComp {p q c b : ℝ≥0∞}
    (a : LvT.fit p b) (i : LvT.fit q b) (j : LvT.fit q c) :
    LvT.fit p (b - (q - c)) := by
  by_cases h : p = ∞
  · subst p
    rw [LvT.fitTop]
    rcases (LvT.fitTop _).mp a with rfl|rfl
    · exact Or.inl (zero_tsub _)
    obtain rfl := top_unique i.1
    rcases (LvT.fitTop _).mp j with rfl|rfl <;> simp
  exact (LvT.fitFin h _).mpr (tsub_le_self.trans a.1)

def claim_78 : Prop :=
  let _ := LvT.quant
  ∀ p q r b c, QK (LvT.dual p) (LvT.dual q) (LvT.dual b) →
    QK (LvT.dual q) (LvT.dual r) (LvT.dual c) →
    bc (LvT.dual q) (LvT.dual c) (LvT.dual b) = LvT.dual (LvT.bProd q c b) ∧
    bc (LvT.dual q) (LvT.dual c) (LvT.dual b) =
      qr (ql (LvT.dual q) (LvT.dual b)) (LvT.dual c) ∧
    QK (LvT.dual p) (LvT.dual r) (LvT.dual (LvT.bProd q c b)) ∧
    (q ≠ ∞ → LvT.bProd q c b = b + c - q) ∧
    (q = ∞ → min c b < ∞ → LvT.bProd q c b = 0) ∧
    (q = ∞ → c = ∞ → b = ∞ → LvT.bProd q c b = ∞)

theorem prove_claim_78 : claim_78 := by
  intro p q r b c h k
  obtain ⟨a,i⟩ := (LvT.bi ..).mp h
  obtain ⟨j,l⟩ := (LvT.bi ..).mp k
  obtain ⟨s,t⟩ := LvT.bPair j i
  refine ⟨congrArg LvT.dual s,congrArg LvT.dual (s.trans t.symm),
    (LvT.bi ..).mpr ⟨s ▸ LvT.fitComp a i j,t ▸ LvT.fitComp l j i⟩,
    fun nq => LvT.bProdFin nq j.1 i.1,fun x y => ite_eq_left ⟨y,x⟩,?_⟩
  rintro rfl rfl rfl
  simp [LvT.bProd]

def LvT.PMetric {X : Type} (f : X → X → ℝ≥0∞) : Prop :=
  (∀ x y, max (f x x) (f y y) ≤ f x y) ∧ (∀ x y, f x y = f y x) ∧
  (∀ x y z, f x z ≤ f y z - f y y + f x y)

def claim_79 : Prop :=
  let _ := LvT.quant
  ∀ {X : Type} (f : X → X → ℝ≥0∞), LvT.PMetric f ↔
    QSim LvT.inv (fun x y => LvT.dual (f x y))

theorem prove_claim_79 : claim_79 := by
  intro X f
  constructor
  · rintro ⟨h,i,j⟩
    have d := fun x y => (LvT.da ..).mpr (h x y)
    refine ⟨fun x y => (d x y).2,fun x y => (d x y).1,
      fun x y => congrArg LvT.dual (i x y),fun x y z => ⟨?_,j x y z⟩⟩
    exact congrArg LvT.dual (LvT.swap _ _ _ (max_le_iff.mp (h y z)).1
      (max_le_iff.mp (h x y)).2)
  rintro ⟨h,i,j,k⟩
  exact ⟨fun x y => (LvT.da ..).mp ⟨i x y,h x y⟩,
    fun x y => congrArg (fun t : LvT => t.toAdd.ofDual) (j x y),fun x y z => (k x y z).2⟩

structure LvT.Seg where
  lo : ℝ≥0∞
  hi : ℝ≥0∞
  lt : lo < hi

theorem LvT.Seg.finite (x : LvT.Seg) : x.lo ≠ ∞ :=
  (x.lt.trans_le le_top).ne

theorem LvT.min3 (x y z : ℝ≥0∞) : min x y + min y z ≤ min x z + y := by
  rcases le_total x z with h|h
  · rw [min_eq_left h]
    exact add_le_add (min_le_left ..) (min_le_left ..)
  rw [min_eq_right h,add_comm (min x y)]
  exact add_le_add (min_le_right ..) (min_le_right ..)

theorem LvT.max3 (x y z : ℝ≥0∞) : max x z + y ≤ max x y + max y z := by
  rcases le_total z x with h|h
  · rw [max_eq_left h]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  rw [max_eq_right h,add_comm (max x y)]
  exact add_le_add (le_max_right ..) (le_max_right ..)

theorem LvT.width {a b c d e f g h : ℝ≥0∞} (hg : g ≠ ∞) (hh : h ≠ ∞)
    (u : g ≤ a) (v : h ≤ b) (m : a + b ≤ c + d) (n : e + f ≤ g + h) :
    a - g + (b - h) ≤ c - e + (d - f) := by
  apply (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨hg,hh⟩)).mp
  calc
    _ = a + b := by rw [add_add_add_comm,tsub_add_cancel_of_le u,tsub_add_cancel_of_le v]
    _ ≤ c + d := m
    _ ≤ (c - e + e) + (d - f + f) := add_le_add le_tsub_add le_tsub_add
    _ = c - e + (d - f) + (e + f) := add_add_add_comm ..
    _ ≤ _ := add_le_add le_rfl n

noncomputable def LvT.alpha (x y : LvT.Seg) : ℝ≥0∞ :=
  max x.hi y.hi - min x.lo y.lo

theorem LvT.alphaRefl (x : LvT.Seg) : LvT.alpha x x = x.hi - x.lo := by
  simp [LvT.alpha]

theorem LvT.alphaBound (x y : LvT.Seg) :
    max (LvT.alpha x x) (LvT.alpha y y) ≤ LvT.alpha x y := by
  rw [LvT.alphaRefl,LvT.alphaRefl]
  exact max_le (tsub_le_tsub (le_max_left ..) (min_le_left ..))
    (tsub_le_tsub (le_max_right ..) (min_le_right ..))

theorem LvT.alphaInf (x y : LvT.Seg) (h : max x.hi y.hi = ∞) : LvT.alpha x y = ∞ := by
  rw [LvT.alpha,h,ENNReal.top_sub (ne_top_of_le_ne_top x.finite (min_le_left ..))]

theorem LvT.alphaTriangle (x y z : LvT.Seg) :
    LvT.alpha x z ≤ LvT.alpha y z - LvT.alpha y y + LvT.alpha x y := by
  by_cases h : y.hi = ∞
  · rw [LvT.alphaInf x y (by rw [h,max_eq_right le_top]),add_top]
    exact le_top
  rw [← ENNReal.add_le_add_iff_right
     (show LvT.alpha y y ≠ ∞ by rw [LvT.alphaRefl]; exact ENNReal.sub_ne_top h),
    add_comm (LvT.alpha y z - LvT.alpha y y),add_assoc,
    tsub_add_cancel_of_le (max_le_iff.mp (LvT.alphaBound y z)).1,LvT.alphaRefl]
  exact LvT.width (ne_top_of_le_ne_top x.finite (min_le_left _ z.lo)) y.finite
    ((min_le_left ..).trans (x.lt.le.trans (le_max_left ..))) y.lt.le
    (LvT.max3 ..) (LvT.min3 ..)

def claim_80 : Prop :=
  let _ := LvT.quant
  LvT.PMetric LvT.alpha ∧ QSim LvT.inv (fun x y => LvT.dual (LvT.alpha x y)) ∧
  (∀ x, LvT.alpha x x = x.hi - x.lo) ∧ (∀ x y, max x.hi y.hi = ∞ → LvT.alpha x y = ∞)

theorem prove_claim_80 : claim_80 := by
  have h : LvT.PMetric LvT.alpha := by
    refine ⟨LvT.alphaBound,?_,LvT.alphaTriangle⟩
    intro x y
    unfold LvT.alpha
    rw [max_comm,min_comm]
  exact ⟨h,(prove_claim_79 _).mp h,LvT.alphaRefl,LvT.alphaInf⟩

noncomputable def LvT.beta (x y : LvT.Seg) : ℝ≥0∞ :=
  if max x.hi y.hi = ∞ then 0 else min x.hi y.hi - max x.lo y.lo

theorem LvT.betaRefl (x : LvT.Seg) :
    LvT.beta x x = if x.hi = ∞ then 0 else x.hi - x.lo := by
  simp [LvT.beta]

theorem LvT.betaFin (x : LvT.Seg) : LvT.beta x x ≠ ∞ := by
  rw [LvT.betaRefl]
  split
  · exact ENNReal.zero_ne_top
  exact ENNReal.sub_ne_top (by assumption)

theorem LvT.betaBound (x y : LvT.Seg) :
    LvT.beta x y ≤ min (LvT.beta x x) (LvT.beta y y) := by
  rw [LvT.betaRefl,LvT.betaRefl,LvT.beta]
  split
  · exact zero_le
  next ht =>
    obtain ⟨i,j⟩ := max_lt_iff.mp (lt_top_iff_ne_top.mpr ht)
    rw [ite_eq_right i.ne,ite_eq_right j.ne]
    exact le_min (tsub_le_tsub (min_le_left ..) (le_max_left ..))
      (tsub_le_tsub (min_le_right ..) (le_max_right ..))

theorem LvT.betaRight {x y : LvT.Seg} (h : LvT.beta x y ≠ 0) :
    (x.hi < ∞ ∧ y.hi < ∞) ∧ max x.lo y.lo ≤ min x.hi y.hi := by
  unfold LvT.beta at h
  split at h
  · exact False.elim (h rfl)
  next b => exact ⟨max_lt_iff.mp (lt_top_iff_ne_top.mpr b),
    le_of_not_ge (fun v => h (tsub_eq_zero_of_le v))⟩

theorem LvT.betaSimple {x y : LvT.Seg} (h : x.hi < ∞) (k : y.hi < ∞) :
    LvT.beta x y = min x.hi y.hi - max x.lo y.lo :=
  ite_eq_right (max_lt h k).ne

theorem LvT.betaTriangle (x y z : LvT.Seg) :
    LvT.beta x y - (LvT.beta y y - LvT.beta y z) ≤ LvT.beta x z := by
  by_cases a : LvT.beta x y = 0
  · rw [a,zero_tsub]
    exact zero_le
  by_cases b : LvT.beta y z = 0
  · rw [b,tsub_zero,tsub_eq_zero_of_le (le_min_iff.mp (LvT.betaBound x y)).2]
    exact zero_le
  obtain ⟨⟨xi,yi⟩,ab⟩ := LvT.betaRight a
  obtain ⟨⟨_,zi⟩,bc⟩ := LvT.betaRight b
  rw [LvT.subPair (LvT.betaFin y) (le_min_iff.mp (LvT.betaBound y z)).1,
    tsub_le_iff_right,LvT.betaSimple xi yi,LvT.betaSimple yi zi,
    LvT.betaSimple xi zi,LvT.betaRefl,ite_eq_right yi.ne]
  exact LvT.width (max_lt (lt_top_iff_ne_top.mpr x.finite) (lt_top_iff_ne_top.mpr y.finite)).ne
    (max_lt (lt_top_iff_ne_top.mpr y.finite) (lt_top_iff_ne_top.mpr z.finite)).ne ab bc
    (LvT.min3 ..) (LvT.max3 ..)

theorem LvT.betaReal (x y : LvT.Seg) (h : max x.hi y.hi ≠ ∞) :
    LvT.beta x y = ENNReal.ofReal
      (max 0 (min x.hi.toReal y.hi.toReal - max x.lo.toReal y.lo.toReal)) := by
  obtain ⟨i,j⟩ := max_lt_iff.mp (lt_top_iff_ne_top.mpr h)
  rw [LvT.betaSimple i j,← ENNReal.toReal_min i.ne j.ne,
    ← ENNReal.toReal_max x.finite y.finite,ENNReal.ofReal_max,ENNReal.ofReal_zero,
    max_eq_right zero_le,ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top i.ne (min_le_left ..)),
    ENNReal.ofReal_toReal (max_lt (lt_top_iff_ne_top.mpr x.finite)
      (lt_top_iff_ne_top.mpr y.finite)).ne]

def claim_81 : Prop :=
  let _ := LvT.quant
  QDis LvT.inv (fun x y => LvT.dual (LvT.beta x y)) ∧
    (∀ x, LvT.beta x x = if x.hi = ∞ then 0 else x.hi - x.lo) ∧
    ∀ x y, LvT.beta x y = if max x.hi y.hi = ∞ then 0 else ENNReal.ofReal
      (max 0 (min x.hi.toReal y.hi.toReal - max x.lo.toReal y.lo.toReal))

theorem prove_claim_81 : claim_81 := by
  let _ := LvT.quant
  have k : ∀ x y, QK (LvT.dual (LvT.beta x x)) (LvT.dual (LvT.beta y y))
      (LvT.dual (LvT.beta x y)) := by
    intro x y
    rw [LvT.bi,LvT.fitFin (LvT.betaFin x),LvT.fitFin (LvT.betaFin y)]
    exact le_min_iff.mp (LvT.betaBound x y)
  refine ⟨⟨fun x y => (k x y).2,fun x y => (k x y).1,?_,
    fun x y z => ⟨(prove_claim_78 _ _ _ _ _ (k x y) (k y z)).2.1,
      LvT.betaTriangle x y z⟩⟩,LvT.betaRefl,?_⟩
  · intro x y
    exact congrArg LvT.dual (show LvT.beta x y = LvT.beta y x by
      unfold LvT.beta
      rw [max_comm,min_comm,max_comm x.lo])
  intro x y
  split
  next h => exact ite_eq_left h
  next h => exact LvT.betaReal x y h

def claim_82 : Prop := ¬ @QGir LvT LvT.quant

theorem prove_claim_82 : claim_82 := by
  rintro ⟨m,_,h⟩
  have e (x : ℝ≥0∞) : m.toAdd.ofDual - (m.toAdd.ofDual - x) = x :=
    congrArg (fun t : LvT => t.toAdd.ofDual) (h (LvT.dual x)).1
  have hm := e ∞
  rw [ENNReal.sub_top,tsub_zero] at hm
  have k := e 1
  rw [hm,ENNReal.top_sub ENNReal.one_ne_top,ENNReal.sub_top] at k
  exact zero_ne_one k

open Set Filter Topology

abbrev NmTU := ↥unitInterval

abbrev NmTOp := NmTU → NmTU → NmTU

structure NmTPreT {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop where
  one : ∀ x, T x ⊤ = x
  comm : ∀ x y, T x y = T y x
  mono : ∀ {x y z w}, x ≤ z → y ≤ w → T x y ≤ T z w

structure NmTTri {X : Type} [PartialOrder X] [OrderTop X] (T : X → X → X) : Prop
    extends NmTPreT T where
  assoc : ∀ x y z, T (T x y) z = T x (T y z)

theorem NmTPreT.unit {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : NmTPreT T) (x : X) : T ⊤ x = x := (h.comm _ _).trans (h.one _)

theorem NmTPreT.fst {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : NmTPreT T) (x y : X) : T x y ≤ x := (h.mono le_rfl le_top).trans (h.one _).le

theorem NmTPreT.snd {X : Type} [PartialOrder X] [OrderTop X] {T : X → X → X}
    (h : NmTPreT T) (x y : X) : T x y ≤ y := (h.comm _ _).le.trans (h.fst _ _)

theorem NmTPreT.zero {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : NmTPreT T) (x : X) : T ⊥ x = ⊥ := bot_unique (h.fst _ _)

theorem NmTPreT.zero' {X : Type} [PartialOrder X] [BoundedOrder X] {T : X → X → X}
    (h : NmTPreT T) (x : X) : T x ⊥ = ⊥ := bot_unique (h.snd _ _)

def NmTCont (T : NmTOp) : Prop := Continuous (Function.uncurry T)

def NmTLC (T : NmTOp) : Prop := ∀ x y, ContinuousWithinAt (fun r => T r y) (Iic x) x

theorem NmTCont.left {T : NmTOp} (h : NmTCont T) : NmTLC T := by
  intro x y
  exact (h.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousWithinAt

theorem NmTdown {T : NmTOp} (t : NmTTri T) (c : NmTLC T) {x u v : NmTU} (h : x < T u v) :
    ∃ a < u, x < T a v := by
  have up : ⊥ < u := bot_lt_of_lt (h.trans_le (t.fst _ _))
  have := nhdsLT_neBot_of_exists_lt ⟨_, up⟩
  have hy := (continuousWithinAt_Iio_iff_Iic.mpr (c u v)).tendsto.eventually (eventually_gt_nhds h)
  exact (eventually_mem_nhdsWithin.and hy).exists

theorem NmTlc_sup {T : NmTOp} (t : NmTTri T) (c : NmTLC T) {ι : Sort*} (p : ι → NmTU) (v : NmTU) :
    T (⨆ i, p i) v = ⨆ i, T (p i) v := by
  refine le_antisymm ?_ (iSup_le fun i => t.mono (le_iSup p i) le_rfl)
  by_contra! h
  obtain ⟨a, ha, xa⟩ := NmTdown t c h
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp ha
  exact xa.not_ge (le_iSup_of_le i (t.mono hi.le le_rfl))

theorem NmTlc_sup' {S : NmTOp} (s : NmTTri S) (c : NmTLC S) {ι : Sort*} (p : ι → NmTU) (y : NmTU) :
    S y (⨆ i, p i) = ⨆ i, S y (p i) := by
  rw [s.comm, NmTlc_sup s c]
  exact iSup_congr fun _ => s.comm _ _

noncomputable def NmTluka : NmTOp := fun x y => ⟨max 0 (x.val + y.val - 1), le_max_left _ _,
  max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩

theorem NmTluka_val (x y : NmTU) : (NmTluka x y).val = max 0 (x.val + y.val - 1) := rfl

theorem NmTluka_tri : NmTTri NmTluka := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change max 0 (x.val + 1 - 1) = x.val
    rw [add_sub_cancel_right, max_eq_right x.property.1]
  · intro x y
    apply Subtype.ext
    rw [NmTluka_val, NmTluka_val, add_comm]
  · intro x y u v h k
    change (NmTluka x y).val ≤ (NmTluka u v).val
    rw [NmTluka_val, NmTluka_val]
    exact max_le_max le_rfl (sub_le_sub_right (add_le_add
      (show x.val ≤ u.val from h) (show y.val ≤ v.val from k)) _)
  intro x y z
  apply Subtype.ext
  simp only [NmTluka_val, max_def]
  split_ifs <;> linarith [x.property.2, z.property.2]

theorem NmTluka_cont : NmTCont NmTluka := by
  unfold NmTCont Function.uncurry NmTluka
  exact Continuous.subtype_mk (by fun_prop) _

structure NmTLaw (T : NmTOp) : Prop extends NmTTri T where
  lc : NmTLC T

theorem NmTTri.law {T : NmTOp} (t : NmTTri T) (c : NmTCont T) : NmTLaw T := ⟨t,c.left⟩

noncomputable def NmTres (T : NmTOp) (a b : NmTU) := ⨆ x, ⨆ (_ : T a x ≤ b), x

theorem NmTLaw.mulres {T : NmTOp} (t : NmTLaw T) (x y : NmTU) : T x (NmTres T x y) ≤ y := by
  rw [NmTres,NmTlc_sup' t.toNmTTri t.lc]
  exact iSup_le fun a => by rw [NmTlc_sup' t.toNmTTri t.lc];exact iSup_le fun h => h

theorem NmTLaw.gc {T : NmTOp} (t : NmTLaw T) {a b c : NmTU} : a ≤ NmTres T b c ↔ T b a ≤ c :=
  ⟨fun h => (t.mono le_rfl h).trans (t.mulres _ _),fun h => le_iSup₂_of_le a h le_rfl⟩

theorem NmTLaw.rtop {T : NmTOp} (t : NmTLaw T) {a b : NmTU} : NmTres T a b = ⊤ ↔ a ≤ b := by
  rw [← top_le_iff,t.gc,t.one]

theorem NmTCont.inf_nonempty {T : NmTOp} (c : NmTCont T) (t : NmTTri T) {I : Type} [Nonempty I]
    (a : NmTU) (f : I → NmTU) : T a (⨅ i, f i) = ⨅ i, T a (f i) := by
  refine le_antisymm (le_iInf fun i => t.mono le_rfl (iInf_le _ i)) ?_
  rcases eq_or_lt_of_le (le_top : (⨅ i, f i) ≤ ⊤) with e|e
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact iInf_le_of_le i (t.mono le_rfl (le_top.trans e.ge))
  have := nhdsGT_neBot_of_exists_gt ⟨_,e⟩
  have m : Continuous (T a) := c.comp (continuous_const.prodMk continuous_id)
  apply ge_of_tendsto ((m.tendsto _).mono_left (nhdsWithin_le_nhds (s:=Ioi (⨅ i, f i))))
  filter_upwards [self_mem_nhdsWithin] with y k
  obtain ⟨i,p⟩ := iInf_lt_iff.mp (mem_Ioi.mp k)
  exact iInf_le_of_le i (t.mono le_rfl p.le)

theorem NmTdivide {T : NmTOp} (t : NmTTri T) (c : NmTCont T) {x y : NmTU} (p : y ≤ x) :
    ∃ a, T x a = y := by
  have k : Continuous (T x) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,_,e⟩ := intermediate_value_Icc (bot_le : (⊥ : NmTU) ≤ ⊤) k.continuousOn
    (show y ∈ Icc (T x ⊥) (T x ⊤) by rw [t.zero',t.one]; exact ⟨bot_le,p⟩)
  exact ⟨a,e⟩

theorem NmTidem_mul {T : NmTOp} (t : NmTTri T) (c : NmTCont T) {e x : NmTU} (k : T e e = e) :
    T e x = min e x := by
  rcases le_total x e with h|h
  · obtain ⟨a,rfl⟩ := NmTdivide t c h
    rw [← t.assoc,k,min_eq_right h]
  exact (le_antisymm (t.fst _ _) (k.ge.trans (t.mono le_rfl h))).trans (min_eq_left h).symm

noncomputable def NmTfixAt (T : NmTOp) (x : NmTU) := sInf {e | T e x = x}

theorem NmTfix_mul {T : NmTOp} (t : NmTTri T) (c : NmTCont T) (x : NmTU) : T (NmTfixAt T x) x = x :=
  IsClosed.sInf_mem (s:={e | T e x = x}) ⟨⊤,t.unit x⟩
    (isClosed_eq (c.comp (continuous_id.prodMk continuous_const)) continuous_const)

theorem NmTfix_le {T : NmTOp} {x a : NmTU} (k : T a x = x) : NmTfixAt T x ≤ a :=
  sInf_le (s:={e | T e x = x}) k

theorem NmTfix_idem {T : NmTOp} (t : NmTTri T) (c : NmTCont T) (x : NmTU) :
    T (NmTfixAt T x) (NmTfixAt T x) = NmTfixAt T x :=
  le_antisymm (t.fst _ _) (NmTfix_le (by rw [t.assoc,NmTfix_mul t c,NmTfix_mul t c]))

def NmTIdemT (T : NmTOp) (x : NmTU) := T x x = x

theorem NmTle_fix {T : NmTOp} (t : NmTTri T) (c : NmTCont T) (x : NmTU) : x ≤ NmTfixAt T x :=
  (NmTfix_mul t c x).ge.trans (t.fst _ _)

structure NmTBlock (T : NmTOp) (a b : NmTU) : Prop where
  left : NmTIdemT T a
  right : NmTIdemT T b
  lt : a < b
  gap : ∀ z, a < z → z < b → ¬ NmTIdemT T z

theorem NmTBlock.decrease {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {x z : NmTU} (m : a < x) (i : z < b) : T z x < x := by
  refine lt_of_le_of_ne (t.snd _ _) fun q => ?_
  exact h.gap _ (m.trans_le (NmTle_fix t c x)) ((NmTfix_le q).trans_lt i) (NmTfix_idem t c _)

theorem NmTBlock.root {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {x : NmTU} (k : x ∈ Ioo a b) : ∃ y ∈ Ioo a b, T y y = x := by
  have q : Continuous (fun y => T y y) := c.comp (continuous_id.prodMk continuous_id)
  obtain ⟨y,v,u⟩ := intermediate_value_Icc h.lt.le q.continuousOn
    (show x ∈ Icc (T a a) (T b b) from ⟨h.left.le.trans k.1.le,k.2.le.trans h.right.ge⟩)
  exact ⟨y,⟨k.1.trans_le (u.ge.trans (t.fst _ _)),lt_of_le_of_ne v.2 (by
    rintro rfl;exact k.2.ne (u.symm.trans h.right))⟩,u⟩

theorem NmTBlock.roots {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    (x : NmTU) (i : a < x) (j : x < b) :
    ∃ f : ℕ → NmTU, f 0 = x ∧ (∀ i, f i ∈ Ioo a b) ∧ (∀ i, T (f (i+1)) (f (i+1)) = f i) ∧
      (⨆ i, f i) = b := by
  choose g d using (show ∀ x : Ioo a b, ∃ y : Ioo a b, T y.val y.val = x.val by
    intro x
    obtain ⟨y,i,j⟩ := h.root t c x.property
    exact ⟨⟨y,i⟩,j⟩)
  let v : ℕ → Ioo a b := Nat.rec ⟨x,i,j⟩ fun _ y => g y
  let f n := (v n).val
  have r (n : ℕ) : T (f (n+1)) (f (n+1)) = f n := d (v n)
  refine ⟨f,rfl,fun n => (v n).property,r,?_⟩
  let y := ⨆ n, f n
  have w : y ≤ b := iSup_le fun n => (v n).property.2.le
  have m : a < y := i.trans_le (le_iSup f 0)
  refine lt_or_eq_of_le w |>.resolve_left fun k => h.gap _ m k
    (le_antisymm (t.fst _ _) (iSup_le fun n => ?_))
  exact (r n).ge.trans (t.mono (le_iSup f (n+1)) (le_iSup f (n+1)))

noncomputable def NmTiterT (T : NmTOp) (b z : NmTU) : ℕ → NmTU
  | 0 => b
  | n + 1 => T z (NmTiterT T b z n)

theorem NmTiterT_box {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T)
    {z : NmTU} (k : a < z) (n : ℕ) : NmTiterT T b z n ∈ Icc a b := by
  induction n with
  | zero => exact ⟨h.lt.le,le_rfl⟩
  | succ n s => exact ⟨h.left.ge.trans (t.mono k.le s.1),(t.snd _ _).trans s.2⟩

theorem NmTiterT_add {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {z : NmTU} (k : a < z) (n m : ℕ) :
    NmTiterT T b z (n+m) = T (NmTiterT T b z n) (NmTiterT T b z m) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,NmTiterT,NmTidem_mul t c h.right,min_eq_right (NmTiterT_box h t k _).2]
  | succ n s => rw [Nat.succ_add,NmTiterT,NmTiterT,t.assoc,s]

theorem NmTiterT_twice {T : NmTOp} (t : NmTTri T) {z w b : NmTU} (r : T w w = z) (k : ℕ) :
    NmTiterT T b z k = NmTiterT T b w (k*2) := by
  induction k with
  | zero => rfl
  | succ n v =>
    rw [Nat.succ_mul]
    change T z (NmTiterT T b z n) = T w (T w (NmTiterT T b w (n*2)))
    rw [← t.assoc,r,v]

theorem NmTiterT_limit {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {z : NmTU} (k : z ∈ Ioo a b) : (⨅ n, NmTiterT T b z n) = a := by
  let y := ⨅ n, NmTiterT T b z n
  refine le_antisymm (le_of_not_gt fun e => (h.decrease t c e k.2).not_ge ?_)
    (le_iInf fun i => (NmTiterT_box h t k.1 i).1)
  rw [c.inf_nonempty t]
  exact le_iInf fun i => iInf_le (NmTiterT T b z) (i+1)

abbrev NmTPairN := ℕ × ℕ

def NmTsumN (i j : NmTPairN) : NmTPairN := (i.1 + j.1, i.2 * 2^j.1 + j.2 * 2^i.1)

def NmTbeforeN (i j : NmTPairN) : Prop := j.2 * 2^i.1 ≤ i.2 * 2^j.1

structure NmTScale (T : NmTOp) (a b : NmTU) (f : NmTPairN → NmTU) (rel : NmTPairN → NmTPairN → Prop) : Prop where
  mem : ∀ i, f i ∈ Icc a b
  order : ∀ i j, f i ≤ f j ↔ rel i j
  add : ∀ i j, T (f i) (f j) = f (NmTsumN i j)
  dense : ∀ x y : NmTU, a ≤ x → x < y → y ≤ b → ∃ i, x < f i ∧ f i < y

noncomputable def NmTextendS (c : NmTU) (f g : NmTPairN → NmTU) (x : NmTU) : NmTU :=
  max c (⨆ i, ⨆ _ : f i ≤ x, g i)

theorem NmTextend_mono {c : NmTU} {f g : NmTPairN → NmTU} : Monotone (NmTextendS c f g) := by
  intro x y w
  exact max_le_max le_rfl (iSup_mono fun i => iSup_le fun p =>
    le_iSup_of_le (p.trans w) le_rfl)

theorem NmTextend_mem {S : NmTOp} {c d : NmTU} {f g : NmTPairN → NmTU} {rel : NmTPairN → NmTPairN → Prop} (q : NmTScale S c d g rel)
    (x : NmTU) : NmTextendS c f g x ∈ Icc c d :=
  ⟨le_max_left _ _,max_le ((q.mem (0,0)).1.trans (q.mem _).2)
    (iSup_le fun i => iSup_le fun _ => (q.mem i).2)⟩

theorem NmTextend_grid {T S : NmTOp} {a b c d : NmTU} {f g : NmTPairN → NmTU}
    {rel : NmTPairN → NmTPairN → Prop} (p : NmTScale T a b f rel) (q : NmTScale S c d g rel) (i : NmTPairN) :
    NmTextendS c f g (f i) = g i :=
  le_antisymm (max_le (q.mem i).1 (iSup_le fun j => iSup_le fun h =>
    (q.order j i).mpr ((p.order j i).mp h)))
    (le_max_of_le_right (le_iSup₂_of_le i le_rfl le_rfl))

theorem NmTextend_lt {T S : NmTOp} {a b c d : NmTU} {f g : NmTPairN → NmTU}
    {rel : NmTPairN → NmTPairN → Prop} (p : NmTScale T a b f rel) (q : NmTScale S c d g rel) {x y : NmTU} (k : a ≤ x) (h : x < y) (l : y ≤ b) :
    NmTextendS c f g x < NmTextendS c f g y := by
  obtain ⟨i,u,v⟩ := p.dense _ _ k h l
  obtain ⟨j,w,z⟩ := p.dense _ _ (p.mem i).1 v l
  refine lt_of_le_of_lt (NmTextend_mono u.le) (lt_of_lt_of_le ?_ (NmTextend_mono z.le))
  rw [NmTextend_grid p q,NmTextend_grid p q]
  exact lt_of_not_ge fun t => w.not_ge ((p.order j i).mpr ((q.order j i).mp t))

theorem NmTextend_inv {T S : NmTOp} {a b c d : NmTU} {f g : NmTPairN → NmTU}
    {rel : NmTPairN → NmTPairN → Prop} (p : NmTScale T a b f rel) (q : NmTScale S c d g rel) {x : NmTU} (k : x ∈ Icc a b) :
    NmTextendS a g f (NmTextendS c f g x) = x := by
  have m : Monotone (fun x => NmTextendS a g f (NmTextendS c f g x)) := NmTextend_mono.comp NmTextend_mono
  have v (i) : NmTextendS a g f (NmTextendS c f g (f i)) = f i := by
    rw [NmTextend_grid p q,NmTextend_grid q p]
  have w := NmTextend_mem (f:=g) p (NmTextendS c f g x)
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨i,l,n⟩ := p.dense _ _ k.1 h w.2
    exact n.not_ge ((m l.le).trans_eq (v i))
  obtain ⟨i,l,n⟩ := p.dense _ _ w.1 h k.2
  exact l.not_ge ((v i).ge.trans (m n.le))

theorem NmTextend_mul_le {T S : NmTOp} {a b c d : NmTU} {f g : NmTPairN → NmTU}
    (t : NmTTri T) (s : NmTLaw S) {rel : NmTPairN → NmTPairN → Prop} (p : NmTScale T a b f rel) (q : NmTScale S c d g rel) (x y : NmTU) :
    S (NmTextendS c f g x) (NmTextendS c f g y) ≤ NmTextendS c f g (T x y) := by
  let l := NmTextendS c f g (T x y)
  have k : c ≤ l := le_max_left _ _
  unfold NmTextendS
  rw [(show Monotone (fun v => S v (max c _)) from
    fun _ _ h => s.mono h le_rfl).map_max]
  refine max_le ((s.fst _ _).trans k) ?_
  rw [NmTlc_sup s.toNmTTri s.lc]
  refine iSup_le fun i => ?_
  rw [NmTlc_sup s.toNmTTri s.lc]
  refine iSup_le fun h => ?_
  rw [(show Monotone (S (g i)) from fun _ _ v => s.mono le_rfl v).map_max]
  refine max_le ((s.snd _ _).trans k) ?_
  rw [NmTlc_sup' s.toNmTTri s.lc]
  refine iSup_le fun j => ?_
  rw [NmTlc_sup' s.toNmTTri s.lc]
  refine iSup_le fun m => ?_
  rw [q.add,← NmTextend_grid p q]
  exact NmTextend_mono ((p.add _ _).ge.trans (t.mono h m))

noncomputable def NmTmidU : NmTU := ⟨1/2,by norm_num,by norm_num⟩

noncomputable def NmTnegU (x : NmTU) : NmTU :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

theorem NmTluka_res (x y : NmTU) : (NmTres NmTluka x y).val = min 1 (1-x.val+y.val) := by
  have t := NmTluka_tri.law NmTluka_cont
  have q := (NmTres NmTluka x y).property
  have k : max 0 (x.val+(NmTres NmTluka x y).val-1) ≤ y.val := t.mulres x y
  have a : 0 ≤ 1-x.val+y.val := add_nonneg (sub_nonneg.mpr x.property.2) y.property.1
  let z : NmTU := ⟨min 1 (1-x.val+y.val),le_min zero_le_one a,min_le_left _ _⟩
  refine le_antisymm (le_min q.2 (by linarith [(max_le_iff.mp k).2]))
    (show z ≤ NmTres NmTluka x y from t.gc.mpr ?_)
  change max 0 (x.val+min 1 (1-x.val+y.val)-1) ≤ y.val
  exact max_le y.property.1 (by linarith [min_le_right (1:ℝ) (1-x.val+y.val)])

def NmTFalls (T : NmTOp) (a b : NmTU) := NmTBlock T a b ∧ ∃ x ∈ Ioo a b, T x x = a

theorem NmTBlock.strict {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {x y z : NmTU} (p : a < T x y) (i : x < z) (j : z ≤ b) : T x y < T z y := by
  obtain ⟨d,q⟩ := NmTdivide t c i.le
  have k : d < b := lt_of_not_ge fun g => i.not_ge (by
    rw [← q,t.comm];exact ((NmTidem_mul t c h.right).trans (min_eq_right j)).ge.trans (t.mono g le_rfl))
  have m := h.decrease t c (p.trans_le (t.mono i.le le_rfl)) k
  rwa [← t.assoc,t.comm d z,q] at m

theorem NmTzero_root {T : NmTOp} {a b : NmTU} (h : NmTFalls T a b) (t : NmTTri T) (c : NmTCont T) :
    ∃ z ∈ Ioo a b, T z z = a ∧ ∀ y, z < y → y ≤ b → a < T z y := by
  obtain ⟨l,x,p,e⟩ := h
  let S := {y | T y y = a}
  have u : IsClosed S := isClosed_eq (c.comp (continuous_id.prodMk continuous_id)) continuous_const
  let z := sSup S
  have i : a < z := p.1.trans_le (le_sSup (s:=S) e)
  have j : T z z = a := u.sSup_mem ⟨x,e⟩
  have k : z < b := lt_of_not_ge fun q =>
    l.lt.not_ge (l.right.ge.trans ((t.mono q q).trans_eq j))
  refine ⟨z,⟨i,k⟩,j,fun y w g => lt_of_not_ge fun o => ?_⟩
  obtain ⟨d,m⟩ := NmTdivide t c w.le
  have dl : a < d := i.trans_le (m.ge.trans (t.snd _ _))
  have dr : d < b := lt_of_not_ge fun q => w.not_ge (by
    have v : T b y = y := (NmTidem_mul t c l.right).trans (min_eq_right g)
    exact v.ge.trans ((t.mono q le_rfl).trans_eq ((t.comm d y).trans m)))
  obtain ⟨r,hr,eq⟩ := l.root t c ⟨dl,dr⟩
  have rd : d < r := by
    have f := l.decrease t c hr.1 hr.2
    rwa [eq] at f
  have v : z < T r y :=
    ((t.comm d y).trans m).symm.trans_lt (l.strict t c
      (by rw [t.comm d y,m];exact i) rd hr.2.le)
  have z' : T (T r y) (T r y) = a := by
    rw [t.comm r y,t.assoc,← t.assoc r y r,t.comm r y,t.assoc y r r,eq,m]
    rw [t.comm]
    exact le_antisymm o (l.left.ge.trans (t.mono i.le (i.trans w).le))
  exact v.not_ge (le_sSup (s:=S) z')

theorem NmTiter_anti {T : NmTOp} (t : NmTTri T) {z b : NmTU} : Antitone (NmTiterT T b z) :=
  antitone_nat_of_succ_le fun _ => t.snd _ _

theorem NmTiter_low {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {z : NmTU} (k : z ∈ Ioo a b) {n m : ℕ} (i : n < m) (q : a < NmTiterT T b z n) :
    NmTiterT T b z m < NmTiterT T b z n :=
  (NmTiter_anti t (Nat.succ_le_iff.mpr i)).trans_lt (h.decrease t c q k.2)

theorem NmTiter_pos_limit {T : NmTOp} {a b : NmTU} (h : NmTBlock T a b) (t : NmTTri T) (c : NmTCont T)
    {z : NmTU} (k : z ∈ Ioo a b) {N : ℕ} {u : NmTU} (l : a < u)
    (w : NmTiterT T b z N = u) (v : T u u = a) (d : ∀ y, u < y → y ≤ b → a < T u y)
    (n : ℕ) : a < NmTiterT T b z n ↔ n < N * 2 := by
  have r (m : ℕ) (p : m < N) : u < NmTiterT T b z m := by
    have i := l.trans_le (w.ge.trans (NmTiter_anti t p.le))
    exact w.symm.trans_lt (NmTiter_low h t c k p i)
  constructor
  · intro e
    refine lt_of_not_ge fun g => e.not_ge ((NmTiter_anti t g).trans_eq ?_)
    rw [mul_two,NmTiterT_add h t c k.1,w,v]
  intro e
  rcases lt_or_ge n N with i|i
  · exact l.trans (r _ i)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le i
  rw [NmTiterT_add h t c k.1,w]
  exact d _ (r m (by omega)) (NmTiterT_box h t k.1 _).2

def NmTbeforeCut (i j : NmTPairN) : Prop :=
  NmTbeforeN i j ∨ 2^(i.1+j.1)*2 ≤ i.2*2^j.1

theorem NmTtrunc_scale {T : NmTOp} {a b : NmTU} (v₀ : NmTFalls T a b) (t : NmTTri T) (c : NmTCont T) :
    ∃ f : NmTPairN → NmTU, NmTScale T a b f NmTbeforeCut := by
  have h := v₀.1
  obtain ⟨x,⟨i,j⟩,xz,xm⟩ := NmTzero_root v₀ t c
  obtain ⟨g,g0,m,q,e⟩ := h.roots t c x i j
  let f : NmTPairN → NmTU := fun i => NmTiterT T b (g i.1) i.2
  have d (n k r : ℕ) : NmTiterT T b (g n) k = NmTiterT T b (g (n+r)) (k*2^r) := by
    induction r with
    | zero => rw [pow_zero,mul_one,Nat.add_zero]
    | succ r v =>
      rw [v,pow_succ,← mul_assoc,← Nat.add_assoc]
      exact NmTiterT_twice t (q _) _
  have cut (n : ℕ) : NmTiterT T b (g n) (2^n) = x := by
    have z := d 0 1 n
    rw [Nat.zero_add,one_mul,g0] at z
    rw [← z]
    change T x b = x
    rw [t.comm,NmTidem_mul t c h.right,min_eq_right j.le]
  refine ⟨f,fun i => NmTiterT_box h t (m _).1 _,?_,?_,?_⟩
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change NmTiterT T b (g n) k ≤ NmTiterT T b (g r) w ↔ _
    rw [d n k r,d r w n,Nat.add_comm r n]
    change _ ↔ w * 2^n ≤ k * 2^r ∨ 2^(n+r)*2 ≤ k * 2^r
    have o := NmTiter_pos_limit h t c (m (n+r)) i (cut (n+r)) xz xm
    constructor
    · intro l
      rcases le_or_gt (w*2^n) (k*2^r) with s|s
      · exact Or.inl s
      exact Or.inr (le_of_not_gt fun m' =>
        (NmTiter_low h t c (m (n+r)) s ((o _).mpr m')).not_ge l)
    rintro (s|s)
    · exact NmTiter_anti t s
    exact (le_of_not_gt (mt (o _).mp s.not_gt)).trans (NmTiterT_box h t (m _).1 _).1
  · rintro ⟨n,k⟩ ⟨r,w⟩
    change T (NmTiterT T b (g n) k) (NmTiterT T b (g r) w) = _
    rw [d n k r,d r w n,Nat.add_comm r n,← NmTiterT_add h t c (m _).1]
    rfl
  intro x y l v w
  have p : x < T (⨆ n, g n) y := by
    rw [e,NmTidem_mul t c h.right,min_eq_right w];exact v
  rw [NmTlc_sup t c.left] at p
  obtain ⟨n,k⟩ := lt_iSup_iff.mp p
  obtain ⟨u,i⟩ := iInf_lt_iff.mp ((NmTiterT_limit h t c (m n)).trans_lt (l.trans_lt v))
  have j : ∃ r, NmTiterT T b (g n) r < y := ⟨u,i⟩
  have r := Nat.find_spec j
  obtain ⟨o,s⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find j ≠ 0 from by
    intro z;rw [z] at r;exact w.not_gt r)
  have a' := le_of_not_gt (Nat.find_min j (show o < Nat.find j by rw [s];exact Nat.lt_succ_self _))
  rw [s] at r
  exact ⟨(n,o+1),k.trans_le (t.mono le_rfl a'),r⟩

def NmTLukaOn (T : NmTOp) (a b : NmTU) :=
  ∃ f : NmTU → NmTU, StrictMono f ∧ range f = Icc a b ∧ ∀ x y, T (f x) (f y) = f (NmTluka x y)

theorem NmTluka_falls : NmTFalls NmTluka ⊥ ⊤ := by
  refine ⟨⟨NmTluka_tri.zero _,NmTluka_tri.one _,bot_lt_top,fun x k j e => ?_⟩,NmTmidU,
    ⟨show (0:ℝ) < 1/2 by norm_num,show (1:ℝ)/2 < 1 by norm_num⟩,?_⟩
  · have a : max 0 (x.val+x.val-1) = x.val := congrArg Subtype.val e
    exact (max_lt (show 0 < x.val from k)
      (show x.val+x.val-1 < x.val by linarith [show x.val < 1 from j])).ne a
  apply Subtype.ext
  norm_num [NmTluka_val,NmTmidU]

theorem NmTluka_rep {T : NmTOp} {a b : NmTU} (h : NmTFalls T a b) (t : NmTTri T) (c : NmTCont T) :
    NmTLukaOn T a b := by
  obtain ⟨f,p⟩ := NmTtrunc_scale NmTluka_falls NmTluka_tri NmTluka_cont
  obtain ⟨g,q⟩ := NmTtrunc_scale h t c
  refine ⟨NmTextendS a f g,fun _ _ k => NmTextend_lt p q bot_le k le_top,?_,fun x y =>
    le_antisymm (NmTextend_mul_le NmTluka_tri (t.law c) p q x y) ?_⟩
  · refine Set.Subset.antisymm ?_ fun x k => ⟨_,NmTextend_inv q p k⟩
    rintro _ ⟨x,rfl⟩
    exact NmTextend_mem q x
  have w := NmTextend_mul_le t (NmTluka_tri.law NmTluka_cont) q p (NmTextendS a f g x) (NmTextendS a f g y)
  rw [NmTextend_inv p q (show x ∈ Icc (⊥ : NmTU) ⊤ from ⟨bot_le,le_top⟩),
    NmTextend_inv p q (show y ∈ Icc (⊥ : NmTU) ⊤ from ⟨bot_le,le_top⟩)] at w
  have k : T (NmTextendS a f g x) (NmTextendS a f g y) ∈ Icc a b :=
    ⟨h.1.left.ge.trans (t.mono (NmTextend_mem q x).1 (NmTextend_mem q y).1),
      (t.fst _ _).trans (NmTextend_mem q x).2⟩
  exact (NmTextend_mono w).trans_eq (NmTextend_inv q p k)

noncomputable def NmTqtr : NmTU := ⟨1/4,by norm_num,by norm_num⟩

theorem NmTlc_of_down {T : NmTOp} (t : NmTTri T)
    (d : ∀ {x u v : NmTU}, x < T u v → ∃ a < u, x < T a v) : NmTLC T := by
  intro u v
  refine tendsto_order.mpr ⟨fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨a, au, xa⟩ := d h
    filter_upwards [Ioc_mem_nhdsLE au] with z hz
    exact xa.trans_le (t.mono hz.1.le le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (t.mono hz le_rfl).trans_lt h

noncomputable def NmTnilmin (x y : NmTU) : NmTU :=
  if 1 < x.val + y.val then min x y else ⊥

theorem NmTnm_hi {x y : NmTU} (h : 1 < x.val + y.val) : NmTnilmin x y = min x y := ite_eq_left h

theorem NmTnm_lo {x y : NmTU} (h : x.val + y.val ≤ 1) : NmTnilmin x y = ⊥ := ite_eq_right (not_lt.mpr h)

theorem NmTnm_comm (x y : NmTU) : NmTnilmin x y = NmTnilmin y x := by
  simp only [NmTnilmin, add_comm x.val, min_comm x]

theorem NmTnm_three (x y z : NmTU) :
    NmTnilmin (NmTnilmin x y) z = if 1 < x.val+y.val ∧ 1 < x.val+z.val ∧ 1 < y.val+z.val
      then min (min x y) z else ⊥ := by
  by_cases h : 1 < x.val+y.val
  · rw [NmTnm_hi h]
    rcases le_total x y with q | q
    · rw [min_eq_left q]
      have k : 1 < x.val+z.val → 1 < y.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show x.val ≤ y.val from q) _)
      by_cases l : 1 < x.val + z.val
      · simp [NmTnilmin, h, l, k l]
      · simp [NmTnilmin, h, l]
    · rw [min_eq_right q]
      have k : 1 < y.val+z.val → 1 < x.val+z.val :=
        fun v => v.trans_le (add_le_add_left (show y.val ≤ x.val from q) _)
      by_cases l : 1 < y.val + z.val
      · simp [NmTnilmin, h, l, k l]
      · simp [NmTnilmin, h, l]
  · rw [NmTnm_lo (le_of_not_gt h), NmTnm_lo (show (0:ℝ) + z.val ≤ 1 by simpa using z.property.2)]
    simp [h]

theorem NmTnm_tri : NmTTri NmTnilmin := by
  refine ⟨⟨?_, NmTnm_comm, ?_⟩, ?_⟩
  · intro x
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with p | p
    · rw [← p]; exact NmTnm_lo (by change (0:ℝ)+1 ≤ 1; norm_num)
    · have xp : 0 < x.val := p
      rw [NmTnm_hi (show 1 < x.val + (⊤ : NmTU).val by change 1 < x.val + 1; linarith), min_eq_left le_top]
  · intro x y z w h k
    by_cases p : 1 < x.val+y.val
    · have q := p.trans_le (add_le_add (show x.val ≤ z.val from h) (show y.val ≤ w.val from k))
      rw [NmTnm_hi p, NmTnm_hi q]; exact min_le_min h k
    · rw [NmTnm_lo (le_of_not_gt p)]; exact bot_le
  · intro x y z
    rw [NmTnm_comm x (NmTnilmin y z), NmTnm_three, NmTnm_three, min_assoc, min_comm x (min y z),
      add_comm y.val x.val, add_comm z.val x.val]
    exact if_congr (by tauto) rfl rfl

theorem NmTnm_lc : NmTLC NmTnilmin := by
  apply NmTlc_of_down NmTnm_tri
  intro x u v h
  by_cases k : 1 < u.val + v.val
  · have n : NmTnegU v < u := show 1 - v.val < u.val by linarith
    rw [NmTnm_hi k, lt_min_iff] at h
    obtain ⟨a, p, au⟩ := exists_between (max_lt h.1 n)
    obtain ⟨xa,na⟩ := max_lt_iff.mp p
    have k' : 1-v.val < a.val := na
    exact ⟨a,au,by rw [NmTnm_hi (show 1 < a.val+v.val by linarith)]; exact lt_min xa h.2⟩
  · rw [NmTnm_lo (le_of_not_gt k)] at h
    exact (not_lt_bot h).elim

theorem NmTnm_law : NmTLaw NmTnilmin := ⟨NmTnm_tri,NmTnm_lc⟩

theorem NmTnm_res (x y : NmTU) : NmTres NmTnilmin x y = if x ≤ y then ⊤ else max (NmTnegU x) y := by
  split
  · exact NmTnm_law.rtop.mpr (by assumption)
  rename_i h
  refine eq_of_forall_le_iff fun a => ?_
  rw [NmTnm_law.gc,le_max_iff]
  have q : a ≤ NmTnegU x ↔ x.val + a.val ≤ 1 := by
    change a.val ≤ 1 - x.val ↔ _
    constructor <;> intro k <;> linarith
  rw [q]
  by_cases k : 1 < x.val+a.val
  · rw [NmTnm_hi k,min_le_iff];simp [h,k.not_ge]
  rw [NmTnm_lo (le_of_not_gt k)]
  exact iff_of_true bot_le (Or.inl (le_of_not_gt k))

noncomputable abbrev NmTquantOf {X : Type} [CompleteLattice X] {T : X → X → X}
    (t : NmTTri T) (R : X → X → X) (gc : ∀ a b c, T a b ≤ c ↔ b ≤ R a c) : DQ X where
  toCompleteLattice := inferInstance
  toMonoid := {
    one := ⊤
    mul := T
    mul_assoc := t.assoc
    one_mul := t.unit
    mul_one := t.one }
  ql a b := R b a
  qr := R
  la a b c := by
    change T a b ≤ c ↔ a ≤ R b c
    rw [t.comm a b,gc]
  ra := gc

noncomputable abbrev NmTquant {T : NmTOp} (s : NmTLaw T) : DQ NmTU :=
  NmTquantOf s.toNmTTri (NmTres T) (fun _ _ _ => s.gc.symm)

structure NmTBL {X : Type} [CompleteLattice X] (T R : X → X → X) : Prop
    extends NmTTri T where
  adj : ∀ a b c, T a b ≤ c ↔ b ≤ R a c
  div : ∀ a b, T a (R a b) = a ⊓ b
  prelin : ∀ a b, R a b ⊔ R b a = ⊤

noncomputable abbrev NmTBL.quant {X : Type} [CompleteLattice X] {T R : X → X → X}
    (s : NmTBL T R) : DQ X :=
  NmTquantOf s.toNmTTri R s.adj

def claim_83 : Prop :=
  ∀ {X : Type} [CompleteLattice X] {T R : X → X → X} (s : NmTBL T R),
    @QComm X s.quant ∧ @QInt X s.quant ∧ @QDiv X s.quant ∧
    ∀ {ι : Type} (f : ι → X) (x : X),
       T x (⨆ i, f i) = ⨆ i, T x (f i) ∧ T (⨆ i, f i) x = ⨆ i, T (f i) x

theorem prove_claim_83 : claim_83 := by
  intro X _ T R s
  refine ⟨s.comm,rfl,?_,?_⟩
  · intro a p h
    have e := (s.div p a).trans (inf_eq_right.mpr h)
    exact ⟨(s.comm _ _).trans e,e⟩
  intro ι f x
  exact ⟨(@qrgc X s.quant x).l_iSup,(@qlgc X s.quant x).l_iSup⟩

theorem NmTcontinuousBL {T : NmTOp} (t : NmTTri T) (c : NmTCont T) :
    NmTBL T (NmTres T) := by
  have l := t.law c
  refine ⟨t,fun _ _ _ => l.gc.symm,?_,?_⟩
  · intro a b
    refine le_antisymm (le_inf (t.fst ..) (l.mulres ..)) ?_
    obtain ⟨x,e⟩ := NmTdivide t c (inf_le_left (a := a) (b := b))
    exact e.ge.trans (t.mono le_rfl (l.gc.mpr (e.le.trans inf_le_right)))
  intro a b
  rcases le_total a b with h | h
  · rw [l.rtop.mpr h,top_sup_eq]
  rw [l.rtop.mpr h,sup_top_eq]

def claim_84 : Prop :=
  ∀ {T : NmTOp} (t : NmTTri T) (c : NmTCont T),
    NmTBL T (NmTres T) ∧ @QComm NmTU (NmTquant (t.law c)) ∧
    @QInt NmTU (NmTquant (t.law c)) ∧ @QDiv NmTU (NmTquant (t.law c))

theorem prove_claim_84 : claim_84 := by
  intro T t c
  have s := NmTcontinuousBL t c
  obtain ⟨i,j,k,_⟩ := prove_claim_83 s
  exact ⟨s,i,j,k⟩

theorem NmTunitRes {T : NmTOp} (s : NmTLaw T) (m : NmTU) :
    NmTres T ⊤ m = m := by
  apply eq_of_forall_le_iff
  intro x
  rw [s.gc,s.unit]

theorem NmTdualIff {T : NmTOp} (s : NmTLaw T) (m : NmTU) :
    @DualQ NmTU (NmTquant s) m ↔
      m = ⊥ ∧ ∀ x, NmTres T (NmTres T x ⊥) ⊥ = x := by
  constructor
  · intro h
    have v : NmTres T (NmTres T ⊥ m) m = ⊥ := (h ⊥).1
    rw [s.rtop.mpr bot_le,NmTunitRes s] at v
    subst m
    exact ⟨rfl,fun x => (h x).1⟩
  rintro ⟨rfl,k⟩ x
  exact ⟨k x,k x⟩

theorem NmTgirIff {T : NmTOp} (s : NmTLaw T) :
    @QGir NmTU (NmTquant s) ↔ ∀ x, NmTres T (NmTres T x ⊥) ⊥ = x :=
  ⟨fun ⟨m,_,h⟩ => ((NmTdualIff s m).mp h).2,fun h =>
    ⟨⊥,fun _ => rfl,(NmTdualIff s ⊥).mpr ⟨rfl,h⟩⟩⟩

noncomputable abbrev NmTnil : DQ NmTU := NmTquant NmTnm_law

theorem NmTnmComm : @QComm NmTU NmTnil := NmTnm_comm

theorem NmTnmInt : @QInt NmTU NmTnil := rfl

theorem NmTnmSquare : NmTnilmin NmTmidU NmTmidU = ⊥ :=
  NmTnm_lo (by norm_num [NmTmidU])

theorem NmTnmMid : NmTres NmTnilmin NmTmidU NmTqtr = NmTmidU := by
  have a : NmTqtr < NmTmidU := show (1:ℝ)/4 < 1/2 by norm_num
  have b : NmTnegU NmTmidU = NmTmidU := by
    apply Subtype.ext
    norm_num [NmTnegU,NmTmidU]
  rw [NmTnm_res,ite_eq_right a.not_ge,b,max_eq_left a.le]

theorem NmTnmNondiv : ¬ @QDiv NmTU NmTnil := by
  intro h
  have a : NmTqtr ≤ NmTmidU := show (1:ℝ)/4 ≤ 1/2 by norm_num
  have k : NmTnilmin NmTmidU (NmTres NmTnilmin NmTmidU NmTqtr) = NmTqtr := (h a).2
  rw [NmTnmMid,NmTnmSquare] at k
  exact (show (0:ℝ) ≠ 1/4 by norm_num) (congrArg Subtype.val k)

theorem NmTnmNonframe : ¬ @QFrame NmTU NmTnil := by
  intro h
  have k : NmTnilmin NmTmidU NmTmidU = NmTmidU ⊓ NmTmidU := h _ _
  rw [inf_idem,NmTnmSquare] at k
  exact (show (0:ℝ) ≠ 1/2 by norm_num) (congrArg Subtype.val k)

theorem NmTnmNeg (x : NmTU) : NmTres NmTnilmin x ⊥ = NmTnegU x := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with h|h
  · rw [← h,NmTnm_law.rtop.mpr le_rfl]
    apply Subtype.ext
    change (1:ℝ) = 1 - 0
    norm_num
  rw [NmTnm_res,ite_eq_right h.not_ge,max_eq_left bot_le]

theorem NmTnegInv (x : NmTU) : NmTnegU (NmTnegU x) = x := by
  apply Subtype.ext
  change (1:ℝ) - (1 - x.val) = x.val
  ring

theorem NmTnmCyc : @Cyc NmTU NmTnil ⊥ := fun _ => rfl

theorem NmTnmDual : @DualQ NmTU NmTnil ⊥ := by
  refine (NmTdualIff NmTnm_law ⊥).mpr ⟨rfl,?_⟩
  intro x
  rw [NmTnmNeg,NmTnmNeg,NmTnegInv]

theorem NmTnmGir : @QGir NmTU NmTnil := ⟨⊥,NmTnmCyc,NmTnmDual⟩

noncomputable def NmTnmInv : @QInv NmTU NmTnil := by
  let _ := NmTnil
  exact ⟨OrderIso.refl NmTU,rfl,NmTnmComm,fun _ => rfl⟩

def claim_85 : Prop :=
  @QComm NmTU NmTnil ∧ @QInt NmTU NmTnil ∧ ¬ @QDiv NmTU NmTnil ∧
    NmTnilmin NmTmidU (NmTres NmTnilmin NmTmidU NmTqtr) = ⊥ ∧
    NmTqtr ≠ ⊥ ∧ NmTqtr ≤ NmTmidU ∧
    ∀ x y, NmTres NmTnilmin x y = if x ≤ y then ⊤ else max (NmTnegU x) y

theorem prove_claim_85 : claim_85 := by
  refine ⟨NmTnmComm,NmTnmInt,NmTnmNondiv,?_,?_,?_,NmTnm_res⟩
  · rw [NmTnmMid,NmTnmSquare]
  · exact ne_of_gt (show (⊥ : NmTU) < NmTqtr from show (0:ℝ) < 1/4 by norm_num)
  exact show (1:ℝ)/4 ≤ 1/2 by norm_num

def claim_86 : Prop :=
  @QGir NmTU NmTnil ∧
  (∀ m : NmTU, @Cyc NmTU NmTnil m ∧ @DualQ NmTU NmTnil m ↔ m = ⊥) ∧
  (∀ x, NmTres NmTnilmin x ⊥ = NmTnegU x) ∧ Function.Involutive NmTnegU

theorem prove_claim_86 : claim_86 := by
  refine ⟨NmTnmGir,?_,NmTnmNeg,NmTnegInv⟩
  intro m
  exact ⟨fun h => ((NmTdualIff NmTnm_law m).mp h.2).1,
    fun h => h.symm ▸ (show @Cyc NmTU NmTnil ⊥ ∧ @DualQ NmTU NmTnil ⊥ from
       ⟨NmTnmCyc,NmTnmDual⟩)⟩

def claim_87 : Prop :=
  ¬ @QDiv NmTU NmTnil ∧ ¬ @QFrame NmTU NmTnil ∧
    @Cyc NmTU NmTnil ⊥ ∧ @DualQ NmTU NmTnil ⊥ ∧ @QGir NmTU NmTnil

theorem prove_claim_87 : claim_87 :=
  ⟨NmTnmNondiv,NmTnmNonframe,NmTnmCyc,NmTnmDual,NmTnmGir⟩

theorem NmTgirPos {T : NmTOp} (s : NmTLaw T) (h : @QGir NmTU (NmTquant s))
    {x : NmTU} (v : x < ⊤) : ⊥ < NmTres T x ⊥ := by
  refine lt_of_le_of_ne bot_le fun m => v.ne ?_
  have e := (NmTgirIff s).mp h x
  rw [← m,s.rtop.mpr le_rfl] at e
  exact e.symm

theorem NmTgirFalls {T : NmTOp} (t : NmTTri T) (c : NmTCont T)
    (h : @QGir NmTU (NmTquant (t.law c))) : NmTFalls T ⊥ ⊤ := by
  have s := t.law c
  have k : NmTBlock T ⊥ ⊤ := by
    refine ⟨t.zero _,t.one _,bot_lt_top,?_⟩
    intro z l r e
    have u := s.mulres z ⊥
    rw [NmTidem_mul t c e] at u
    exact (lt_min l (NmTgirPos s h r)).not_ge u
  have i : (⊥ : NmTU) < NmTmidU := show (0:ℝ) < 1/2 by norm_num
  have j : NmTmidU < ⊤ := show (1:ℝ)/2 < 1 by norm_num
  refine ⟨k,min NmTmidU (NmTres T NmTmidU ⊥),
    ⟨lt_min i (NmTgirPos s h j),(min_le_left ..).trans_lt j⟩,?_⟩
  exact bot_unique ((t.mono (min_le_left ..) (min_le_right ..)).trans (s.mulres _ _))

theorem NmTlukaNeg (x : NmTU) : NmTres NmTluka x ⊥ = NmTnegU x := by
  apply Subtype.ext
  rw [NmTluka_res]
  change min 1 (1 - x.val + 0) = 1 - x.val
  rw [add_zero,min_eq_right (sub_le_self _ x.property.1)]

theorem NmTmapRes {T : NmTOp} (s : NmTLaw T) (f : NmTU ≃o NmTU)
    (h : ∀ x y, T (f x) (f y) = f (NmTluka x y)) (x y : NmTU) :
    NmTres T (f x) (f y) = f (NmTres NmTluka x y) := by
  apply eq_of_forall_le_iff
  intro b
  obtain ⟨z,rfl⟩ := f.surjective b
  rw [s.gc,h,f.le_iff_le,f.le_iff_le,(NmTluka_tri.law NmTluka_cont).gc]

def NmTIsoLuka (T : NmTOp) : Prop :=
  ∃ f : NmTU ≃o NmTU, (∀ x y, T (f x) (f y) = f (NmTluka x y)) ∧
    f ⊤ = ⊤ ∧ (∀ S : Set NmTU, f (sSup S) = ⨆ x ∈ S, f x) ∧
    (∀ x y, NmTres T (f x) (f y) = f (NmTres NmTluka x y))

def claim_88 : Prop :=
  ∀ {T : NmTOp} (t : NmTTri T) (c : NmTCont T),
    @QGir NmTU (NmTquant (t.law c)) ↔ NmTIsoLuka T

theorem prove_claim_88 : claim_88 := by
  intro T t c
  have s := t.law c
  constructor
  · intro h
    obtain ⟨g,i,j,k⟩ := NmTluka_rep (NmTgirFalls t c h) t c
    have sur : Function.Surjective g := by
      intro y
      change y ∈ range g
      rw [j]
      exact ⟨bot_le,le_top⟩
    let f := StrictMono.orderIsoOfSurjective g i sur
    exact ⟨f,k,f.map_top,f.map_sSup,NmTmapRes s f k⟩
  rintro ⟨f,m,_,_,_⟩
  refine (NmTgirIff s).mpr ?_
  intro y
  have e (x : NmTU) : NmTres T (f x) ⊥ = f (NmTnegU x) := by
    have v := NmTmapRes s f m x ⊥
    rw [f.map_bot,NmTlukaNeg] at v
    exact v
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [e,e,NmTnegInv]

def claim_89 : Prop :=
  let _ := NmTnil
  ¬ QDiv NmTU ∧ ¬ QFrame NmTU ∧ QIso (Q := NmTU) QD QK ∧
    bdHom (NL (Q := NmTU)) ∧ dbHom (NL (Q := NmTU)) ∧ Function.Involutive (NL (Q := NmTU))

theorem prove_claim_89 : claim_89 := by
  let _ := NmTnil
  have h : CDQ (⊥ : NmTU) := ⟨NmTnmCyc,NmTnmDual⟩
  exact ⟨NmTnmNondiv,NmTnmNonframe,(prove_claim_23 NmTU NmTnmGir).2,ngbd h,ngdb h,ngi h⟩

def qArbSup {T U : Type} [CompleteLattice T] [CompleteLattice U] (f : T → U) :=
  ∀ (I : Type) (g : I → T), f (⨆ i, g i) = ⨆ i, f (g i)

theorem qArbGc {T U : Type} [CompleteLattice T] [CompleteLattice U] (f : T → U)
    (h : qArbSup f) : GaloisConnection f (fun y => sSup {x | f x ≤ y}) := by
  have mono : Monotone f := by
    intro a b k
    let g : Set.Iic b → T := Subtype.val
    have e : (⨆ i, g i) = b := le_antisymm (iSup_le fun i => i.property)
      (le_iSup g ⟨b,le_rfl⟩)
    have v := h _ g
    rw [e] at v
    exact (le_iSup (fun i => f (g i)) ⟨a,k⟩).trans_eq v.symm
  intro a b
  change f a ≤ b ↔ a ≤ sSup {x | f x ≤ b}
  refine ⟨fun k => le_sSup k,fun k => (mono k).trans ?_⟩
  rw [sSup_eq_iSup',h]
  exact iSup_le fun i => i.property

def claim_90 : Prop :=
  ∀ (T : Type) [CompleteLattice T] [Monoid T],
    (∀ a : T, qArbSup (fun b => a * b)) → (∀ b : T, qArbSup (fun a => a * b)) →
    ∀ a b c : T, (a*b ≤ c ↔ a ≤ sSup {x | x*b ≤ c}) ∧
      (a*b ≤ c ↔ b ≤ sSup {x | a*x ≤ c})

theorem prove_claim_90 : claim_90 := by
  intro T _ _ h k a b c
  exact ⟨qArbGc _ (k b) a c, qArbGc _ (h a) b c⟩


def claim_91 : Prop :=
  ∀ (A B C : Type) [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]
    (comp : B → A → C),
    ((∀ b, qArbSup (comp b)) ∧ (∀ a, qArbSup (fun b => comp b a))) ↔
      ∀ (b : B) (a : A) (c : C),
        (comp b a ≤ c ↔ b ≤ sSup {x | comp x a ≤ c}) ∧
        (comp b a ≤ c ↔ a ≤ sSup {x | comp b x ≤ c})

theorem prove_claim_91 : claim_91 := by
  intro A B C _ _ _ comp
  constructor
  · rintro ⟨h,k⟩ b a c
    exact ⟨qArbGc _ (k a) b c, qArbGc _ (h b) a c⟩
  · intro h
    constructor
    · intro b I g
      have gc : GaloisConnection (comp b) (fun c => sSup {x | comp b x ≤ c}) :=
        fun a c => (h b a c).2
      exact gc.l_iSup
    · intro a I g
      have gc : GaloisConnection (fun b => comp b a) (fun c => sSup {x | comp x a ≤ c}) :=
        fun b c => (h b a c).1
      exact gc.l_iSup

def qRevEq {X : Type} (s : QInv Q) (e : X → X → Q) : Prop :=
  (∀ x y, e x y ≤ e x x ⊓ e y y) ∧
  (∀ x y, e x y = s.u (e y x)) ∧
  (∀ x y, e x y = ql (e x y) (e y y) * e y y) ∧
  ∀ x y z, ql (e x y) (e y y) * e y z ≤ e x z

def claim_92 : Prop :=
  ∀ (T X : Type) [DQ T] (s : QInv T) (a : X → X → T),
    (QSim s a ↔ qRevEq s (fun x y => a y x)) ∧
    (qRevEq s a ↔ QSim s (fun x y => a y x))

theorem prove_claim_92 : claim_92 := by
  intro T X _ s
  have k (a : X → X → T) : QSim s a ↔ qRevEq s (fun x y => a y x) := by
    rw [(prove_claim_10 T X s a).1]
    constructor
    · rintro ⟨h,e,d,t⟩
      exact ⟨fun x y => (h y x).trans_eq (inf_comm _ _),fun x y => e y x,
        fun x y => d y x,fun x y z => t z y x⟩
    · rintro ⟨h,e,d,t⟩
      exact ⟨fun x y => (h y x).trans_eq (inf_comm _ _),fun x y => e y x,
        fun x y => d y x,fun x y z => t z y x⟩
  exact fun a => ⟨k a,(k fun x y => a y x).symm⟩

structure QInd where
  Obj : Type
  Ar : Obj → Obj → Type
  ord : ∀ {p q}, Ar p q → Ar p q → Prop
  tr : ∀ {p q} {a b c : Ar p q}, ord a b → ord b c → ord a c
  ident : ∀ p, Ar p p
  comp : ∀ {p q r}, Ar q r → Ar p q → Ar p r

structure QLifting (U V : QInd) where
  obj : U.Obj → V.Obj
  ar : ∀ {p q}, U.Ar p q → V.Ar (obj p) (obj q)
  mono : ∀ {p q} {a b : U.Ar p q}, U.ord a b → V.ord (ar a) (ar b)
  unit : ∀ p, V.ord (V.ident (obj p)) (ar (U.ident p))
  lax : ∀ {p q r} (b : U.Ar q r) (a : U.Ar p q),
    V.ord (V.comp (ar b) (ar a)) (ar (U.comp b a))

def qiEnr (U : QInd) {X : Type} (u : X → U.Obj) (a : ∀ x y, U.Ar (u x) (u y)) : Prop :=
  (∀ x, U.ord (U.ident (u x)) (a x x)) ∧
    ∀ x y z, U.ord (U.comp (a y z) (a x y)) (a x z)

def qiCast {U : QInd} {p q u v : U.Obj} (e : u = p) (d : v = q) (a : U.Ar u v) :
    U.Ar p q := e ▸ d ▸ a

def qiF (U : QInd) {X Y : Type} (u : X → U.Obj) (a : ∀ x y, U.Ar (u x) (u y))
    (v : Y → U.Obj) (b : ∀ x y, U.Ar (v x) (v y)) (f : X → Y) : Prop :=
  ∃ e : ∀ x, v (f x) = u x, ∀ x y, U.ord (a x y) (qiCast (e x) (e y) (b (f x) (f y)))

theorem qiNat {U V : QInd} (L : QLifting U V) {p q u v : U.Obj}
    (e : u = p) (d : v = q) (a : U.Ar u v) :
    L.ar (qiCast e d a) = qiCast (congrArg L.obj e) (congrArg L.obj d) (L.ar a) := by
  cases e
  cases d
  rfl

def claim_93 : Prop :=
  ∀ (U V : QInd) (L : QLifting U V) (X Y Z : Type)
    (u : X → U.Obj) (a : ∀ x y, U.Ar (u x) (u y)) (v : Y → U.Obj) (b : ∀ x y, U.Ar (v x) (v y)),
    (qiEnr U u a → qiEnr V (L.obj ∘ u) (fun x y => L.ar (a x y))) ∧
    (∀ f, qiF U u a v b f → qiF V (L.obj ∘ u) (fun x y => L.ar (a x y))
      (L.obj ∘ v) (fun x y => L.ar (b x y)) (QMapF f)) ∧
    QMapF (id : X → X) = id ∧ ∀ (f : X → Y) (g : Y → Z), QMapF (g ∘ f) = QMapF g ∘ QMapF f

theorem prove_claim_93 : claim_93 := by
  intro U V L X Y Z u a v b
  refine ⟨fun h => ⟨fun x => V.tr (L.unit _) (L.mono (h.1 x)),
    fun x y z => V.tr (L.lax _ _) (L.mono (h.2 x y z))⟩,?_,rfl,fun _ _ => rfl⟩
  rintro f ⟨e,h⟩
  refine ⟨fun x => congrArg L.obj (e x),fun x y => ?_⟩
  have k := L.mono (h x y)
  rw [qiNat] at k
  exact k

end Audit.A5570
