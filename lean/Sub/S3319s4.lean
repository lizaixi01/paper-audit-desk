import Mathlib
import Audit.A3319
import Audit.A3319s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s4

open Audit.A3319 Audit.A3319s4 Finset
private abbrev Point := ℝ × ℝ

private theorem line (p q r : Point) (hn : p ≠ q) :
    Collinear ℝ ({p,q,r} : Set Point) ↔
      ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        a * p.1 + b * p.2 = c ∧ a * q.1 + b * q.2 = c ∧ a * r.1 + b * r.2 = c := by
  rw [collinear_iff_of_mem (by simp : p ∈ ({p,q,r} : Set Point))]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨x,hx⟩ := hv q (by simp)
    obtain ⟨y,hy⟩ := hv r (by simp)
    change q = x • v + p at hx
    change r = y • v + p at hy
    refine ⟨v.2,-v.1,_,?_,rfl,?_,?_⟩
    · by_contra! h
      have hv0 : v = 0 := Prod.ext (by simpa using h.2) h.1
      exact hn (by simpa [hv0] using hx.symm)
    · rw [hx]
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    · rw [hy]
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
  · rintro ⟨a,b,c,hab,hp,hq,hr⟩
    refine ⟨(b,-a),fun z hz => ?_⟩
    have he : a*z.1 + b*z.2 = c := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    rcases hab with ha|hb
    · refine ⟨(p.2-z.2)/a, ?_⟩
      change z = _ • (b,-a) + p
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        field_simp <;> linarith
    · refine ⟨(z.1-p.1)/b, ?_⟩
      change z = _ • (b,-a) + p
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        field_simp <;> linarith

private theorem position (X : Finset Point) : GenPos X ↔ GeneralPosition X := by
  constructor
  · intro h p hp q hq r hr pq pr qr hc
    exact h p hp q hq r hr pq qr pr ((line p q r pq).mpr hc)
  · intro h p hp q hq r hr pq qr pr hc
    exact h p hp q hq r hr pq pr qr ((line p q r pq).mp hc)

private theorem cups (X : Finset Point) : Audit.A3319.IsCup X ↔ Audit.A3319s4.IsCup X := by
  unfold Audit.A3319.IsCup Audit.A3319s4.IsCup Audit.A3319s4.fst Audit.A3319s4.snd
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h p hp
    obtain ⟨m,hm⟩ := h p hp
    exact ⟨m,p.2-m*p.1,by ring,fun q hq _ => by linarith [hm q hq]⟩
  · intro h p hp
    obtain ⟨m,b,he,hm⟩ := h p hp
    refine ⟨m,fun q hq => ?_⟩
    by_cases eq : q=p
    · rw [eq]
    · linarith [hm q hq eq]

private theorem caps (X : Finset Point) : Audit.A3319.IsCap X ↔ Audit.A3319s4.IsCap X := by
  unfold Audit.A3319.IsCap Audit.A3319s4.IsCap Audit.A3319s4.fst Audit.A3319s4.snd
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h p hp
    obtain ⟨m,hm⟩ := h p hp
    exact ⟨m,p.2-m*p.1,by ring,fun q hq _ => by linarith [hm q hq]⟩
  · intro h p hp
    obtain ⟨m,b,he,hm⟩ := h p hp
    refine ⟨m,fun q hq => ?_⟩
    by_cases eq : q=p
    · rw [eq]
    · linarith [hm q hq eq]

private theorem geom (k l : ℕ) : fVal k l = Audit.A3319s4.f k l := by
  unfold fVal Audit.A3319s4.f
  apply congrArg sInf
  ext n
  simp only [Set.mem_setOf_eq,CupCapProp,position,cups,caps,HasCup,HasCap]
  exact forall_congr' fun _ => ⟨fun h hn hp => h hp hn,fun h hp hn => h hn hp⟩

open Audit.A3319 Audit.A3319s4 Finset
variable {N : ℕ}
private abbrev Tri (N : ℕ) := Finset (Fin N) → Bool
private abbrev Indexed := ℕ → ℕ → ℕ → Bool
private def num : Fin N ↪ ℕ :=
  ⟨fun i => i.val+1, fun x y h => Fin.ext (Nat.succ.inj h)⟩
private theorem idx (i : Fin N) : num i = i.val + 1 := rfl
private theorem hasIdx (i : ℕ) (h : 1 ≤ i ∧ i ≤ N) : ∃ x : Fin N, num x = i :=
  ⟨⟨i-1,by omega⟩, by rw [idx]; simp; omega⟩

private def same (s : Tri N) (t : Indexed) : Prop :=
  ∀ a b c, a < b → b < c → s {a,b,c} = t (num a) (num b) (num c)

private theorem sorted {a b c x y z : Fin N} (ab : a < b) (bc : b < c)
    (xy : x < y) (yz : y < z) (e : ({a,b,c} : Finset _) = {x,y,z}) :
    a = x ∧ b = y ∧ c = z := by
  have ha : a ∈ ({x,y,z} : Finset _) := by rw [← e]; simp
  have hb : b ∈ ({x,y,z} : Finset _) := by rw [← e]; simp
  have hc : c ∈ ({x,y,z} : Finset _) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at ha hb hc
  omega

private theorem ofIndex (N : ℕ) (t : Indexed) : ∃ s : Tri N, same s t := by
  classical
  let P := fun S : Finset (Fin N) => ∃ a b c : Fin N, a < b ∧ b < c ∧ S = {a,b,c} ∧
    t (num a) (num b) (num c) = true
  refine ⟨fun S => decide (P S),?_⟩
  intro a b c ab bc
  change decide (P {a,b,c}) = _
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,z,xy,yz,e,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := sorted ab bc xy yz e
    exact h
  · exact fun h => ⟨a,b,c,ab,bc,rfl,h⟩

private theorem ofSet (s : Tri N) : ∃ t : Indexed, same s t := by
  classical
  let P := fun i j k : ℕ => ∃ a b c : Fin N, num a = i ∧ num b = j ∧ num c = k ∧ s {a,b,c} = true
  refine ⟨fun i j k => decide (P i j k),?_⟩
  intro a b c _ _
  change s {a,b,c} = decide _
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨a,b,c,rfl,rfl,rfl,h⟩
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    rw [num.injective hx,num.injective hy,num.injective hz] at h
    exact h

private theorem ord {a b : Fin N} : num a < num b ↔ a < b := by
  rw [idx,idx]; omega

private theorem consistent {s : Tri N} {t : Indexed} (h : same s t) :
    TransColor N s ↔ TransitiveColoring N t := by
  constructor
  · intro hs i j k l hi ij jk kl hl
    obtain ⟨a,rfl⟩ := hasIdx (N:=N) i (by omega)
    obtain ⟨b,rfl⟩ := hasIdx (N:=N) j (by omega)
    obtain ⟨c,rfl⟩ := hasIdx (N:=N) k (by omega)
    obtain ⟨d,rfl⟩ := hasIdx (N:=N) l (by omega)
    rw [ord] at ij jk kl
    have f := hs a b c d ij jk kl
    rw [h _ _ _ ij jk,h _ _ _ jk kl,h _ _ _ ij (jk.trans kl),h _ _ _ (ij.trans jk) kl] at f
    exact ⟨fun p q => f.1 ⟨p,q⟩,fun p q => f.2 ⟨p,q⟩⟩
  · intro ht a b c d ab bc cd
    have f := ht (num a) (num b) (num c) (num d) (by rw [idx];omega)
      (ord.mpr ab) (ord.mpr bc) (ord.mpr cd) (by rw [idx];omega)
    rw [h _ _ _ ab bc,h _ _ _ bc cd,h _ _ _ ab (bc.trans cd),h _ _ _ (ab.trans bc) cd]
    exact ⟨fun p => f.1 p.1 p.2,fun p => f.2 p.1 p.2⟩

private def monoF (s : Tri N) (v : Bool) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    a ≠ b → b ≠ c → a ≠ c → s {a,b,c} = v

private def monoI (N : ℕ) (t : Indexed) (v : Bool) (k : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = k ∧ (∀ i ∈ T, 1 ≤ i ∧ i ≤ N) ∧
    ∀ i ∈ T, ∀ j ∈ T, ∀ m ∈ T, i < j → j < m → t i j m = v

private theorem toIndex {s : Tri N} {t : Indexed} (h : same s t) {v : Bool} {k : ℕ}
    (hS : monoF s v k) : monoI N t v k := by
  obtain ⟨S,hs,hh⟩ := hS
  refine ⟨S.map num, (card_map _).trans hs,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    rw [idx]; omega
  · intro i hi j hj m hm ij jm
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hm
    rw [ord] at ij jm
    rw [← h a b c ij jm]
    exact hh a ha b hb c hc ij.ne jm.ne (ij.trans jm).ne

private theorem toSet {s : Tri N} {t : Indexed} (h : same s t) {v : Bool} {k : ℕ}
    (hT : monoI N t v k) : monoF s v k := by
  obtain ⟨T,ht,bd,hh⟩ := hT
  let S := univ.filter (fun x : Fin N => num x ∈ T)
  have hit : ∀ a ∈ S, num a ∈ T := fun _ h => (mem_filter.mp h).2
  have cs : S.card = T.card := by
    refine card_bij (fun x _ => num x) hit (fun _ _ _ _ he => num.injective he) ?_
    intro i hi
    obtain ⟨x,rfl⟩ := hasIdx i (bd i hi)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have hs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → s {a,b,c} = v := by
    intro a ha b hb c hc ab bc
    rw [h a b c ab bc]
    exact hh _ (hit a ha) _ (hit b hb) _ (hit c hc) (ord.mpr ab) (ord.mpr bc)
  refine ⟨S,cs.trans ht,?_⟩
  intro a ha b hb c hc ab bc ac
  have swap (i j l : Fin N) : s {i,j,l} = s {j,i,l} := by rw [Finset.insert_comm]
  have last (i j l : Fin N) : s {i,j,l} = s {i,l,j} := by rw [Finset.pair_comm j l]
  rcases lt_or_gt_of_ne ab with ab|ba
  · rcases lt_or_gt_of_ne bc with bc|cb
    · exact hs a ha b hb c hc ab bc
    rcases lt_or_gt_of_ne ac with ac|ca
    · exact (last a b c).trans (hs a ha c hc b hb ac cb)
    · exact (last a b c).trans ((swap a c b).trans (hs c hc a ha b hb ca ab))
  · rcases lt_or_gt_of_ne ac with ac|ca
    · exact (swap a b c).trans (hs b hb a ha c hc ba ac)
    rcases lt_or_gt_of_ne bc with bc|cb
    · exact (swap a b c).trans ((last b a c).trans (hs b hb c hc a ha bc ca))
    · exact (swap a b c).trans ((last b a c).trans ((swap b c a).trans (hs c hc b hb a ha cb ba)))

private theorem colors (k l : ℕ) : gVal k l = Audit.A3319s4.g k l := by
  unfold gVal Audit.A3319s4.g
  apply congrArg sInf
  ext n
  change (∀ s : Tri n, TransColor n s → monoF s true k ∨ monoF s false l) ↔
    (∀ t : Indexed, TransitiveColoring n t → monoI n t true k ∨ monoI n t false l)
  constructor
  · intro h t ht
    obtain ⟨s,e⟩ := ofIndex n t
    exact (h s ((consistent e).mpr ht)).imp (toIndex e) (toIndex e)
  · intro h s hs
    obtain ⟨t,e⟩ := ofSet s
    exact (h t ((consistent e).mp hs)).imp (toSet e) (toSet e)

theorem solution : Audit.A3319.claim_4 ↔ Audit.A3319s4.claim_1 := by
  unfold Audit.A3319.claim_4 Audit.A3319s4.claim_1
  simp only [geom,colors]

end Sub.S3319s4
