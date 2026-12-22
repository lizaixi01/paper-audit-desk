import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9404

open Audit.A3722

def audit3722LeaderEnc : ℕ := 30290311752885245213445496966824964397306917136619945533219129371122297191172021719401932218696885206176126446553576633021487806492824068318381273365740550101801357458254660710524418742954252562642622345446808972950996854069850117209888016369674026880756445449074076146524493377930246358133091706468861605955204081433470049040634661235302412923859717590299950830028580506639857958615214810265104263603854101642519034330612312533396722370275488980709204485792124001051447346458234623859397246323713

def audit3722TableEnc : ℕ := 106265326250053138505240072245841328910177719662470659805693753162631440845939354744722049275435271658296753144986746149277749646005212550387205241438448149119058918326148535576057835631895838059826359858599980249529422391530124798664093549652006837937873313101008801448723407326024112123242073791932879434640753259497177591659679482756545437147772575300627344827547574524414336343584706058494070371322518988784433539889391986657039538507449100323680054141496878334170199314224622427398645990203601053400653992860327460315443326481859705880472881255561747345843028060016308432984026084293975076779243065974831874883474121297709168990334021492061816083141313592134228541020714446167204796779332266262168268389629108255413982778002042465822326779027123383464091161579438894986614090897791311147978566122179795376223505834762270138085270284604627461030600094234327182177164167313709204450222227518197894731794109023621291006574953742913618431871787471815427169469187871036509179372101075400978870900797533531946058838989221907828368123105744875755247348525783950247058852903533227732400085812294388606039659594207103089744689813801265743405647239701946580840987948338036922920077975244441811388477495854095308462253363497685694097209599116790260287408415339215048335451757308334001323493684948620117988059175049005822238477660223070637703718625903421491381493195904697750016561525478785041964586439221534611637727411599820126266573851441255583059219276979467356674435508298192779998058775378684201652135677609135419582473121285890284189946001507500096953957106504093892786491169055571568958119594879698326553966594708615699504888953828490809781963179750507950163205403112989042175380461752612095094286734982850914403040927557112702599237700640012878948615320801565220562081240382490973359097314205587938578605533625572824306673899141646462951965148237331898347122056744837283065550187293497195557866732986044585454780956188490654811290979651083818145630949783450288153496167799339114379723372731129140158725702830089623867095118535260760169735802664425434746838074525864125608223495483539646330329975098892584457208419624889397033408303283697150823628447128739315206195006641127799083225672806018348198236035892439804195412207623837281493225681793972991372678637299854360253605555575907952542595722328931675188086193964339345380116703048110251564375790604830267995852784359482638497832822933498442937566370453934512755473403342549607066334275848776781831910842228056765061927847456944595028809843837938319567582119852049426358212897215355447596099023250841927680

def audit3722Leader (i : ℕ) : ℕ := (audit3722LeaderEnc >>> (10 * i)) % 1024

def audit3722Entry (j : ℕ) : ℕ × ℕ :=
  let e := (audit3722TableEnc >>> (13 * j)) % 8192
  (e % 256, e / 256)

def audit3722Check : Bool :=
  (List.range 654).all (fun j =>
    let p := audit3722Entry j
    decide (p.1 < 165) &&
      decide ((audit3722Leader p.1 * 2 ^ p.2) % 4097 = j + 1))

set_option maxRecDepth 100000 in
theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  letI : Fintype (GaloisField 2 24) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 24) := Classical.decEq _
  obtain ⟨u, hu⟩ : ∃ u : (GaloisField 2 24)ˣ, orderOf u = 16777215 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 24)ˣ)
    refine ⟨g, ?_⟩
    have hcard : Nat.card (GaloisField 2 24)ˣ = 16777215 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
      have hcard2 : Fintype.card (GaloisField 2 24) = 16777216 := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card 2 24 (by norm_num)]
        norm_num
      rw [hcard2]
    have hord := orderOf_eq_card_of_forall_mem_zpowers hg
    rwa [hcard] at hord
  set ξ : GaloisField 2 24 := ((u ^ 4095 : (GaloisField 2 24)ˣ) : GaloisField 2 24) with hξdef
  have hξ : IsPrimitiveRoot ξ 4097 := by
    rw [hξdef]
    have h1 : ((u ^ 4095 : (GaloisField 2 24)ˣ) : GaloisField 2 24) ^ 4097 = 1 := by
      have hunit : (u ^ 4095) ^ 4097 = 1 := by
        rw [← pow_mul]
        have hbig : u ^ 16777215 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
        convert hbig using 2
      have hval := congrArg Units.val hunit
      simpa using hval
    refine ⟨h1, fun l hl => ?_⟩
    have h2 : (u ^ 4095) ^ l = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact hl
    have hdvd : orderOf u ∣ 4095 * l := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
      exact h2
    rw [hu] at hdvd
    omega
  have hspec := h (ZMod 2) (GaloisField 2 24) ξ 1 655 (by simp) (by norm_num)
    (by norm_num) (by simpa using hξ)
  have hk : (Module.finrank (ZMod 2) (bchCode (ZMod 2) ξ 2 4097 655 1) : ℤ) = 81 := by
    have hb := hspec.1.2.2.2.2.2.2.2.2.1
      ⟨by norm_num [s5_d5, s5_d4, s5_d3, s5_d2, s5_d1],
       by norm_num [s5_d4, s5_d3, s5_d2, s5_d1]⟩
    have hb1 := hb.1
    norm_num at hb1
    exact hb1
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 24) (ZMod 2) (GaloisField 2 24)) :=
    ⟨Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 24) (GaloisField.finrank 2 (by norm_num))⟩
  set φ : (Fin 4097 → ZMod 2) →ₗ[ZMod 2]
      (Fin 165 × Fin 24 → ZMod 2) :=
  { toFun := fun c p => b.repr (∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
        * (ξ ^ audit3722Leader p.1.val) ^ (l : ℕ)) p.2
    map_add' := fun c d => by
      ext ⟨a, i⟩
      simp [Finset.sum_add_distrib, add_mul]
    map_smul' := fun a c => by
      ext ⟨d, i⟩
      have hsum : (∑ l, algebraMap (ZMod 2) (GaloisField 2 24) a *
            algebraMap (ZMod 2) (GaloisField 2 24) (c l)
            * (ξ ^ audit3722Leader d.val) ^ (l : ℕ))
          = algebraMap (ZMod 2) (GaloisField 2 24) a *
            ∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
              * (ξ ^ audit3722Leader d.val) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, hsum]
      rw [← Algebra.smul_def, map_smul]
      simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hkerle : LinearMap.ker φ ≤ bchCode (ZMod 2) ξ 2 4097 655 1 := by
    intro c hc i hi
    have hc0 : φ c = 0 := hc
    have heval : ∀ i : Fin 165,
        ∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
          * (ξ ^ audit3722Leader i.val) ^ (l : ℕ) = 0 := by
      intro i
      have hrepr : b.repr (∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
          * (ξ ^ audit3722Leader i.val) ^ (l : ℕ)) = 0 := by
        ext k
        have := congrFun hc0 (i, k)
        simpa [φ] using this
      exact b.repr.map_eq_zero_iff.mp hrepr
    have hdouble : ∀ t : ℕ,
        ∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l) * (ξ ^ (2 * t)) ^ (l : ℕ)
          = (∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
              * (ξ ^ t) ^ (l : ℕ)) ^ 2 := by
      intro t
      rw [sum_pow_char 2]
      apply Finset.sum_congr rfl
      intro l _
      have hsq : (algebraMap (ZMod 2) (GaloisField 2 24) (c l)) ^ 2
          = algebraMap (ZMod 2) (GaloisField 2 24) (c l) := by
        rw [← map_pow]
        congr 1
        have hall : ∀ x : ZMod 2, x ^ 2 = x := by intro x; fin_cases x <;> rfl
        exact hall (c l)
      have hpow2 : (ξ ^ (2 * t)) ^ (l : ℕ) = ((ξ ^ t) ^ (l : ℕ)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [mul_pow, hsq, hpow2]
    have hS : ∀ a m : ℕ,
        ∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
            * (ξ ^ (a * 2 ^ m)) ^ (l : ℕ)
          = (∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l)
              * (ξ ^ a) ^ (l : ℕ)) ^ (2 ^ m) := by
      intro a m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
        rw [h1, hdouble, ih, ← pow_mul, pow_succ]
    rw [bchDefiningSet] at hi
    obtain ⟨j, hj, hi2⟩ := Finset.mem_biUnion.mp hi
    rw [Finset.mem_range] at hj
    rw [cycCoset] at hi2
    obtain ⟨k, -, hik⟩ := Finset.mem_image.mp hi2
    have hcheck : audit3722Check = true := by rfl
    have hjcheck := (List.all_eq_true.mp hcheck) j (List.mem_range.mpr hj)
    simp only [audit3722Check, Bool.and_eq_true, decide_eq_true_eq] at hjcheck
    obtain ⟨hp1, hptab⟩ := hjcheck
    set p := audit3722Entry j with hpdef
    have hmodeq : i ≡ audit3722Leader p.1 * 2 ^ (p.2 + k) [MOD 4097] := by
      have h1 : i ≡ (1 + j) * 2 ^ k [MOD 4097] := by
        rw [← hik]
        exact Nat.mod_modEq ((1 + j) * 2 ^ k) 4097
      have h2 : (1 + j) ≡ audit3722Leader p.1 * 2 ^ p.2 [MOD 4097] := by
        rw [add_comm 1 j, ← hptab]
        exact Nat.mod_modEq (audit3722Leader p.1 * 2 ^ p.2) 4097
      calc i ≡ (1 + j) * 2 ^ k [MOD 4097] := h1
        _ ≡ (audit3722Leader p.1 * 2 ^ p.2) * 2 ^ k [MOD 4097] := Nat.ModEq.mul_right _ h2
        _ = audit3722Leader p.1 * 2 ^ (p.2 + k) := by ring
    have hξi : ξ ^ i = ξ ^ (audit3722Leader p.1 * 2 ^ (p.2 + k)) := by
      have hord : orderOf ξ = 4097 := hξ.eq_orderOf.symm
      have e1 : ξ ^ (i % 4097) = ξ ^ i := by
        rw [← hord]; exact pow_mod_orderOf ξ i
      have e2 : ξ ^ ((audit3722Leader p.1 * 2 ^ (p.2 + k)) % 4097)
          = ξ ^ (audit3722Leader p.1 * 2 ^ (p.2 + k)) := by
        rw [← hord]; exact pow_mod_orderOf ξ _
      rw [← e1, ← e2, hmodeq]
    show ∑ l, algebraMap (ZMod 2) (GaloisField 2 24) (c l) * (ξ ^ i) ^ (l : ℕ) = 0
    rw [hξi, hS, heval ⟨p.1, hp1⟩]
    simp
  have hdimker : 137 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 3960 := by
      calc Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (Fin 165 × Fin 24 → ZMod 2) :=
            Submodule.finrank_le _
        _ = 3960 := by
            rw [Module.finrank_pi]
            simp [Fintype.card_prod]
    have hdom : Module.finrank (ZMod 2) (Fin 4097 → ZMod 2) = 4097 := by simp
    omega
  have hdim : 137 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) ξ 2 4097 655 1) :=
    le_trans hdimker (Submodule.finrank_mono hkerle)
  omega

end Sub.S9404
