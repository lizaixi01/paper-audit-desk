import Audit.A2706

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6239

/-
  Proof of Audit.A2706.claim_1 (arXiv:1304.1462 Theorem 1):
  Existence of a q-Steiner system S_2(2, 3, 13) over F_2 in E = F_2[X] / (X^13 + X^12 + X^10 + X^9 + 1).
-/

/- Part 1: Computable GF(2^13) arithmetic, witness chains, and 630-coset inverse BST -/

def xor13Aux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => (a % 2 + b % 2) % 2 + 2 * xor13Aux k (a / 2) (b / 2)

def xor13 (a b : Nat) : Nat := xor13Aux 13 a b

def xmul (a : Nat) : Nat := if 4096 ≤ a then xor13 ((a - 4096) * 2) 5633 else a * 2

def mul13Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if a % 2 = 1 then xor13 acc b else acc
    mul13Aux k (a / 2) (xmul b) acc'

def mul13 (a b : Nat) : Nat := mul13Aux 13 a b 0

def pow2Tab (k : Nat) : Nat :=
  match k with | 0 => 2 | 1 => 4 | 2 => 16 | 3 => 256 | 4 => 1038 | 5 => 6839 | 6 => 5784 | 7 => 4000 | 8 => 5976 | 9 => 429 | 10 => 6748 | 11 => 6366 | 12 => 4833 | _ => 1

def checkPow2Tab : Bool :=
  (List.range 13).all (fun k => pow2Tab k < 8192) &&
  (List.range 12).all (fun k => mul13 (pow2Tab k) (pow2Tab k) == pow2Tab (k + 1)) &&
  (mul13 (pow2Tab 12) (pow2Tab 12) == 2)

def orbExp (m i : Nat) : Nat :=
  match m with
  | 0 => match i with | 0 => 0 | 1 => 1 | 2 => 7258 | 3 => 1249 | 4 => 8105 | 5 => 5040 | _ => 7978
  | 1 => match i with | 0 => 0 | 1 => 7 | 2 => 6681 | 3 => 1857 | 4 => 7259 | 5 => 7381 | _ => 7908
  | 2 => match i with | 0 => 0 | 1 => 9 | 2 => 7714 | 3 => 1144 | 4 => 1945 | 5 => 8102 | _ => 6771
  | 3 => match i with | 0 => 0 | 1 => 11 | 2 => 1941 | 3 => 209 | 4 => 3565 | 5 => 6579 | _ => 2926
  | 4 => match i with | 0 => 0 | 1 => 12 | 2 => 3696 | 3 => 2181 | 4 => 6673 | 5 => 6965 | _ => 2519
  | 5 => match i with | 0 => 0 | 1 => 13 | 2 => 8110 | 3 => 4821 | 4 => 8052 | 5 => 5178 | _ => 7823
  | 6 => match i with | 0 => 0 | 1 => 17 | 2 => 5132 | 3 => 291 | 4 => 1199 | 5 => 8057 | _ => 6266
  | 7 => match i with | 0 => 0 | 1 => 20 | 2 => 3996 | 3 => 1075 | 4 => 7313 | 5 => 4776 | _ => 3939
  | 8 => match i with | 0 => 0 | 1 => 21 | 2 => 6087 | 3 => 2900 | 4 => 4915 | 5 => 4226 | _ => 8008
  | 9 => match i with | 0 => 0 | 1 => 27 | 2 => 3572 | 3 => 1190 | 4 => 6710 | 5 => 4989 | _ => 5199
  | 10 => match i with | 0 => 0 | 1 => 30 | 2 => 682 | 3 => 141 | 4 => 6256 | 5 => 6406 | _ => 2024
  | 11 => match i with | 0 => 0 | 1 => 31 | 2 => 1243 | 3 => 814 | 4 => 4434 | 5 => 1161 | _ => 6254
  | 12 => match i with | 0 => 0 | 1 => 37 | 2 => 5396 | 3 => 258 | 4 => 6469 | 5 => 2093 | _ => 4703
  | 13 => match i with | 0 => 0 | 1 => 115 | 2 => 1272 | 3 => 949 | 4 => 4539 | 5 => 4873 | _ => 1580
  | 14 => match i with | 0 => 0 | 1 => 119 | 2 => 6670 | 3 => 490 | 4 => 6812 | 5 => 7312 | _ => 5941
  | _ => 0

def orbChain (m i : Nat) : List (Nat × Nat) :=
  match m with
  | 0 => match i with | 0 => [] | 1 => [(0, 2)] | 2 => [(1, 4), (3, 1024), (4, 5346), (6, 6002), (10, 5297), (11, 145), (12, 3)] | 3 => [(0, 2), (5, 879), (6, 5989), (7, 7542), (10, 177)] | 4 => [(0, 2), (3, 512), (5, 3856), (7, 2424), (8, 4346), (9, 4623), (10, 3256), (11, 5486), (12, 176)] | 5 => [(4, 1038), (5, 5677), (7, 6206), (8, 1907), (9, 5631), (12, 179)] | _ => [(1, 4), (3, 1024), (5, 7712), (8, 4439), (9, 2131), (10, 5222), (11, 1935), (12, 178)]
  | 1 => match i with | 0 => [] | 1 => [(0, 2), (1, 8), (2, 128)] | 2 => [(0, 2), (3, 512), (4, 2673), (9, 5578), (11, 3598), (12, 129)] | 3 => [(0, 2), (6, 6961), (8, 3169), (9, 6953), (10, 7)] | 4 => [(0, 2), (1, 8), (3, 2048), (4, 8133), (6, 6373), (10, 8035), (11, 290), (12, 6)] | 5 => [(0, 2), (2, 32), (4, 967), (6, 6363), (7, 6376), (10, 2729), (11, 3884), (12, 135)] | _ => [(2, 16), (5, 7032), (6, 3886), (7, 1461), (9, 5574), (10, 1734), (11, 7516), (12, 134)]
  | 2 => match i with | 0 => [] | 1 => [(0, 2), (3, 512)] | 2 => [(1, 4), (5, 1758), (9, 4003), (10, 1785), (11, 3978), (12, 513)] | 3 => [(3, 256), (4, 7736), (5, 6598), (6, 7631), (10, 534)] | 4 => [(0, 2), (3, 512), (4, 2673), (7, 6639), (8, 4410), (9, 1729), (10, 535)] | 5 => [(1, 4), (2, 64), (5, 482), (7, 303), (8, 3999), (9, 4609), (10, 407), (11, 5165), (12, 22)] | _ => [(0, 2), (1, 8), (4, 5745), (5, 1390), (6, 2430), (9, 3576), (11, 1629), (12, 23)]
  | 3 => match i with | 0 => [] | 1 => [(0, 2), (1, 8), (3, 2048)] | 2 => [(0, 2), (2, 32), (4, 967), (7, 4798), (8, 7379), (9, 780), (10, 2049)] | 3 => [(0, 2), (4, 2076), (6, 7981), (7, 6798)] | 4 => [(0, 2), (2, 32), (3, 5633), (5, 7941), (6, 4789), (7, 7265), (8, 5545), (10, 263), (11, 6799)] | 5 => [(0, 2), (1, 8), (4, 5745), (5, 1390), (7, 6644), (8, 3481), (11, 4340), (12, 4750)] | _ => [(1, 4), (2, 64), (3, 6659), (5, 2059), (6, 4971), (8, 3577), (9, 7965), (11, 4751)]
  | 4 => match i with | 0 => [] | 1 => [(2, 16), (3, 4096)] | 2 => [(4, 1038), (5, 5677), (6, 6063), (9, 447), (10, 2017), (11, 4097)] | 3 => [(0, 2), (2, 32), (7, 7691), (11, 6967)] | 4 => [(0, 2), (4, 2076), (9, 5961), (11, 266), (12, 6966)] | 5 => [(0, 2), (2, 32), (4, 967), (5, 5560), (8, 7543), (9, 5525), (11, 4783), (12, 2871)] | _ => [(0, 2), (1, 8), (2, 128), (4, 3868), (6, 3950), (7, 4002), (8, 6634), (11, 2870)]
  | 5 => match i with | 0 => [] | 1 => [(0, 2), (2, 32), (3, 5633)] | 2 => [(1, 4), (2, 64), (3, 6659), (5, 2059), (7, 7439), (8, 5980), (9, 5119), (10, 4361), (11, 4570), (12, 5632)] | 3 => [(0, 2), (2, 32), (4, 967), (6, 6363), (7, 6376), (9, 3520), (12, 5446)] | 4 => [(2, 16), (4, 6883), (5, 2780), (6, 4860), (8, 7760), (9, 878), (10, 6666), (11, 8112), (12, 5447)] | 5 => [(1, 4), (3, 1024), (4, 5346), (5, 2842), (10, 3690), (12, 839)] | _ => [(0, 2), (1, 8), (2, 128), (3, 519), (7, 4826), (9, 7615), (10, 1900), (11, 7194), (12, 838)]
  | 6 => match i with | 0 => [] | 1 => [(0, 2), (4, 2076)] | 2 => [(2, 16), (3, 4096), (10, 7889), (12, 2077)] | 3 => [(0, 2), (1, 8), (5, 3516), (8, 7398)] | 4 => [(0, 2), (1, 8), (2, 128), (3, 519), (5, 4118), (7, 3103), (10, 7399)] | 5 => [(0, 2), (3, 512), (4, 2673), (5, 1421), (6, 3487), (8, 7702), (9, 450), (10, 5969), (11, 5143), (12, 5370)] | _ => [(1, 4), (3, 1024), (4, 5346), (5, 2842), (6, 6974), (11, 1639), (12, 5371)]
  | 7 => match i with | 0 => [] | 1 => [(2, 16), (4, 6883)] | 2 => [(2, 16), (3, 4096), (4, 2443), (7, 6012), (8, 3031), (9, 9), (10, 4280), (11, 6882)] | 3 => [(0, 2), (1, 8), (4, 5745), (5, 1390), (10, 5412)] | 4 => [(0, 2), (4, 2076), (7, 4459), (10, 7919), (11, 8049), (12, 5413)] | 5 => [(3, 256), (5, 1928), (7, 1212), (9, 1035), (12, 4039)] | _ => [(0, 2), (1, 8), (5, 3516), (6, 1943), (8, 2325), (9, 1668), (10, 4122), (11, 4038)]
  | 8 => match i with | 0 => [] | 1 => [(0, 2), (2, 32), (4, 967)] | 2 => [(0, 2), (1, 8), (2, 128), (6, 3168), (7, 7559), (8, 7167), (9, 586), (10, 100), (12, 966)] | 3 => [(2, 16), (4, 6883), (6, 5997), (8, 259), (9, 8191), (11, 7694)] | 4 => [(0, 2), (1, 8), (4, 5745), (5, 1390), (8, 4573), (9, 2277), (12, 7695)] | 5 => [(1, 4), (7, 2177), (12, 7625)] | _ => [(3, 256), (6, 6336), (8, 7845), (9, 5312), (10, 896), (11, 6897), (12, 7624)]
  | 9 => match i with | 0 => [] | 1 => [(0, 2), (1, 8), (3, 2048), (4, 8133)] | 2 => [(2, 16), (4, 6883), (5, 2780), (6, 4860), (7, 2260), (8, 4841), (10, 391), (11, 8132)] | 3 => [(1, 4), (2, 64), (5, 482), (7, 303), (10, 2159)] | 4 => [(1, 4), (2, 64), (4, 1934), (5, 7537), (9, 4219), (11, 6511), (12, 2158)] | 5 => [(0, 2), (2, 32), (3, 5633), (4, 4886), (5, 723), (6, 500), (8, 2923), (9, 7200), (12, 6058)] | _ => [(0, 2), (1, 8), (2, 128), (3, 519), (6, 2635), (10, 3664), (12, 6059)]
  | 10 => match i with | 0 => [] | 1 => [(1, 4), (2, 64), (3, 6659), (4, 4141)] | 2 => [(1, 4), (3, 1024), (5, 7712), (7, 4848), (9, 4140)] | 3 => [(0, 2), (2, 32), (3, 5633), (7, 8118)] | 4 => [(4, 1038), (5, 5677), (6, 6063), (11, 753), (12, 8119)] | 5 => [(1, 4), (2, 64), (8, 6706), (11, 7551), (12, 3995)] | _ => [(3, 256), (5, 1928), (6, 7397), (7, 339), (8, 3229), (9, 66), (10, 3994)]
  | 11 => match i with | 0 => [] | 1 => [(0, 2), (1, 8), (2, 128), (3, 519), (4, 5723)] | 2 => [(0, 2), (1, 8), (3, 2048), (4, 8133), (6, 6373), (7, 5157), (10, 5722)] | 3 => [(1, 4), (2, 64), (3, 6659), (5, 2059), (8, 4478), (9, 1847)] | 4 => [(1, 4), (4, 4152), (6, 2139), (8, 5824), (12, 1846)] | 5 => [(0, 2), (3, 512), (7, 2747), (10, 4460)] | _ => [(1, 4), (2, 64), (3, 6659), (5, 2059), (6, 4971), (11, 3388), (12, 4461)]
  | 12 => match i with | 0 => [] | 1 => [(0, 2), (2, 32), (5, 241)] | 2 => [(2, 16), (4, 6883), (8, 5569), (10, 6993), (12, 240)] | 3 => [(1, 4), (8, 1891)] | 4 => [(0, 2), (2, 32), (6, 792), (8, 7700), (11, 7731), (12, 1890)] | 5 => [(0, 2), (2, 32), (3, 5633), (5, 7941), (11, 1938)] | _ => [(0, 2), (1, 8), (2, 128), (3, 519), (4, 5723), (6, 2137), (9, 5906), (12, 1939)]
  | 13 => match i with | 0 => [] | 1 => [(0, 2), (1, 8), (4, 5745), (5, 1390), (6, 2430)] | 2 => [(3, 256), (4, 7736), (5, 6598), (6, 7631), (7, 3911), (10, 2431)] | 3 => [(0, 2), (2, 32), (4, 967), (5, 5560), (7, 3026), (8, 101), (9, 1018)] | 4 => [(0, 2), (1, 8), (3, 2048), (4, 8133), (5, 5684), (7, 4761), (8, 6464), (12, 1019)] | 5 => [(0, 2), (3, 512), (8, 2452), (9, 2477), (12, 2692)] | _ => [(2, 16), (3, 4096), (5, 5250), (9, 6518), (10, 2693)]
  | 14 => match i with | 0 => [] | 1 => [(0, 2), (1, 8), (2, 128), (4, 3868), (5, 3299), (6, 5607)] | 2 => [(1, 4), (2, 64), (3, 6659), (9, 1065), (11, 3489), (12, 5606)] | 3 => [(1, 4), (3, 1024), (5, 7712), (6, 8086), (7, 1356), (8, 1141)] | 4 => [(2, 16), (3, 4096), (4, 2443), (7, 6012), (9, 4190), (11, 6425), (12, 1140)] | 5 => [(4, 1038), (7, 5045), (10, 5239), (11, 5304), (12, 4498)] | _ => [(0, 2), (2, 32), (4, 967), (5, 5560), (8, 7543), (9, 5525), (10, 1736), (12, 4499)]
  | _ => []

def checkChain (cur : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (k, nxt) :: rest => (k < 13) && (nxt < 8192) && (mul13 cur (pow2Tab k) == nxt) && checkChain nxt rest

def sumPow2 : List (Nat × Nat) → Nat
  | [] => 0
  | (k, _) :: rest => 2 ^ k + sumPow2 rest

def lastVal (cur : Nat) : List (Nat × Nat) → Nat
  | [] => cur
  | (_, nxt) :: rest => lastVal nxt rest

def checkOrbitChains : Bool :=
  (List.range 15).all fun m =>
    (List.range 7).all fun i =>
      (orbExp m i < 8191) && checkChain 1 (orbChain m i) && (sumPow2 (orbChain m i) == orbExp m i)

def checkOrbitXors : Bool :=
  (List.range 15).all fun m =>
    (xor13 (lastVal 1 (orbChain m 0)) (lastVal 1 (orbChain m 1)) == lastVal 1 (orbChain m 2)) &&
    (xor13 (lastVal 1 (orbChain m 0)) (lastVal 1 (orbChain m 3)) == lastVal 1 (orbChain m 4)) &&
    (xor13 (lastVal 1 (orbChain m 1)) (lastVal 1 (orbChain m 3)) == lastVal 1 (orbChain m 5)) &&
    (xor13 (lastVal 1 (orbChain m 2)) (lastVal 1 (orbChain m 3)) == lastVal 1 (orbChain m 6))

def rho13Aux : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | k + 1, cur, best =>
    let best' := if cur < best then cur else best
    let nxt := if 8191 ≤ cur * 2 then cur * 2 - 8191 else cur * 2
    rho13Aux k nxt best'

def rho13 (d : Nat) : Nat := rho13Aux 13 d d

inductive BST
  | L : BST
  | N : Nat → Nat → BST → BST → BST

def lookupBST : BST → Nat → Nat
  | BST.L, _ => 0
  | BST.N k v l r, x =>
    if x < k then lookupBST l x
    else if k < x then lookupBST r x
    else v

def invTree : BST := (BST.N 733 282 (BST.N 331 501 (BST.N 159 639 (BST.N 79 412 (BST.N 39 10 (BST.N 19 274 (BST.N 9 99 (BST.N 5 344 (BST.N 3 197 (BST.N 1 1 BST.L BST.L) BST.L) (BST.N 7 50 BST.L BST.L)) (BST.N 15 491 (BST.N 13 246 (BST.N 11 148 BST.L BST.L) BST.L) (BST.N 17 295 BST.L BST.L))) (BST.N 29 275 (BST.N 25 335 (BST.N 23 287 (BST.N 21 393 BST.L BST.L) BST.L) (BST.N 27 442 BST.L BST.L)) (BST.N 35 309 (BST.N 33 600 (BST.N 31 540 BST.L BST.L) BST.L) (BST.N 37 589 BST.L BST.L)))) (BST.N 59 181 (BST.N 49 134 (BST.N 45 20 (BST.N 43 28 (BST.N 41 576 BST.L BST.L) BST.L) (BST.N 47 260 BST.L BST.L)) (BST.N 55 131 (BST.N 53 33 (BST.N 51 435 BST.L BST.L) BST.L) (BST.N 57 387 BST.L BST.L))) (BST.N 69 143 (BST.N 65 591 (BST.N 63 34 (BST.N 61 82 BST.L BST.L) BST.L) (BST.N 67 329 BST.L BST.L)) (BST.N 75 523 (BST.N 73 229 (BST.N 71 704 BST.L BST.L) BST.L) (BST.N 77 657 BST.L BST.L))))) (BST.N 119 687 (BST.N 99 157 (BST.N 89 133 (BST.N 85 566 (BST.N 83 414 (BST.N 81 259 BST.L BST.L) BST.L) (BST.N 87 29 BST.L BST.L)) (BST.N 95 532 (BST.N 93 207 (BST.N 91 437 BST.L BST.L) BST.L) (BST.N 97 117 BST.L BST.L))) (BST.N 109 630 (BST.N 105 482 (BST.N 103 662 (BST.N 101 296 BST.L BST.L) BST.L) (BST.N 107 43 BST.L BST.L)) (BST.N 115 638 (BST.N 113 521 (BST.N 111 500 BST.L BST.L) BST.L) (BST.N 117 242 BST.L BST.L)))) (BST.N 141 493 (BST.N 131 423 (BST.N 125 719 (BST.N 123 582 (BST.N 121 109 BST.L BST.L) BST.L) (BST.N 127 46 BST.L BST.L)) (BST.N 137 304 (BST.N 135 372 (BST.N 133 705 BST.L BST.L) BST.L) (BST.N 139 273 BST.L BST.L))) (BST.N 151 330 (BST.N 147 709 (BST.N 145 92 (BST.N 143 101 BST.L BST.L) BST.L) (BST.N 149 611 BST.L BST.L)) (BST.N 155 276 (BST.N 153 476 BST.L BST.L) (BST.N 157 52 BST.L BST.L)))))) (BST.N 241 90 (BST.N 201 599 (BST.N 179 370 (BST.N 169 223 (BST.N 165 729 (BST.N 163 499 (BST.N 161 397 BST.L BST.L) BST.L) (BST.N 167 670 BST.L BST.L)) (BST.N 175 68 (BST.N 173 486 (BST.N 171 426 BST.L BST.L) BST.L) (BST.N 177 603 BST.L BST.L))) (BST.N 189 258 (BST.N 185 455 (BST.N 183 434 (BST.N 181 593 BST.L BST.L) BST.L) (BST.N 187 483 BST.L BST.L)) (BST.N 197 36 (BST.N 195 362 (BST.N 191 725 BST.L BST.L) BST.L) (BST.N 199 357 BST.L BST.L)))) (BST.N 221 598 (BST.N 211 586 (BST.N 207 698 (BST.N 205 701 (BST.N 203 165 BST.L BST.L) BST.L) (BST.N 209 150 BST.L BST.L)) (BST.N 217 495 (BST.N 215 533 (BST.N 213 42 BST.L BST.L) BST.L) (BST.N 219 404 BST.L BST.L))) (BST.N 231 198 (BST.N 227 319 (BST.N 225 406 (BST.N 223 365 BST.L BST.L) BST.L) (BST.N 229 291 BST.L BST.L)) (BST.N 237 688 (BST.N 235 534 (BST.N 233 77 BST.L BST.L) BST.L) (BST.N 239 358 BST.L BST.L))))) (BST.N 291 297 (BST.N 269 647 (BST.N 251 651 (BST.N 247 265 (BST.N 245 689 (BST.N 243 113 BST.L BST.L) BST.L) (BST.N 249 353 BST.L BST.L)) (BST.N 265 67 (BST.N 255 546 (BST.N 253 496 BST.L BST.L) BST.L) (BST.N 267 386 BST.L BST.L))) (BST.N 279 656 (BST.N 275 38 (BST.N 273 536 (BST.N 271 613 BST.L BST.L) BST.L) (BST.N 277 339 BST.L BST.L)) (BST.N 285 200 (BST.N 283 91 (BST.N 281 123 BST.L BST.L) BST.L) (BST.N 287 289 BST.L BST.L)))) (BST.N 311 191 (BST.N 301 58 (BST.N 297 175 (BST.N 295 3 (BST.N 293 422 BST.L BST.L) BST.L) (BST.N 299 222 BST.L BST.L)) (BST.N 307 642 (BST.N 305 459 (BST.N 303 548 BST.L BST.L) BST.L) (BST.N 309 407 BST.L BST.L))) (BST.N 323 660 (BST.N 317 374 (BST.N 315 5 (BST.N 313 385 BST.L BST.L) BST.L) (BST.N 319 552 BST.L BST.L)) (BST.N 327 671 (BST.N 325 312 BST.L BST.L) (BST.N 329 646 BST.L BST.L))))))) (BST.N 505 512 (BST.N 421 454 (BST.N 373 237 (BST.N 351 707 (BST.N 341 492 (BST.N 337 199 (BST.N 335 336 (BST.N 333 213 BST.L BST.L) BST.L) (BST.N 339 373 BST.L BST.L)) (BST.N 347 565 (BST.N 345 466 (BST.N 343 675 BST.L BST.L) BST.L) (BST.N 349 214 BST.L BST.L))) (BST.N 363 376 (BST.N 359 421 (BST.N 357 271 (BST.N 355 140 BST.L BST.L) BST.L) (BST.N 361 47 BST.L BST.L)) (BST.N 369 94 (BST.N 367 184 (BST.N 365 257 BST.L BST.L) BST.L) (BST.N 371 696 BST.L BST.L)))) (BST.N 399 528 (BST.N 383 88 (BST.N 379 368 (BST.N 377 470 (BST.N 375 531 BST.L BST.L) BST.L) (BST.N 381 288 BST.L BST.L)) (BST.N 395 643 (BST.N 393 606 (BST.N 391 494 BST.L BST.L) BST.L) (BST.N 397 475 BST.L BST.L))) (BST.N 409 346 (BST.N 405 84 (BST.N 403 182 (BST.N 401 17 BST.L BST.L) BST.L) (BST.N 407 542 BST.L BST.L)) (BST.N 415 107 (BST.N 413 51 (BST.N 411 126 BST.L BST.L) BST.L) (BST.N 419 340 BST.L BST.L))))) (BST.N 465 513 (BST.N 441 120 (BST.N 431 218 (BST.N 427 161 (BST.N 425 332 (BST.N 423 307 BST.L BST.L) BST.L) (BST.N 429 562 BST.L BST.L)) (BST.N 437 322 (BST.N 435 655 (BST.N 433 170 BST.L BST.L) BST.L) (BST.N 439 371 BST.L BST.L))) (BST.N 455 573 (BST.N 447 127 (BST.N 445 452 (BST.N 443 545 BST.L BST.L) BST.L) (BST.N 453 118 BST.L BST.L)) (BST.N 461 186 (BST.N 459 30 (BST.N 457 691 BST.L BST.L) BST.L) (BST.N 463 561 BST.L BST.L)))) (BST.N 487 516 (BST.N 475 323 (BST.N 471 162 (BST.N 469 250 (BST.N 467 15 BST.L BST.L) BST.L) (BST.N 473 176 BST.L BST.L)) (BST.N 483 549 (BST.N 479 96 (BST.N 477 112 BST.L BST.L) BST.L) (BST.N 485 206 BST.L BST.L))) (BST.N 497 352 (BST.N 493 554 (BST.N 491 300 (BST.N 489 166 BST.L BST.L) BST.L) (BST.N 495 619 BST.L BST.L)) (BST.N 501 86 (BST.N 499 722 BST.L BST.L) (BST.N 503 119 BST.L BST.L)))))) (BST.N 631 664 (BST.N 585 544 (BST.N 559 100 (BST.N 549 479 (BST.N 511 497 (BST.N 509 254 (BST.N 507 436 BST.L BST.L) BST.L) (BST.N 547 627 BST.L BST.L)) (BST.N 555 431 (BST.N 553 648 (BST.N 551 569 BST.L BST.L) BST.L) (BST.N 557 290 BST.L BST.L))) (BST.N 571 682 (BST.N 567 314 (BST.N 565 551 (BST.N 563 85 BST.L BST.L) BST.L) (BST.N 569 665 BST.L BST.L)) (BST.N 581 83 (BST.N 575 693 (BST.N 573 537 BST.L BST.L) BST.L) (BST.N 583 564 BST.L BST.L)))) (BST.N 607 700 (BST.N 597 348 (BST.N 591 305 (BST.N 589 136 (BST.N 587 460 BST.L BST.L) BST.L) (BST.N 595 444 BST.L BST.L)) (BST.N 603 72 (BST.N 601 255 (BST.N 599 658 BST.L BST.L) BST.L) (BST.N 605 697 BST.L BST.L))) (BST.N 619 232 (BST.N 615 550 (BST.N 613 231 (BST.N 611 607 BST.L BST.L) BST.L) (BST.N 617 456 BST.L BST.L)) (BST.N 627 439 (BST.N 623 158 (BST.N 621 128 BST.L BST.L) BST.L) (BST.N 629 633 BST.L BST.L))))) (BST.N 685 731 (BST.N 663 418 (BST.N 651 238 (BST.N 637 447 (BST.N 635 35 (BST.N 633 581 BST.L BST.L) BST.L) (BST.N 639 193 BST.L BST.L)) (BST.N 659 535 (BST.N 655 156 (BST.N 653 390 BST.L BST.L) BST.L) (BST.N 661 590 BST.L BST.L))) (BST.N 675 381 (BST.N 669 429 (BST.N 667 453 (BST.N 665 678 BST.L BST.L) BST.L) (BST.N 671 510 BST.L BST.L)) (BST.N 681 37 (BST.N 679 60 (BST.N 677 543 BST.L BST.L) BST.L) (BST.N 683 192 BST.L BST.L)))) (BST.N 713 451 (BST.N 697 194 (BST.N 693 632 (BST.N 691 215 (BST.N 687 280 BST.L BST.L) BST.L) (BST.N 695 631 BST.L BST.L)) (BST.N 703 230 (BST.N 701 243 (BST.N 699 615 BST.L BST.L) BST.L) (BST.N 711 173 BST.L BST.L))) (BST.N 725 395 (BST.N 719 9 (BST.N 717 311 (BST.N 715 711 BST.L BST.L) BST.L) (BST.N 723 278 BST.L BST.L)) (BST.N 729 730 (BST.N 727 2 BST.L BST.L) (BST.N 731 45 BST.L BST.L)))))))) (BST.N 1383 614 (BST.N 969 347 (BST.N 855 508 (BST.N 805 629 (BST.N 757 226 (BST.N 745 264 (BST.N 741 592 (BST.N 739 71 (BST.N 735 53 BST.L BST.L) BST.L) (BST.N 743 526 BST.L BST.L)) (BST.N 751 507 (BST.N 749 715 (BST.N 747 411 BST.L BST.L) BST.L) (BST.N 755 63 BST.L BST.L))) (BST.N 767 263 (BST.N 763 70 (BST.N 761 610 (BST.N 759 224 BST.L BST.L) BST.L) (BST.N 765 225 BST.L BST.L)) (BST.N 797 502 (BST.N 795 583 (BST.N 793 221 BST.L BST.L) BST.L) (BST.N 799 210 BST.L BST.L)))) (BST.N 827 433 (BST.N 815 180 (BST.N 811 714 (BST.N 809 728 (BST.N 807 409 BST.L BST.L) BST.L) (BST.N 813 377 BST.L BST.L)) (BST.N 823 211 (BST.N 821 159 (BST.N 819 420 BST.L BST.L) BST.L) (BST.N 825 622 BST.L BST.L))) (BST.N 843 239 (BST.N 839 172 (BST.N 831 644 (BST.N 829 708 BST.L BST.L) BST.L) (BST.N 841 189 BST.L BST.L)) (BST.N 851 626 (BST.N 847 18 (BST.N 845 527 BST.L BST.L) BST.L) (BST.N 853 74 BST.L BST.L))))) (BST.N 917 520 (BST.N 879 721 (BST.N 869 474 (BST.N 861 616 (BST.N 859 160 (BST.N 857 25 BST.L BST.L) BST.L) (BST.N 863 279 BST.L BST.L)) (BST.N 875 458 (BST.N 873 680 (BST.N 871 732 BST.L BST.L) BST.L) (BST.N 877 445 BST.L BST.L))) (BST.N 891 349 (BST.N 887 641 (BST.N 885 188 (BST.N 883 634 BST.L BST.L) BST.L) (BST.N 889 108 BST.L BST.L)) (BST.N 911 585 (BST.N 895 363 (BST.N 893 443 BST.L BST.L) BST.L) (BST.N 915 720 BST.L BST.L)))) (BST.N 941 430 (BST.N 927 325 (BST.N 923 415 (BST.N 921 205 (BST.N 919 178 BST.L BST.L) BST.L) (BST.N 925 59 BST.L BST.L)) (BST.N 937 601 (BST.N 935 185 (BST.N 933 14 BST.L BST.L) BST.L) (BST.N 939 78 BST.L BST.L))) (BST.N 953 338 (BST.N 949 640 (BST.N 947 568 (BST.N 943 142 BST.L BST.L) BST.L) (BST.N 951 570 BST.L BST.L)) (BST.N 957 76 (BST.N 955 557 BST.L BST.L) (BST.N 959 515 BST.L BST.L)))))) (BST.N 1215 594 (BST.N 1017 137 (BST.N 991 394 (BST.N 981 663 (BST.N 975 518 (BST.N 973 560 (BST.N 971 337 BST.L BST.L) BST.L) (BST.N 979 403 BST.L BST.L)) (BST.N 987 21 (BST.N 985 167 (BST.N 983 683 BST.L BST.L) BST.L) (BST.N 989 674 BST.L BST.L))) (BST.N 1005 306 (BST.N 1001 398 (BST.N 999 345 (BST.N 997 503 BST.L BST.L) BST.L) (BST.N 1003 676 BST.L BST.L)) (BST.N 1013 11 (BST.N 1011 668 (BST.N 1007 354 BST.L BST.L) BST.L) (BST.N 1015 716 BST.L BST.L)))) (BST.N 1189 355 (BST.N 1173 331 (BST.N 1023 56 (BST.N 1021 251 (BST.N 1019 22 BST.L BST.L) BST.L) (BST.N 1171 240 BST.L BST.L)) (BST.N 1181 27 (BST.N 1179 553 (BST.N 1175 469 BST.L BST.L) BST.L) (BST.N 1183 428 BST.L BST.L))) (BST.N 1203 578 (BST.N 1197 144 (BST.N 1195 724 (BST.N 1191 464 BST.L BST.L) BST.L) (BST.N 1199 298 BST.L BST.L)) (BST.N 1211 116 (BST.N 1207 650 (BST.N 1205 360 BST.L BST.L) BST.L) (BST.N 1213 281 BST.L BST.L))))) (BST.N 1279 448 (BST.N 1253 190 (BST.N 1237 727 (BST.N 1231 667 (BST.N 1229 485 (BST.N 1227 69 BST.L BST.L) BST.L) (BST.N 1235 262 BST.L BST.L)) (BST.N 1245 706 (BST.N 1243 541 (BST.N 1239 480 BST.L BST.L) BST.L) (BST.N 1247 525 BST.L BST.L))) (BST.N 1267 102 (BST.N 1261 66 (BST.N 1259 477 (BST.N 1255 559 BST.L BST.L) BST.L) (BST.N 1263 164 BST.L BST.L)) (BST.N 1275 270 (BST.N 1271 55 (BST.N 1269 577 BST.L BST.L) BST.L) (BST.N 1277 419 BST.L BST.L)))) (BST.N 1355 141 (BST.N 1333 333 (BST.N 1327 556 (BST.N 1325 649 (BST.N 1323 75 BST.L BST.L) BST.L) (BST.N 1331 145 BST.L BST.L)) (BST.N 1341 382 (BST.N 1339 208 (BST.N 1335 31 BST.L BST.L) BST.L) (BST.N 1343 13 BST.L BST.L))) (BST.N 1367 80 (BST.N 1363 115 (BST.N 1359 149 (BST.N 1357 266 BST.L BST.L) BST.L) (BST.N 1365 286 BST.L BST.L)) (BST.N 1373 413 (BST.N 1371 733 BST.L BST.L) (BST.N 1375 6 BST.L BST.L))))))) (BST.N 1853 104 (BST.N 1533 44 (BST.N 1463 153 (BST.N 1431 509 (BST.N 1397 608 (BST.N 1391 320 (BST.N 1389 366 (BST.N 1387 327 BST.L BST.L) BST.L) (BST.N 1395 183 BST.L BST.L)) (BST.N 1405 623 (BST.N 1403 401 (BST.N 1399 575 BST.L BST.L) BST.L) (BST.N 1407 39 BST.L BST.L))) (BST.N 1451 248 (BST.N 1439 580 (BST.N 1437 284 (BST.N 1435 268 BST.L BST.L) BST.L) (BST.N 1447 209 BST.L BST.L)) (BST.N 1459 461 (BST.N 1455 484 (BST.N 1453 673 BST.L BST.L) BST.L) (BST.N 1461 132 BST.L BST.L)))) (BST.N 1501 272 (BST.N 1487 328 (BST.N 1471 488 (BST.N 1469 41 (BST.N 1467 450 BST.L BST.L) BST.L) (BST.N 1485 389 BST.L BST.L)) (BST.N 1495 384 (BST.N 1493 713 (BST.N 1491 317 BST.L BST.L) BST.L) (BST.N 1499 124 BST.L BST.L))) (BST.N 1519 659 (BST.N 1515 219 (BST.N 1511 487 (BST.N 1503 168 BST.L BST.L) BST.L) (BST.N 1517 64 BST.L BST.L)) (BST.N 1527 511 (BST.N 1525 468 (BST.N 1523 695 BST.L BST.L) BST.L) (BST.N 1531 681 BST.L BST.L))))) (BST.N 1723 201 (BST.N 1663 405 (BST.N 1647 364 (BST.N 1643 139 (BST.N 1639 396 (BST.N 1535 252 BST.L BST.L) BST.L) (BST.N 1645 572 BST.L BST.L)) (BST.N 1659 672 (BST.N 1655 61 (BST.N 1653 233 BST.L BST.L) BST.L) (BST.N 1661 388 BST.L BST.L))) (BST.N 1707 121 (BST.N 1695 177 (BST.N 1693 717 (BST.N 1691 93 BST.L BST.L) BST.L) (BST.N 1703 690 BST.L BST.L)) (BST.N 1717 87 (BST.N 1711 54 (BST.N 1709 111 BST.L BST.L) BST.L) (BST.N 1719 692 BST.L BST.L)))) (BST.N 1771 684 (BST.N 1751 635 (BST.N 1743 152 (BST.N 1727 308 (BST.N 1725 283 BST.L BST.L) BST.L) (BST.N 1749 712 BST.L BST.L)) (BST.N 1759 617 (BST.N 1757 463 (BST.N 1755 216 BST.L BST.L) BST.L) (BST.N 1767 227 BST.L BST.L))) (BST.N 1787 446 (BST.N 1781 472 (BST.N 1775 23 (BST.N 1773 267 BST.L BST.L) BST.L) (BST.N 1783 129 BST.L BST.L)) (BST.N 1791 341 (BST.N 1789 103 BST.L BST.L) (BST.N 1851 625 BST.L BST.L)))))) (BST.N 2735 504 (BST.N 1973 234 (BST.N 1903 618 (BST.N 1883 517 (BST.N 1877 174 (BST.N 1871 679 (BST.N 1855 169 BST.L BST.L) BST.L) (BST.N 1879 369 BST.L BST.L)) (BST.N 1899 462 (BST.N 1887 12 (BST.N 1885 202 BST.L BST.L) BST.L) (BST.N 1901 478 BST.L BST.L))) (BST.N 1919 110 (BST.N 1915 471 (BST.N 1911 621 (BST.N 1909 425 BST.L BST.L) BST.L) (BST.N 1917 597 BST.L BST.L)) (BST.N 1965 519 (BST.N 1963 361 (BST.N 1951 380 BST.L BST.L) BST.L) (BST.N 1967 654 BST.L BST.L)))) (BST.N 2027 402 (BST.N 2005 438 (BST.N 1981 356 (BST.N 1979 26 (BST.N 1975 315 BST.L BST.L) BST.L) (BST.N 1983 135 BST.L BST.L)) (BST.N 2013 249 (BST.N 2011 703 (BST.N 2007 505 BST.L BST.L) BST.L) (BST.N 2015 417 BST.L BST.L))) (BST.N 2043 256 (BST.N 2037 4 (BST.N 2031 299 (BST.N 2029 529 BST.L BST.L) BST.L) (BST.N 2039 303 BST.L BST.L)) (BST.N 2047 203 (BST.N 2045 154 BST.L BST.L) (BST.N 2731 292 BST.L BST.L))))) (BST.N 3003 467 (BST.N 2811 605 (BST.N 2779 313 (BST.N 2751 584 (BST.N 2747 378 (BST.N 2743 19 BST.L BST.L) BST.L) (BST.N 2775 567 BST.L BST.L)) (BST.N 2799 217 (BST.N 2795 602 (BST.N 2783 241 BST.L BST.L) BST.L) (BST.N 2807 321 BST.L BST.L))) (BST.N 2935 666 (BST.N 2911 699 (BST.N 2907 379 (BST.N 2815 399 BST.L BST.L) BST.L) (BST.N 2927 652 BST.L BST.L)) (BST.N 2991 324 (BST.N 2943 558 (BST.N 2939 151 BST.L BST.L) BST.L) (BST.N 2999 95 BST.L BST.L)))) (BST.N 3551 62 (BST.N 3063 125 (BST.N 3039 427 (BST.N 3035 410 (BST.N 3007 247 BST.L BST.L) BST.L) (BST.N 3055 723 BST.L BST.L)) (BST.N 3511 574 (BST.N 3071 350 (BST.N 3067 595 BST.L BST.L) BST.L) (BST.N 3519 235 BST.L BST.L))) (BST.N 3839 301 (BST.N 3583 105 (BST.N 3575 316 (BST.N 3567 79 BST.L BST.L) BST.L) (BST.N 3823 524 BST.L BST.L)) (BST.N 4031 609 (BST.N 3967 624 BST.L BST.L) (BST.N 4095 7 BST.L BST.L)))))))))

def checkAllDiffs : Bool :=
  (List.range 15).all fun m =>
    (List.range 7).all fun i =>
      (List.range 7).all fun j =>
        if i == j then true
        else
          let d := (orbExp m j + 8191 - orbExp m i) % 8191
          (d != 0) && (lookupBST invTree (rho13 d) == (m * 7 + i) * 7 + j)

theorem h_pow2_check : checkPow2Tab = true := by decide
theorem h_orbit_chains_check : checkOrbitChains = true := by decide
theorem h_orbit_xors_check : checkOrbitXors = true := by decide
theorem h_all_diffs_check : checkAllDiffs = true := by decide

/- Part 2: Algebraic bridge from Nat bitvectors to any CharP 2 ring with root of f -/

def toAlg {K : Type*} [CommRing K] (β : K) : Nat → Nat → K
  | 0, _ => 0
  | k + 1, a => (if a % 2 = 1 then (1 : K) else 0) + β * toAlg β k (a / 2)

lemma toAlg_zero {K : Type*} [CommRing K] (β : K) (k : Nat) : toAlg β k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toAlg, ih]

lemma toAlg_one {K : Type*} [CommRing K] (β : K) : toAlg β 13 1 = 1 := by
  simp [toAlg]

lemma toAlg_two {K : Type*} [CommRing K] (β : K) : toAlg β 13 2 = β := by
  simp [toAlg]

lemma toAlg_5633 {K : Type*} [CommRing K] (β : K) :
    toAlg β 13 5633 = 1 + β ^ 9 + β ^ 10 + β ^ 12 := by
  simp [toAlg]
  ring

lemma toAlg_xor13Aux {K : Type*} [CommRing K] [CharP K 2] (β : K) :
    ∀ k a b : Nat, toAlg β k (xor13Aux k a b) = toAlg β k a + toAlg β k b := by
  intro k
  induction k with
  | zero => intro a b; simp [toAlg]
  | succ k ih =>
    intro a b
    simp only [xor13Aux, toAlg]
    have hmod : ((a % 2 + b % 2) % 2 + 2 * xor13Aux k (a / 2) (b / 2)) % 2 = (a % 2 + b % 2) % 2 := by omega
    have hdiv : ((a % 2 + b % 2) % 2 + 2 * xor13Aux k (a / 2) (b / 2)) / 2 = xor13Aux k (a / 2) (b / 2) := by omega
    simp only [hmod, hdiv]
    rw [ih (a / 2) (b / 2)]
    have hbit : (if (a % 2 + b % 2) % 2 = 1 then (1 : K) else 0) =
        (if a % 2 = 1 then (1 : K) else 0) + (if b % 2 = 1 then (1 : K) else 0) := by
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, CharTwo.add_self_eq_zero]
    rw [hbit]
    ring

lemma toAlg_xor13 {K : Type*} [CommRing K] [CharP K 2] (β : K) (a b : Nat) :
    toAlg β 13 (xor13 a b) = toAlg β 13 a + toAlg β 13 b :=
  toAlg_xor13Aux β 13 a b

lemma xor13Aux_lt : ∀ k a b : Nat, xor13Aux k a b < 2 ^ k := by
  intro k
  induction k with
  | zero => intro a b; simp [xor13Aux]
  | succ k ih =>
    intro a b
    simp only [xor13Aux]
    have h := ih (a / 2) (b / 2)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma xor13_lt (a b : Nat) : xor13 a b < 8192 := xor13Aux_lt 13 a b

lemma xmul_lt {a : Nat} (ha : a < 8192) : xmul a < 8192 := by
  unfold xmul
  split_ifs with h
  · exact xor13_lt _ _
  · omega

lemma toAlg_eq_of_lt {K : Type*} [CommRing K] (β : K) :
    ∀ k a : Nat, a < 2 ^ k → toAlg β (k + 1) a = toAlg β k a := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp [toAlg]
  | succ k ih =>
    intro a ha
    change (if a % 2 = 1 then (1 : K) else 0) + β * toAlg β (k + 1) (a / 2) =
      (if a % 2 = 1 then (1 : K) else 0) + β * toAlg β k (a / 2)
    have hdiv : a / 2 < 2 ^ k := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [ih (a / 2) hdiv]

lemma toAlg_add_pow2 {K : Type*} [CommRing K] (β : K) :
    ∀ k a : Nat, a < 2 ^ k → toAlg β (k + 1) (a + 2 ^ k) = toAlg β k a + β ^ k := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp [toAlg]
  | succ k ih =>
    intro a ha
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hmod : (a + 2 ^ (k + 1)) % 2 = a % 2 := by omega
    have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by omega
    have ha' : a / 2 < 2 ^ k := by omega
    change (if (a + 2 ^ (k + 1)) % 2 = 1 then (1 : K) else 0) + β * toAlg β (k + 1) ((a + 2 ^ (k + 1)) / 2) =
      ((if a % 2 = 1 then (1 : K) else 0) + β * toAlg β k (a / 2)) + β ^ (k + 1)
    simp only [hmod, hdiv]
    rw [ih (a / 2) ha']
    ring

lemma toAlg_two_mul {K : Type*} [CommRing K] (β : K) (k a : Nat) :
    toAlg β (k + 1) (a * 2) = β * toAlg β k a := by
  change (if (a * 2) % 2 = 1 then (1 : K) else 0) + β * toAlg β k ((a * 2) / 2) = β * toAlg β k a
  have hmod : (a * 2) % 2 = 0 := by omega
  have hdiv : (a * 2) / 2 = a := by omega
  simp [hmod, hdiv]

lemma toAlg_xmul {K : Type*} [CommRing K] [CharP K 2] (β : K)
    (hβ : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0) {a : Nat} (ha : a < 8192) :
    toAlg β 13 (xmul a) = β * toAlg β 13 a := by
  unfold xmul
  split_ifs with h
  · rw [toAlg_xor13, toAlg_two_mul, toAlg_5633]
    have ha12 : a - 4096 < 2 ^ 12 := by omega
    have hsplit : toAlg β 13 a = toAlg β 12 (a - 4096) + β ^ 12 := by
      have heq : a = (a - 4096) + 2 ^ 12 := by omega
      conv_lhs => rw [heq]
      exact toAlg_add_pow2 β 12 (a - 4096) ha12
    rw [hsplit]
    have h13 : β ^ 13 = 1 + β ^ 9 + β ^ 10 + β ^ 12 := by
      have h2 : β ^ 13 + β ^ 13 = 0 := CharTwo.add_self_eq_zero (β ^ 13)
      linear_combination h2 - hβ
    rw [mul_add, ← pow_succ', h13]
  · rw [toAlg_two_mul, toAlg_eq_of_lt β 12 a (by omega)]

lemma toAlg_mul13Aux {K : Type*} [CommRing K] [CharP K 2] (β : K)
    (hβ : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0) :
    ∀ k a b acc : Nat, b < 8192 →
      toAlg β 13 (mul13Aux k a b acc) = toAlg β 13 acc + toAlg β k a * toAlg β 13 b := by
  intro k
  induction k with
  | zero =>
    intro a b acc _
    change toAlg β 13 acc = toAlg β 13 acc + 0 * toAlg β 13 b
    ring
  | succ k ih =>
    intro a b acc hb
    change toAlg β 13 (mul13Aux k (a / 2) (xmul b) (if a % 2 = 1 then xor13 acc b else acc)) =
      toAlg β 13 acc + ((if a % 2 = 1 then (1 : K) else 0) + β * toAlg β k (a / 2)) * toAlg β 13 b
    rw [ih (a / 2) (xmul b) _ (xmul_lt hb), toAlg_xmul β hβ hb]
    split_ifs with ha
    · rw [toAlg_xor13]; ring
    · ring

lemma toAlg_mul13 {K : Type*} [CommRing K] [CharP K 2] (β : K)
    (hβ : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0) (a b : Nat) (hb : b < 8192) :
    toAlg β 13 (mul13 a b) = toAlg β 13 a * toAlg β 13 b := by
  unfold mul13
  rw [toAlg_mul13Aux β hβ 13 a b 0 hb, toAlg_zero, zero_add]

lemma pow2Tab_lt (k : Nat) (hk : k < 13) : pow2Tab k < 8192 := by
  have h1 : (List.range 13).all (fun k => pow2Tab k < 8192) = true := by
    have := h_pow2_check
    simp only [checkPow2Tab, Bool.and_eq_true] at this
    exact this.1.1
  rw [List.all_eq_true] at h1
  have := h1 k (List.mem_range.mpr hk)
  simpa using this

lemma pow2Tab_sq (k : Nat) (hk : k < 12) :
    mul13 (pow2Tab k) (pow2Tab k) = pow2Tab (k + 1) := by
  have h1 : (List.range 12).all (fun k => mul13 (pow2Tab k) (pow2Tab k) == pow2Tab (k + 1)) = true := by
    have := h_pow2_check
    simp only [checkPow2Tab, Bool.and_eq_true] at this
    exact this.1.2
  rw [List.all_eq_true] at h1
  have := h1 k (List.mem_range.mpr hk)
  simpa using this

lemma toAlg_pow2Tab {K : Type*} [CommRing K] [CharP K 2] (β : K)
    (hβ : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0) :
    ∀ k : Nat, k < 13 → toAlg β 13 (pow2Tab k) = β ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [pow2Tab, toAlg_two]
  | succ k ih =>
    intro hk
    rw [← pow2Tab_sq k (by omega), toAlg_mul13 β hβ _ _ (pow2Tab_lt k (by omega)),
      ih (by omega), ← pow_add]
    congr 1
    ring

lemma root_pow_8192 {K : Type*} [CommRing K] [CharP K 2] (β : K)
    (hβ : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0) :
    β ^ 8192 = β := by
  have h12 : mul13 (pow2Tab 12) (pow2Tab 12) = 2 := by
    have := h_pow2_check
    simp only [checkPow2Tab, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have hmul := congrArg (toAlg β 13) h12
  rw [toAlg_mul13 β hβ _ _ (pow2Tab_lt 12 (by omega)), toAlg_pow2Tab β hβ 12 (by omega),
    toAlg_two, ← pow_add] at hmul
  exact hmul

lemma toAlg_checkChain {K : Type*} [CommRing K] [CharP K 2] (β : K)
    (hβ : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0) :
    ∀ (cs : List (Nat × Nat)) (cur : Nat), checkChain cur cs = true →
      toAlg β 13 cur * β ^ (sumPow2 cs) = toAlg β 13 (lastVal cur cs) := by
  intro cs
  induction cs with
  | nil =>
    intro cur _
    simp [sumPow2, lastVal]
  | cons hd rest ih =>
    intro cur h
    rcases hd with ⟨k, nxt⟩
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hk, _⟩, hmul⟩, hrest⟩
    simp only [sumPow2, lastVal, pow_add]
    rw [← mul_assoc, ← toAlg_pow2Tab β hβ k hk,
      ← toAlg_mul13 β hβ cur (pow2Tab k) (pow2Tab_lt k hk), hmul]
    exact ih nxt hrest

/- Part 3: Irreducibility of fPoly and rho13 Frobenius invariance -/

noncomputable def fPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 13 + Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + 1

lemma fPoly_natDegree : fPoly.natDegree = 13 := by
  unfold fPoly
  have h1 : (Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + (1 : Polynomial (ZMod 2))).natDegree <
      (Polynomial.X ^ 13 : Polynomial (ZMod 2)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hle1 : (Polynomial.X ^ 9 + (1 : Polynomial (ZMod 2))).natDegree ≤ 9 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    have hle2 : (Polynomial.X ^ 10 + (Polynomial.X ^ 9 + (1 : Polynomial (ZMod 2)))).natDegree ≤ 10 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by omega))
    have hle3 : (Polynomial.X ^ 12 + (Polynomial.X ^ 10 + (Polynomial.X ^ 9 + (1 : Polynomial (ZMod 2))))).natDegree ≤ 12 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by omega))
    have heq : Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + (1 : Polynomial (ZMod 2)) =
        Polynomial.X ^ 12 + (Polynomial.X ^ 10 + (Polynomial.X ^ 9 + 1)) := by ring
    rw [heq]
    omega
  have heq : Polynomial.X ^ 13 + Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + (1 : Polynomial (ZMod 2)) =
      Polynomial.X ^ 13 + (Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 9 + 1) := by ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

lemma fPoly_ne_zero : fPoly ≠ 0 := by
  intro h
  have := fPoly_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  omega

lemma prime_8191 : Nat.Prime 8191 := by norm_num

lemma two_ne_zero_8191 : (2 : ZMod 8191) ≠ 0 := by decide

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma fPoly_irreducible : Irreducible fPoly := by
  have hf_nu : ¬ IsUnit fPoly := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [fPoly_natDegree] at h0
    omega
  refine ⟨hf_nu, ?_⟩
  intro g h hgh
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hgn, hhn⟩
  have hg0 : g ≠ 0 := fun h0 => fPoly_ne_zero (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 => fPoly_ne_zero (by rw [hgh, h0, mul_zero])
  have hdeg : g.natDegree + h.natDegree = 13 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, fPoly_natDegree]
  have hgd : 1 ≤ g.natDegree := by
    by_contra hlt
    have h0 : g.natDegree = 0 := by omega
    exact hgn (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
  have hhd : 1 ≤ h.natDegree := by
    by_contra hlt
    have h0 : h.natDegree = 0 := by omega
    exact hhn (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hh0, h0]; rfl))
  have hex_fac : ∃ p : Polynomial (ZMod 2), p ∣ fPoly ∧ ¬ IsUnit p ∧ 1 ≤ p.natDegree ∧ p.natDegree ≤ 6 := by
    rcases le_or_gt g.natDegree 6 with hle | hgt
    · exact ⟨g, ⟨h, hgh⟩, hgn, hgd, hle⟩
    · exact ⟨h, ⟨g, by rw [hgh, mul_comm]⟩, hhn, hhd, by omega⟩
  obtain ⟨p, hp_dvd, hp_nu, hp_ge1, hp_le6⟩ := hex_fac
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp_ge1; omega
  obtain ⟨q, hq_irr, hq_dvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hp_nu hp0
  have hq_dvd_f : q ∣ fPoly := dvd_trans hq_dvd_p hp_dvd
  have hq0 : q ≠ 0 := hq_irr.ne_zero
  have hq_ge1 : 1 ≤ q.natDegree := by
    by_contra hlt
    have h0 : q.natDegree = 0 := by omega
    exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hq0, h0]; rfl))
  have hq_le6 : q.natDegree ≤ 6 := le_trans (Polynomial.natDegree_le_of_dvd hq_dvd_p hp0) hp_le6
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let K := AdjoinRoot q
  let pb := AdjoinRoot.powerBasis hq0
  have hK_char2 : CharP K 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  let β : K := AdjoinRoot.root q
  have hβ_q : Polynomial.aeval β q = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hβ_f : Polynomial.aeval β fPoly = 0 := by
    obtain ⟨c, hc⟩ := hq_dvd_f
    rw [hc, map_mul, hβ_q, zero_mul]
  have hβ_eq : β ^ 13 + β ^ 12 + β ^ 10 + β ^ 9 + 1 = 0 := by
    simpa [fPoly] using hβ_f
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ_eq
    simp at hβ_eq
  have hβ1 : β ≠ 1 := by
    intro h1
    rw [h1] at hβ_eq
    simp only [one_pow] at hβ_eq
    have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have hzero : (1 : K) = 0 := by
      have : ((1 : K) + 1) + ((1 : K) + 1) + 1 = 0 := by linear_combination hβ_eq
      rw [h2, zero_add, zero_add] at this
      exact this
    exact one_ne_zero hzero
  have hβ_8192 : β ^ 8192 = β := root_pow_8192 β hβ_eq
  have hβ_8191 : β ^ 8191 = 1 := by
    have hmul : β ^ 8191 * β = 1 * β := by
      rw [one_mul, ← pow_succ]
      exact hβ_8192
    exact mul_right_cancel₀ hβ0 hmul
  let equivK : K ≃ₗ[ZMod 2] (Fin q.natDegree → ZMod 2) :=
    (pb.basis.equivFun).trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (finCongr (by simp [pb])))
  let : Fintype K := Fintype.ofEquiv (Fin q.natDegree → ZMod 2) equivK.symm.toEquiv
  have hK_card : Fintype.card K = 2 ^ q.natDegree := by
    rw [Fintype.card_congr equivK.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hβ_card : β ^ (2 ^ q.natDegree - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one β hβ0
    rwa [hK_card] at h
  let u : Kˣ := Units.mk0 β hβ0
  have hu_8191 : u ^ 8191 = 1 := by
    apply Units.ext; simpa [u] using hβ_8191
  have hu_card : u ^ (2 ^ q.natDegree - 1) = 1 := by
    apply Units.ext; simpa [u] using hβ_card
  have hu_ne1 : u ≠ 1 := by
    intro h1
    exact hβ1 (congrArg Units.val h1)
  have hord_dvd1 : orderOf u ∣ 8191 := orderOf_dvd_of_pow_eq_one hu_8191
  have hord_dvd2 : orderOf u ∣ 2 ^ q.natDegree - 1 := orderOf_dvd_of_pow_eq_one hu_card
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu_ne1 (orderOf_eq_one_iff.mp h1)
  have hord_eq : orderOf u = 8191 := (prime_8191.eq_one_or_self_of_dvd _ hord_dvd1).resolve_left hord_ne1
  rw [hord_eq] at hord_dvd2
  have hpos : 0 < 2 ^ q.natDegree - 1 := by
    have h2 : 2 ^ 1 ≤ 2 ^ q.natDegree := Nat.pow_le_pow_right (by omega) hq_ge1
    omega
  have hle63 : 2 ^ q.natDegree - 1 ≤ 63 := by
    have h2 : 2 ^ q.natDegree ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hq_le6
    omega
  have hge := Nat.le_of_dvd hpos hord_dvd2
  omega

lemma rho13Aux_spec :
    ∀ k cur best : Nat, cur < 8191 →
      rho13Aux k cur best ≤ best ∧
      (∀ t < k, rho13Aux k cur best ≤ (cur * 2 ^ t) % 8191) ∧
      (rho13Aux k cur best = best ∨ ∃ t < k, rho13Aux k cur best = (cur * 2 ^ t) % 8191) := by
  intro k
  induction k with
  | zero =>
    intro cur best _
    refine ⟨le_rfl, fun t ht => absurd ht (Nat.not_lt_zero t), Or.inl rfl⟩
  | succ k ih =>
    intro cur best hcur
    let best' := if cur < best then cur else best
    let nxt := if 8191 ≤ cur * 2 then cur * 2 - 8191 else cur * 2
    have hnxt_eq : nxt = (cur * 2) % 8191 := by
      dsimp only [nxt]
      split_ifs with h
      · have hlt : cur * 2 - 8191 < 8191 := by omega
        have heq : cur * 2 = 8191 + (cur * 2 - 8191) := by omega
        conv_rhs => rw [heq, Nat.add_mod_left]
        exact (Nat.mod_eq_of_lt hlt).symm
      · exact (Nat.mod_eq_of_lt (by omega)).symm
    have hnxt_lt : nxt < 8191 := by rw [hnxt_eq]; exact Nat.mod_lt _ (by omega)
    have hnxt_pow : ∀ t : Nat, (nxt * 2 ^ t) % 8191 = (cur * 2 ^ (t + 1)) % 8191 := by
      intro t
      rw [hnxt_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      rw [pow_succ']
      ring
    obtain ⟨h1, h2, h3⟩ := ih nxt best' hnxt_lt
    show rho13Aux k nxt best' ≤ best ∧
      (∀ t < k + 1, rho13Aux k nxt best' ≤ (cur * 2 ^ t) % 8191) ∧
      (rho13Aux k nxt best' = best ∨ ∃ t < k + 1, rho13Aux k nxt best' = (cur * 2 ^ t) % 8191)
    have hbest'_le_best : best' ≤ best := by dsimp only [best']; split_ifs <;> omega
    have hbest'_le_cur : best' ≤ cur := by dsimp only [best']; split_ifs <;> omega
    refine ⟨le_trans h1 hbest'_le_best, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        rw [pow_zero, mul_one, Nat.mod_eq_of_lt hcur]
        exact le_trans h1 hbest'_le_cur
      | succ t =>
        rw [← hnxt_pow t]
        exact h2 t (by omega)
    · rcases h3 with h3 | ⟨t, ht, h3⟩
      · by_cases hlt : cur < best
        · have hb : best' = cur := by simp [best', hlt]
          rw [hb] at h3 ⊢
          right
          refine ⟨0, by omega, ?_⟩
          rw [pow_zero, mul_one, Nat.mod_eq_of_lt hcur]
          exact h3
        · have hb : best' = best := by simp [best', hlt]
          rw [hb] at h3 ⊢
          exact Or.inl h3
      · right
        refine ⟨t + 1, by omega, ?_⟩
        rw [← hnxt_pow t]
        exact h3

lemma rho13_spec (d : Nat) (hd : d < 8191) :
    (∀ t < 13, rho13 d ≤ (d * 2 ^ t) % 8191) ∧
    (∃ t < 13, rho13 d = (d * 2 ^ t) % 8191) := by
  obtain ⟨_, hle, hex⟩ := rho13Aux_spec 13 d d hd
  refine ⟨hle, ?_⟩
  rcases hex with h0 | ⟨t, ht, h0⟩
  · exact ⟨0, by omega, by rw [pow_zero, mul_one, Nat.mod_eq_of_lt hd]; exact h0⟩
  · exact ⟨t, ht, h0⟩

lemma rho13_mul2 (d : Nat) (hd : d < 8191) :
    rho13 ((2 * d) % 8191) = rho13 d := by
  let d' := (2 * d) % 8191
  have hd' : d' < 8191 := Nat.mod_lt _ (by omega)
  have hshift : ∀ t : Nat, (d' * 2 ^ t) % 8191 = (d * 2 ^ (t + 1)) % 8191 := by
    intro t
    dsimp only [d']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    rw [pow_succ']
    ring
  have h13 : (d * 2 ^ 13) % 8191 = (d * 2 ^ 0) % 8191 := by
    have h2 : 2 ^ 13 % 8191 = 1 := by decide
    rw [Nat.mul_mod, h2, mul_one, Nat.mod_mod, pow_zero, mul_one]
  obtain ⟨hle_d, t_d, ht_d, heq_d⟩ := rho13_spec d hd
  obtain ⟨hle_d', t_d', ht_d', heq_d'⟩ := rho13_spec d' hd'
  apply le_antisymm
  · rw [heq_d]
    cases t_d with
    | zero =>
      rw [← h13, ← hshift 12]
      exact hle_d' 12 (by omega)
    | succ s =>
      rw [← hshift s]
      exact hle_d' s (by omega)
  · rw [heq_d', hshift t_d']
    by_cases hlt : t_d' + 1 < 13
    · exact hle_d (t_d' + 1) hlt
    · have h12 : t_d' + 1 = 13 := by omega
      rw [h12, h13]
      exact hle_d 0 (by omega)

lemma rho13_mul_pow2 (r d : Nat) (hd : d < 8191) :
    rho13 ((2 ^ r * d) % 8191) = rho13 d := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul, Nat.mod_eq_of_lt hd]
  | succ r ih =>
    have hstep : (2 ^ (r + 1) * d) % 8191 = (2 * ((2 ^ r * d) % 8191)) % 8191 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod 2 (2 ^ r * d),
        Nat.mod_eq_of_lt (by omega : 2 < 8191)]
    rw [hstep, rho13_mul2 _ (Nat.mod_lt _ (by omega)), ih]

/- Part 4: Main theorem Audit.A2706.claim_1 -/

theorem solution : Audit.A2706.claim_1 := by
  have : Fact (Irreducible fPoly) := ⟨fPoly_irreducible⟩
  have : Fact (Nat.Prime 8191) := ⟨prime_8191⟩
  let E := AdjoinRoot fPoly
  have hE_char2 : CharP E 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  let pbE := AdjoinRoot.powerBasis fPoly_ne_zero
  have hE_finrank : Module.finrank (ZMod 2) E = 13 := by
    rw [pbE.finrank, AdjoinRoot.powerBasis_dim, fPoly_natDegree]
  let equivE : E ≃ₗ[ZMod 2] (Fin 13 → ZMod 2) :=
    (pbE.basis.equivFun).trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (finCongr (by rw [AdjoinRoot.powerBasis_dim, fPoly_natDegree])))
  let : Fintype E := Fintype.ofEquiv (Fin 13 → ZMod 2) equivE.symm.toEquiv
  have hE_card : Fintype.card E = 8192 := by
    rw [Fintype.card_congr equivE.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hE_fd : FiniteDimensional (ZMod 2) E := pbE.finite
  let α : E := AdjoinRoot.root fPoly
  have hα_f : Polynomial.aeval α fPoly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hα_eq : α ^ 13 + α ^ 12 + α ^ 10 + α ^ 9 + 1 = 0 := by
    simpa [fPoly] using hα_f
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0] at hα_eq; simp at hα_eq
  have hα1 : α ≠ 1 := by
    intro h1
    rw [h1] at hα_eq
    simp only [one_pow] at hα_eq
    have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have hzero : (1 : E) = 0 := by
      have : ((1 : E) + 1) + ((1 : E) + 1) + 1 = 0 := by linear_combination hα_eq
      rw [h2, zero_add, zero_add] at this
      exact this
    exact one_ne_zero hzero
  have hα_8192 : α ^ 8192 = α := root_pow_8192 α hα_eq
  have hα_8191 : α ^ 8191 = 1 := by
    have hmul : α ^ 8191 * α = 1 * α := by
      rw [one_mul, ← pow_succ]; exact hα_8192
    exact mul_right_cancel₀ hα0 hmul
  let uα : Eˣ := Units.mk0 α hα0
  have huα_8191 : uα ^ 8191 = 1 := by apply Units.ext; simpa [uα] using hα_8191
  have huα_ne1 : uα ≠ 1 := fun h1 => hα1 (congrArg Units.val h1)
  have hord_α : orderOf uα = 8191 := by
    have hdvd : orderOf uα ∣ 8191 := orderOf_dvd_of_pow_eq_one huα_8191
    have hne1 : orderOf uα ≠ 1 := fun h1 => huα_ne1 (orderOf_eq_one_iff.mp h1)
    exact (prime_8191.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  let expE : ZMod 8191 → E := fun u => α ^ u.val
  have expE_ne_zero : ∀ u : ZMod 8191, expE u ≠ 0 := fun u => pow_ne_zero _ hα0
  have expE_injective : Function.Injective expE := by
    intro a b hab
    have hu : uα ^ a.val = uα ^ b.val := by
      apply Units.ext; simpa [uα, expE] using hab
    have hmod := pow_eq_pow_iff_modEq.mp hu
    rw [hord_α] at hmod
    have hval : a.val % 8191 = b.val % 8191 := hmod
    rw [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at hval
    exact ZMod.val_injective 8191 hval
  have expE_surj : ∀ x : E, x ≠ 0 → ∃ u : ZMod 8191, expE u = x := by
    let φ : ZMod 8191 → Eˣ := fun u => Units.mk0 (expE u) (expE_ne_zero u)
    have hφ_inj : Function.Injective φ := fun a b h => expE_injective (congrArg Units.val h)
    have hcard : Fintype.card (ZMod 8191) = Fintype.card Eˣ := by
      rw [ZMod.card, Fintype.card_units, hE_card]
    have hφ_surj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩).2
    intro x hx
    obtain ⟨u, hu⟩ := hφ_surj (Units.mk0 x hx)
    exact ⟨u, congrArg Units.val hu⟩
  have expE_pow_mod : ∀ a : Nat, α ^ (a % 8191) = α ^ a :=
    Audit.A2706.pow_mod_of_pow_eq_one hα_8191
  have expE_add : ∀ u v : ZMod 8191, expE (u + v) = expE u * expE v := by
    intro u v
    dsimp only [expE]
    rw [ZMod.val_add, expE_pow_mod, pow_add]
  have expE_pow_two_pow : ∀ (r : Nat) (u : ZMod 8191),
      (expE u) ^ (2 ^ r) = expE ((2 : ZMod 8191) ^ r * u) := by
    intro r u
    dsimp only [expE]
    rw [← pow_mul, ← expE_pow_mod (u.val * 2 ^ r)]
    congr 1
    have h2r : ((2 : ZMod 8191) ^ r).val = 2 ^ r % 8191 := by
      rw [show ((2 : ZMod 8191) ^ r) = (((2 ^ r : Nat) : ZMod 8191)) by push_cast; rfl, ZMod.val_natCast]
    have h1 : (((2 : ZMod 8191) ^ r * u).val) = ((2 ^ r % 8191) * u.val) % 8191 := by
      rw [ZMod.val_mul, h2r]
    rw [h1, Nat.mul_mod, Nat.mod_eq_of_lt (ZMod.val_lt u), Nat.mul_comm]
  have h_orb_spec : ∀ m : Fin 15,
      (∀ i : Fin 7, orbExp m.val i.val < 8191) ∧
      expE (orbExp m.val 0 : ZMod 8191) + expE (orbExp m.val 1 : ZMod 8191) = expE (orbExp m.val 2 : ZMod 8191) ∧
      expE (orbExp m.val 0 : ZMod 8191) + expE (orbExp m.val 3 : ZMod 8191) = expE (orbExp m.val 4 : ZMod 8191) ∧
      expE (orbExp m.val 1 : ZMod 8191) + expE (orbExp m.val 3 : ZMod 8191) = expE (orbExp m.val 5 : ZMod 8191) ∧
      expE (orbExp m.val 2 : ZMod 8191) + expE (orbExp m.val 3 : ZMod 8191) = expE (orbExp m.val 6 : ZMod 8191) := by
    intro m
    have hc_all := h_orbit_chains_check
    unfold checkOrbitChains at hc_all
    rw [List.all_eq_true] at hc_all
    have hi_all := hc_all m.val (List.mem_range.mpr m.isLt)
    rw [List.all_eq_true] at hi_all
    have hx_all := h_orbit_xors_check
    unfold checkOrbitXors at hx_all
    rw [List.all_eq_true] at hx_all
    have hxm := hx_all m.val (List.mem_range.mpr m.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hxm
    rcases hxm with ⟨⟨⟨hx01, hx03⟩, hx13⟩, hx23⟩
    have hvec : ∀ i : Nat, i < 7 →
        orbExp m.val i < 8191 ∧
        expE (orbExp m.val i : ZMod 8191) = toAlg α 13 (lastVal 1 (orbChain m.val i)) := by
      intro i hi
      have hci := hi_all i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hci
      rcases hci with ⟨⟨hlt, hch⟩, hsum⟩
      refine ⟨hlt, ?_⟩
      have h1 := toAlg_checkChain α hα_eq (orbChain m.val i) 1 hch
      rw [toAlg_one, one_mul, hsum] at h1
      dsimp only [expE]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact h1
    refine ⟨fun i => (hvec i.val i.isLt).1, ?_, ?_, ?_, ?_⟩
    · rw [(hvec 0 (by omega)).2, (hvec 1 (by omega)).2, (hvec 2 (by omega)).2, ← toAlg_xor13, hx01]
    · rw [(hvec 0 (by omega)).2, (hvec 3 (by omega)).2, (hvec 4 (by omega)).2, ← toAlg_xor13, hx03]
    · rw [(hvec 1 (by omega)).2, (hvec 3 (by omega)).2, (hvec 5 (by omega)).2, ← toAlg_xor13, hx13]
    · rw [(hvec 2 (by omega)).2, (hvec 3 (by omega)).2, (hvec 6 (by omega)).2, ← toAlg_xor13, hx23]
  let Xrep : Fin 15 → Submodule (ZMod 2) E := fun m =>
    Submodule.span (ZMod 2)
      {expE (orbExp m.val 0 : ZMod 8191), expE (orbExp m.val 1 : ZMod 8191), expE (orbExp m.val 3 : ZMod 8191)}
  have hXrep_eval : ∀ (m : Fin 15) (c : Fin 3 → ZMod 2),
      c ≠ 0 → ∃ i : Fin 7,
        c 0 • expE (orbExp m.val 0 : ZMod 8191) +
        c 1 • expE (orbExp m.val 1 : ZMod 8191) +
        c 2 • expE (orbExp m.val 3 : ZMod 8191) = expE (orbExp m.val i.val : ZMod 8191) := by
    intro m c hc
    obtain ⟨_, h01, h03, h13, h23⟩ := h_orb_spec m
    rcases zmod2_cases (c 0) with h0 | h0 <;> rcases zmod2_cases (c 1) with h1 | h1 <;> rcases zmod2_cases (c 2) with h2 | h2
    · exfalso; apply hc; ext j; fin_cases j <;> simp [h0, h1, h2]
    · exact ⟨⟨3, by omega⟩, by simp [h0, h1, h2]⟩
    · exact ⟨⟨1, by omega⟩, by simp [h0, h1, h2]⟩
    · exact ⟨⟨5, by omega⟩, by simp [h0, h1, h2, h13]⟩
    · exact ⟨⟨0, by omega⟩, by simp [h0, h1, h2]⟩
    · exact ⟨⟨4, by omega⟩, by simp [h0, h1, h2, h03]⟩
    · exact ⟨⟨2, by omega⟩, by simp [h0, h1, h2, h01]⟩
    · exact ⟨⟨6, by omega⟩, by simp [h0, h1, h2, h01, h23]⟩
  have mem_Xrep_iff : ∀ (m : Fin 15) (x : E), x ≠ 0 →
      (x ∈ Xrep m ↔ ∃ i : Fin 7, x = expE (orbExp m.val i.val : ZMod 8191)) := by
    intro m x hx
    obtain ⟨_, h01, h03, h13, h23⟩ := h_orb_spec m
    let v0 := expE (orbExp m.val 0 : ZMod 8191)
    let v1 := expE (orbExp m.val 1 : ZMod 8191)
    let v3 := expE (orbExp m.val 3 : ZMod 8191)
    have hv0 : v0 ∈ Xrep m := Submodule.subset_span (by simp [v0])
    have hv1 : v1 ∈ Xrep m := Submodule.subset_span (by simp [v1])
    have hv3 : v3 ∈ Xrep m := Submodule.subset_span (by simp [v3])
    constructor
    · intro hxmem
      have hspan : Xrep m = Submodule.span (ZMod 2) (Set.range (![v0, v1, v3])) := by
        dsimp only [Xrep]
        congr 1
        ext y
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨j, rfl⟩
          fin_cases j <;> simp [v0, v1, v3]
      rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hxmem
      obtain ⟨c, hc⟩ := hxmem
      have hsum : ∑ j : Fin 3, c j • (![v0, v1, v3] j) =
          c 0 • v0 + c 1 • v1 + c 2 • v3 := by
        simp [Fin.sum_univ_three]
      rw [hsum] at hc
      have hcne : c ≠ 0 := by
        intro hc0; rw [hc0] at hc; simp at hc; exact hx hc.symm
      obtain ⟨i, hi⟩ := hXrep_eval m c hcne
      exact ⟨i, hc.symm.trans hi⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact hv0
      · exact hv1
      · rw [← h01]; exact Submodule.add_mem _ hv0 hv1
      · exact hv3
      · rw [← h03]; exact Submodule.add_mem _ hv0 hv3
      · rw [← h13]; exact Submodule.add_mem _ hv1 hv3
      · rw [← h23, ← h01]; exact Submodule.add_mem _ (Submodule.add_mem _ hv0 hv1) hv3
  have finrank_Xrep : ∀ m : Fin 15, Module.finrank (ZMod 2) (Xrep m) = 3 := by
    intro m
    let v0 := expE (orbExp m.val 0 : ZMod 8191)
    let v1 := expE (orbExp m.val 1 : ZMod 8191)
    let v3 := expE (orbExp m.val 3 : ZMod 8191)
    let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] E :=
      { toFun := fun c => c 0 • v0 + c 1 • v1 + c 2 • v3
        map_add' := fun a b => by simp [add_smul]; abel
        map_smul' := fun r a => by simp [smul_add, smul_smul] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hne
      obtain ⟨i, hi⟩ := hXrep_eval m c hne
      have h0 : expE (orbExp m.val i.val : ZMod 8191) = 0 := hi.symm.trans hc
      exact expE_ne_zero _ h0
    have hφ_range : LinearMap.range φ = Xrep m := by
      ext y
      simp only [LinearMap.mem_range]
      have hspan : Xrep m = Submodule.span (ZMod 2) (Set.range (![v0, v1, v3])) := by
        dsimp only [Xrep]
        congr 1
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨j, rfl⟩
          fin_cases j <;> simp [v0, v1, v3]
      rw [hspan, Submodule.mem_span_range_iff_exists_fun]
      constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, by simpa [φ, Fin.sum_univ_three] using hc⟩
    rw [← hφ_range, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fin_fun]
  let actLin : Fin 13 → ZMod 8191 → (E →ₗ[ZMod 2] E) := fun r s =>
    { toFun := fun x => expE s * x ^ (2 ^ r.val)
      map_add' := fun x y => by rw [add_pow_char_pow, mul_add]
      map_smul' := fun c x => by
        rcases zmod2_cases c with rfl | rfl
        · simp [zero_pow (pow_ne_zero r.val (by decide : (2 : Nat) ≠ 0))]
        · simp }
  have actLin_inj : ∀ (r : Fin 13) (s : ZMod 8191), Function.Injective (actLin r s) := by
    intro r s x y hxy
    have h1 : x ^ (2 ^ r.val) = y ^ (2 ^ r.val) := mul_left_cancel₀ (expE_ne_zero s) hxy
    have h2 : (x + y) ^ (2 ^ r.val) = 0 := by
      rw [add_pow_char_pow, h1, CharTwo.add_self_eq_zero]
    have h3 : x + y = 0 := eq_zero_of_pow_eq_zero h2
    exact CharTwo.add_eq_zero.mp h3
  let actLE : Fin 13 → ZMod 8191 → (E ≃ₗ[ZMod 2] E) := fun r s =>
    LinearEquiv.ofBijective (actLin r s)
      ⟨actLin_inj r s, Finite.injective_iff_surjective.mp (actLin_inj r s)⟩
  have actLE_expE : ∀ (r : Fin 13) (s e : ZMod 8191),
      actLE r s (expE e) = expE (s + (2 : ZMod 8191) ^ r.val * e) := by
    intro r s e
    change expE s * (expE e) ^ (2 ^ r.val) = _
    rw [expE_pow_two_pow, ← expE_add]
  let S : Set (Submodule (ZMod 2) E) :=
    { X | ∃ (m : Fin 15) (r : Fin 13) (s : ZMod 8191), X = (Xrep m).map (actLE r s).toLinearMap }
  have hS_dim : ∀ X ∈ S, Module.finrank (ZMod 2) X = 3 := by
    rintro X ⟨m, r, s, rfl⟩
    rw [LinearEquiv.finrank_map_eq, finrank_Xrep]
  have h_diff_spec : ∀ (m : Fin 15) (i j : Fin 7), i ≠ j →
      let dNat := (orbExp m.val j.val + 8191 - orbExp m.val i.val) % 8191
      dNat ≠ 0 ∧ lookupBST invTree (rho13 dNat) = (m.val * 7 + i.val) * 7 + j.val := by
    intro m i j hij
    have hall := h_all_diffs_check
    unfold checkAllDiffs at hall
    rw [List.all_eq_true] at hall
    have hm := hall m.val (List.mem_range.mpr m.isLt)
    rw [List.all_eq_true] at hm
    have hi := hm i.val (List.mem_range.mpr i.isLt)
    rw [List.all_eq_true] at hi
    have hj := hi j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := by
      simp [Fin.ext_iff] at hij; simp [hij]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hj
    exact hj
  have h_diff_val : ∀ (m : Fin 15) (i j : Fin 7),
      (((orbExp m.val j.val : ZMod 8191) - (orbExp m.val i.val : ZMod 8191))).val =
        (orbExp m.val j.val + 8191 - orbExp m.val i.val) % 8191 := by
    intro m i j
    have hi_lt : orbExp m.val i.val < 8191 := (h_orb_spec m).1 i
    have hj_lt : orbExp m.val j.val < 8191 := (h_orb_spec m).1 j
    have heqZ : ((orbExp m.val j.val : ZMod 8191) - (orbExp m.val i.val : ZMod 8191)) =
        (((orbExp m.val j.val + 8191 - orbExp m.val i.val : Nat) : ZMod 8191)) := by
      have hcast : ((orbExp m.val j.val + 8191 - orbExp m.val i.val : Nat) : ZMod 8191) +
          (orbExp m.val i.val : ZMod 8191) = (orbExp m.val j.val : ZMod 8191) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
      linear_combination -hcast
    rw [heqZ, ZMod.val_natCast]
  have hΨ_ne : ∀ (m : Fin 15) (i j : Fin 7), i ≠ j → ∀ (r : Fin 13),
      (2 : ZMod 8191) ^ r.val * ((orbExp m.val j.val : ZMod 8191) - (orbExp m.val i.val : ZMod 8191)) ≠ 0 := by
    intro m i j hij r
    apply mul_ne_zero
    · exact pow_ne_zero _ two_ne_zero_8191
    · intro h0
      have hv := congrArg ZMod.val h0
      rw [h_diff_val m i j, ZMod.val_zero] at hv
      exact (h_diff_spec m i j hij).1 hv
  let Dom := Fin 15 × { p : Fin 7 × Fin 7 // p.1 ≠ p.2 } × Fin 13
  let Cod := { d : ZMod 8191 // d ≠ 0 }
  let Ψ : Dom → Cod := fun ⟨m, ⟨⟨i, j⟩, hij⟩, r⟩ =>
    ⟨(2 : ZMod 8191) ^ r.val * ((orbExp m.val j.val : ZMod 8191) - (orbExp m.val i.val : ZMod 8191)),
      hΨ_ne m i j hij r⟩
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨m1, ⟨⟨i1, j1⟩, hij1⟩, r1⟩ ⟨m2, ⟨⟨i2, j2⟩, hij2⟩, r2⟩ hEq
    have hZ : (2 : ZMod 8191) ^ r1.val * ((orbExp m1.val j1.val : ZMod 8191) - (orbExp m1.val i1.val : ZMod 8191)) =
        (2 : ZMod 8191) ^ r2.val * ((orbExp m2.val j2.val : ZMod 8191) - (orbExp m2.val i2.val : ZMod 8191)) :=
      congrArg Subtype.val hEq
    let d1 : ZMod 8191 := (orbExp m1.val j1.val : ZMod 8191) - (orbExp m1.val i1.val : ZMod 8191)
    let d2 : ZMod 8191 := (orbExp m2.val j2.val : ZMod 8191) - (orbExp m2.val i2.val : ZMod 8191)
    have hval_mul : ∀ (r : Nat) (d : ZMod 8191),
        (((2 : ZMod 8191) ^ r * d).val) = (2 ^ r * d.val) % 8191 := by
      intro r d
      have h2r : ((2 : ZMod 8191) ^ r).val = 2 ^ r % 8191 := by
        rw [show ((2 : ZMod 8191) ^ r) = (((2 ^ r : Nat) : ZMod 8191)) by push_cast; rfl, ZMod.val_natCast]
      rw [ZMod.val_mul, h2r, Nat.mul_mod (2 ^ r) d.val, Nat.mod_eq_of_lt (ZMod.val_lt d)]
    have hrho13 : rho13 d1.val = rho13 d2.val := by
      have hv := congrArg (fun z : ZMod 8191 => rho13 z.val) hZ
      change rho13 (((2 : ZMod 8191) ^ r1.val * d1).val) = rho13 (((2 : ZMod 8191) ^ r2.val * d2).val) at hv
      rw [hval_mul, hval_mul, rho13_mul_pow2 r1.val d1.val (ZMod.val_lt d1),
        rho13_mul_pow2 r2.val d2.val (ZMod.val_lt d2)] at hv
      exact hv
    have hpack : (m1.val * 7 + i1.val) * 7 + j1.val = (m2.val * 7 + i2.val) * 7 + j2.val := by
      have h1 := (h_diff_spec m1 i1 j1 hij1).2
      have h2 := (h_diff_spec m2 i2 j2 hij2).2
      rw [← h_diff_val m1 i1 j1] at h1
      rw [← h_diff_val m2 i2 j2] at h2
      rw [← h1, ← h2, hrho13]
    have hm_eq : m1 = m2 := Fin.ext (by have := i1.isLt; have := j1.isLt; have := i2.isLt; have := j2.isLt; omega)
    have hi_eq : i1 = i2 := Fin.ext (by have := i1.isLt; have := j1.isLt; have := i2.isLt; have := j2.isLt; omega)
    have hj_eq : j1 = j2 := Fin.ext (by have := i1.isLt; have := j1.isLt; have := i2.isLt; have := j2.isLt; omega)
    subst hm_eq; subst hi_eq; subst hj_eq
    have hd1_ne : d1 ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [h_diff_val m1 i1 j1, ZMod.val_zero] at hv
      exact (h_diff_spec m1 i1 j1 hij1).1 hv
    have h2pow : (2 : ZMod 8191) ^ r1.val = (2 : ZMod 8191) ^ r2.val :=
      mul_right_cancel₀ hd1_ne hZ
    have hr1_lt : 2 ^ r1.val < 8191 := by
      have hle : 2 ^ r1.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by have := r1.isLt; omega)
      omega
    have hr2_lt : 2 ^ r2.val < 8191 := by
      have hle : 2 ^ r2.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by have := r2.isLt; omega)
      omega
    have hpowNat : 2 ^ r1.val = 2 ^ r2.val := by
      have hv := congrArg ZMod.val h2pow
      rw [show ((2 : ZMod 8191) ^ r1.val) = (((2 ^ r1.val : Nat) : ZMod 8191)) by push_cast; rfl,
        show ((2 : ZMod 8191) ^ r2.val) = (((2 ^ r2.val : Nat) : ZMod 8191)) by push_cast; rfl,
        ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hv
      exact hv
    have hr_eq : r1 = r2 := Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) hpowNat)
    subst hr_eq
    rfl
  have hΨ_surj : Function.Surjective Ψ := by
    have hcard : Fintype.card Dom = Fintype.card Cod := by
      have hsub : Fintype.card { p : Fin 7 × Fin 7 // p.1 ≠ p.2 } = 42 := by decide
      have hcod : Fintype.card Cod = 8190 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
      simp only [Dom, Fintype.card_prod, Fintype.card_fin, hsub, hcod]
    exact ((Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ_inj, hcard⟩).2
  refine ⟨ZMod 2, E, inferInstance, inferInstance, inferInstance, 2, 3, 13, S,
    inferInstance, inferInstance, hE_fd, hE_finrank, le_rfl, by omega, by omega, hS_dim, ?_⟩
  intro T hTdim
  classical
  have hT_card : Fintype.card T = 4 := by
    let bT := Module.finBasisOfFinrankEq (ZMod 2) T hTdim
    rw [Fintype.card_congr bT.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hex_xy : ∃ x y : E, x ∈ T ∧ y ∈ T ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
    have h1 : ∃ a : T, a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card T ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
      omega
    obtain ⟨a, ha0⟩ := h1
    have h2 : ∃ b : T, b ≠ 0 ∧ b ≠ a := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset T) ⊆ {0, a} := by
        intro z _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hz : z = 0
        · exact Or.inl hz
        · exact Or.inr (hall z hz)
      have hle : Fintype.card T ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      omega
    obtain ⟨b, hb0, hba⟩ := h2
    exact ⟨a.1, b.1, a.2, b.2, fun h => ha0 (Subtype.ext h), fun h => hb0 (Subtype.ext h),
      fun h => hba (Subtype.ext h).symm⟩
  obtain ⟨x, y, hxT, hyT, hx0, hy0, hxy⟩ := hex_xy
  have hspan_eq : Submodule.span (ZMod 2) {x, y} = T := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro z (rfl | rfl) <;> assumption
    · have hli : LinearIndependent (ZMod 2) (![x, y]) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
        rcases zmod2_cases (g 0) with h0 | h0 <;> rcases zmod2_cases (g 1) with h1 | h1
        · intro i; fin_cases i <;> simp [h0, h1]
        · exfalso; simp [h0, h1] at hsum; exact hy0 hsum
        · exfalso; simp [h0, h1] at hsum; exact hx0 hsum
        · exfalso; simp [h0, h1] at hsum; exact hxy (CharTwo.add_eq_zero.mp hsum)
      have hsp : Submodule.span (ZMod 2) {x, y} = Submodule.span (ZMod 2) (Set.range (![x, y])) := by
        congr 1
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨j, rfl⟩
          fin_cases j <;> simp
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin, hTdim]
  obtain ⟨u, hu⟩ := expE_surj x hx0
  obtain ⟨v, hv⟩ := expE_surj y hy0
  have huv : u ≠ v := fun h => hxy (by rw [← hu, ← hv, h])
  obtain ⟨⟨m, ⟨⟨i, j⟩, hij⟩, r⟩, hΨeq⟩ := hΨ_surj ⟨v - u, sub_ne_zero.mpr huv.symm⟩
  have hΨval : (2 : ZMod 8191) ^ r.val * ((orbExp m.val j.val : ZMod 8191) - (orbExp m.val i.val : ZMod 8191)) = v - u :=
    congrArg Subtype.val hΨeq
  let s : ZMod 8191 := u - (2 : ZMod 8191) ^ r.val * (orbExp m.val i.val : ZMod 8191)
  let X0 : Submodule (ZMod 2) E := (Xrep m).map (actLE r s).toLinearMap
  refine ⟨X0, ⟨⟨m, r, s, rfl⟩, ?_⟩, ?_⟩
  · rw [← hspan_eq, Submodule.span_le]
    rintro z (hz | hz)
    · rw [hz]
      refine Submodule.mem_map.mpr ⟨expE (orbExp m.val i.val : ZMod 8191),
        (mem_Xrep_iff m _ (expE_ne_zero _)).mpr ⟨i, rfl⟩, ?_⟩
      change actLE r s (expE (orbExp m.val i.val : ZMod 8191)) = x
      rw [actLE_expE, ← hu]
      congr 1; dsimp only [s]; ring
    · rw [hz]
      refine Submodule.mem_map.mpr ⟨expE (orbExp m.val j.val : ZMod 8191),
        (mem_Xrep_iff m _ (expE_ne_zero _)).mpr ⟨j, rfl⟩, ?_⟩
      change actLE r s (expE (orbExp m.val j.val : ZMod 8191)) = y
      rw [actLE_expE, ← hv]
      congr 1; dsimp only [s]; linear_combination hΨval
  · rintro X' ⟨⟨m', r', s', rfl⟩, hTX'⟩
    have hx' : x ∈ (Xrep m').map (actLE r' s').toLinearMap := hTX' hxT
    have hy' : y ∈ (Xrep m').map (actLE r' s').toLinearMap := hTX' hyT
    obtain ⟨a, ha_mem, ha_eq⟩ := Submodule.mem_map.mp hx'
    obtain ⟨b, hb_mem, hb_eq⟩ := Submodule.mem_map.mp hy'
    have ha0 : a ≠ 0 := fun h0 => hx0 (by rw [← ha_eq, h0, map_zero])
    have hb0 : b ≠ 0 := fun h0 => hy0 (by rw [← hb_eq, h0, map_zero])
    have hab : a ≠ b := fun h => hxy (by rw [← ha_eq, ← hb_eq, h])
    obtain ⟨i', rfl⟩ := (mem_Xrep_iff m' a ha0).mp ha_mem
    obtain ⟨j', rfl⟩ := (mem_Xrep_iff m' b hb0).mp hb_mem
    have hi'j' : i' ≠ j' := fun h => hab (by rw [h])
    have hu' : s' + (2 : ZMod 8191) ^ r'.val * (orbExp m'.val i'.val : ZMod 8191) = u := by
      apply expE_injective
      rw [← actLE_expE, hu]
      exact ha_eq
    have hv' : s' + (2 : ZMod 8191) ^ r'.val * (orbExp m'.val j'.val : ZMod 8191) = v := by
      apply expE_injective
      rw [← actLE_expE, hv]
      exact hb_eq
    have hΨ' : Ψ ⟨m', ⟨⟨i', j'⟩, hi'j'⟩, r'⟩ = Ψ ⟨m, ⟨⟨i, j⟩, hij⟩, r⟩ := by
      apply Subtype.ext
      change (2 : ZMod 8191) ^ r'.val * ((orbExp m'.val j'.val : ZMod 8191) - (orbExp m'.val i'.val : ZMod 8191)) =
        (2 : ZMod 8191) ^ r.val * ((orbExp m.val j.val : ZMod 8191) - (orbExp m.val i.val : ZMod 8191))
      rw [hΨval]
      linear_combination hv' - hu'
    have hEq := @hΨ_inj (m', ⟨(i', j'), hi'j'⟩, r') (m, ⟨(i, j), hij⟩, r) hΨ'
    have hm_eq : m' = m := congrArg Prod.fst hEq
    have hr_eq : r' = r := congrArg (fun z => z.2.2) hEq
    have hi_eq : i' = i := congrArg (fun z => z.2.1.1.1) hEq
    subst hm_eq; subst hr_eq; subst hi_eq
    have hs_eq : s' = s := by
      dsimp only [s]
      linear_combination hu'
    subst hs_eq
    rfl

end Sub.S6239
