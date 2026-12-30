import Layers

/-! Signed combinations of floor functions. Each coefficient is scaled by 10^8.
The checks below use integer arithmetic at the discontinuities k/j. -/
namespace Whole.Five.Dual

abbrev Vec := List (ℕ × ℕ)
def dot : Vec → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | (i,w)::tail, f => w * f i + dot tail f

def den : ℕ := 100000000

def lower (u v : Vec) (N : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ N → ∀ j : ℕ, j ≤ k →
    k*dot u (fun i => i*j/k) ≤ den*N*j+k*dot v (fun i => i*j/k)
def upper (u v : Vec) (N : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ N → ∀ j : ℕ, j ≤ k → k < N*j →
    den*N*j+k*dot v (fun i => (i*j-1)/k) ≤ k*dot u (fun i => (i*j-1)/k)

def rowsTo (Q : ℕ → Bool) (a : ℕ) := ∀ k, 0 < k → k ≤ a → Q k = true

theorem first (Q : ℕ → Bool) : rowsTo Q 0 := fun k hk h => by omega
theorem nextRow {Q : ℕ → Bool} {a : ℕ} (h : rowsTo Q a) (hc : Q (a+1) = true) : rowsTo Q (a+1) := by
  intro k hk hka
  rcases hka.eq_or_lt with rfl|hlt
  · exact hc
  · exact h k hk (Nat.le_of_lt_succ hlt)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace U
def u : Vec := [(3,789956), (7,10357559), (9,6888767), (11,11691240), (12,10861790), (13,8595322), (14,8241760), (16,12500001), (17,11029413), (18,3989247), (19,14586608), (20,4427702), (21,5091980), (22,10489512), (23,7450766), (24,3164277), (25,7270509), (26,4615386), (27,4273506), (28,3968255), (29,3694583), (30,103448277)]
def uSum (j k : ℕ) : ℕ :=
    (789956 * ((3*j-1)/k) +
    (10357559 * ((7*j-1)/k) +
    (6888767 * ((9*j-1)/k) +
    (11691240 * ((11*j-1)/k) +
    (10861790 * ((12*j-1)/k) +
    (8595322 * ((13*j-1)/k) +
    (8241760 * ((14*j-1)/k) +
    (12500001 * ((16*j-1)/k) +
    (11029413 * ((17*j-1)/k) +
    (3989247 * ((18*j-1)/k) +
    (14586608 * ((19*j-1)/k) +
    (4427702 * ((20*j-1)/k) +
    (5091980 * ((21*j-1)/k) +
    (10489512 * ((22*j-1)/k) +
    (7450766 * ((23*j-1)/k) +
    (3164277 * ((24*j-1)/k) +
    (7270509 * ((25*j-1)/k) +
    (4615386 * ((26*j-1)/k) +
    (4273506 * ((27*j-1)/k) +
    (3968255 * ((28*j-1)/k) +
    (3694583 * ((29*j-1)/k) +
    (103448277 * ((30*j-1)/k) + 0))))))))))))))))))))))
theorem uEq (j k : ℕ) : uSum j k = dot u (fun i => (i*j-1)/k) := by rfl

def v : Vec := [(1,102680488), (2,5262718), (4,89290217), (5,247074), (6,5439915), (8,200936), (10,87310134), (15,92857141)]
def vSum (j k : ℕ) : ℕ :=
    (102680488 * ((1*j-1)/k) +
    (5262718 * ((2*j-1)/k) +
    (89290217 * ((4*j-1)/k) +
    (247074 * ((5*j-1)/k) +
    (5439915 * ((6*j-1)/k) +
    (200936 * ((8*j-1)/k) +
    (87310134 * ((10*j-1)/k) +
    (92857141 * ((15*j-1)/k) + 0))))))))
theorem vEq (j k : ℕ) : vSum j k = dot v (fun i => (i*j-1)/k) := by rfl

def check (k : ℕ) : Bool :=
  (List.range (k+1)).all (fun j => decide (k < 30*j → den*30*j + k*vSum j k ≤ k*uSum j k))

theorem ok0 : rowsTo check 0 := first _
theorem ok1 : rowsTo check 1 := nextRow ok0 (by decide +kernel)
theorem ok2 : rowsTo check 2 := nextRow ok1 (by decide +kernel)
theorem ok3 : rowsTo check 3 := nextRow ok2 (by decide +kernel)
theorem ok4 : rowsTo check 4 := nextRow ok3 (by decide +kernel)
theorem ok5 : rowsTo check 5 := nextRow ok4 (by decide +kernel)
theorem ok6 : rowsTo check 6 := nextRow ok5 (by decide +kernel)
theorem ok7 : rowsTo check 7 := nextRow ok6 (by decide +kernel)
theorem ok8 : rowsTo check 8 := nextRow ok7 (by decide +kernel)
theorem ok9 : rowsTo check 9 := nextRow ok8 (by decide +kernel)
theorem ok10 : rowsTo check 10 := nextRow ok9 (by decide +kernel)
theorem ok11 : rowsTo check 11 := nextRow ok10 (by decide +kernel)
theorem ok12 : rowsTo check 12 := nextRow ok11 (by decide +kernel)
theorem ok13 : rowsTo check 13 := nextRow ok12 (by decide +kernel)
theorem ok14 : rowsTo check 14 := nextRow ok13 (by decide +kernel)
theorem ok15 : rowsTo check 15 := nextRow ok14 (by decide +kernel)
theorem ok16 : rowsTo check 16 := nextRow ok15 (by decide +kernel)
theorem ok17 : rowsTo check 17 := nextRow ok16 (by decide +kernel)
theorem ok18 : rowsTo check 18 := nextRow ok17 (by decide +kernel)
theorem ok19 : rowsTo check 19 := nextRow ok18 (by decide +kernel)
theorem ok20 : rowsTo check 20 := nextRow ok19 (by decide +kernel)
theorem ok21 : rowsTo check 21 := nextRow ok20 (by decide +kernel)
theorem ok22 : rowsTo check 22 := nextRow ok21 (by decide +kernel)
theorem ok23 : rowsTo check 23 := nextRow ok22 (by decide +kernel)
theorem ok24 : rowsTo check 24 := nextRow ok23 (by decide +kernel)
theorem ok25 : rowsTo check 25 := nextRow ok24 (by decide +kernel)
theorem ok26 : rowsTo check 26 := nextRow ok25 (by decide +kernel)
theorem ok27 : rowsTo check 27 := nextRow ok26 (by decide +kernel)
theorem ok28 : rowsTo check 28 := nextRow ok27 (by decide +kernel)
theorem ok29 : rowsTo check 29 := nextRow ok28 (by decide +kernel)
theorem ok30 : rowsTo check 30 := nextRow ok29 (by decide +kernel)

theorem verified : upper u v 30 := by
  intro k hk hk' j hj
  have h := List.all_eq_true.mp (show (List.range (k+1)).all
    (fun j => decide (k < 30*j → den*30*j + k*vSum j k ≤ k*uSum j k)) = true from ok30 k hk hk') j
      (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [← uEq,← vEq]
  exact of_decide_eq_true h

end U

namespace L
def u : Vec := [(1,64382786), (2,35537542), (3,17177796), (5,32374117), (7,28145572), (8,15555044), (9,21524823), (11,2600493), (12,38156040), (13,27397795), (17,5135145), (18,54665636), (20,1072236), (22,3195403), (30,82589629), (32,2098710), (37,250868), (38,5233285), (39,2375752), (40,33872), (41,1316327), (42,442461), (43,2002775), (44,1952572), (45,2322005), (46,488591), (47,1472407), (48,2806589), (50,3960719), (52,3059711), (54,3541950), (61,2464001), (62,4966694), (63,2121852), (64,2682855), (65,1508075), (66,1046883), (67,332077), (68,2788215), (69,1143197), (70,2662338), (71,387768), (72,2203974), (73,1695722), (74,737436), (75,3044909), (76,956155), (77,754083), (78,2204980), (79,716502), (80,1406303), (81,2127951), (82,582380), (91,2150022), (92,2103785), (93,2059024), (94,2015676), (95,2208752), (96,2499889), (97,1091569), (98,1855286), (99,2025624), (100,1574733), (101,1747232), (102,1763003), (103,1871882), (104,1407128), (105,2005092), (106,1199177), (107,1557631), (108,1529050), (109,1501250), (110,1592006), (111,1330069), (112,3249841), (113,937010), (114,5691), (115,1349324), (116,1701120), (117,928918), (118,1281867), (119,1260503), (120,2433918), (121,1533610), (123,1180172), (124,1161289), (125,1550767), (126,716947), (127,1659312), (128,2118953), (130,1056957), (131,1040942), (132,1025289), (133,1009986), (134,995023), (135,1130293), (136,816176), (137,952077), (138,938378), (139,924973), (140,1810864), (142,886436), (143,1395444), (144,340748), (145,1025932), (146,663017), (147,827356), (148,895066), (149,1610737), (151,784244), (152,773992), (153,763940), (154,754083), (155,1488832), (157,725629), (158,716502), (159,1505198), (161,1380261), (163,673349), (164,665187), (165,1909829), (166,1158686), (167,1383874), (168,3220544), (169,734542), (170,3961207), (171,1151393), (172,1063400), (173,1195932), (174,3349830), (175,3854410), (176,1929673), (177,1342598), (178,1835680), (179,2407412), (180,78591875)]
def uSum (j k : ℕ) : ℕ :=
    (64382786 * (1*j/k) +
    (35537542 * (2*j/k) +
    (17177796 * (3*j/k) +
    (32374117 * (5*j/k) +
    (28145572 * (7*j/k) +
    (15555044 * (8*j/k) +
    (21524823 * (9*j/k) +
    (2600493 * (11*j/k) +
    (38156040 * (12*j/k) +
    (27397795 * (13*j/k) +
    (5135145 * (17*j/k) +
    (54665636 * (18*j/k) +
    (1072236 * (20*j/k) +
    (3195403 * (22*j/k) +
    (82589629 * (30*j/k) +
    (2098710 * (32*j/k) +
    (250868 * (37*j/k) +
    (5233285 * (38*j/k) +
    (2375752 * (39*j/k) +
    (33872 * (40*j/k) +
    (1316327 * (41*j/k) +
    (442461 * (42*j/k) +
    (2002775 * (43*j/k) +
    (1952572 * (44*j/k) +
    (2322005 * (45*j/k) +
    (488591 * (46*j/k) +
    (1472407 * (47*j/k) +
    (2806589 * (48*j/k) +
    (3960719 * (50*j/k) +
    (3059711 * (52*j/k) +
    (3541950 * (54*j/k) +
    (2464001 * (61*j/k) +
    (4966694 * (62*j/k) +
    (2121852 * (63*j/k) +
    (2682855 * (64*j/k) +
    (1508075 * (65*j/k) +
    (1046883 * (66*j/k) +
    (332077 * (67*j/k) +
    (2788215 * (68*j/k) +
    (1143197 * (69*j/k) +
    (2662338 * (70*j/k) +
    (387768 * (71*j/k) +
    (2203974 * (72*j/k) +
    (1695722 * (73*j/k) +
    (737436 * (74*j/k) +
    (3044909 * (75*j/k) +
    (956155 * (76*j/k) +
    (754083 * (77*j/k) +
    (2204980 * (78*j/k) +
    (716502 * (79*j/k) +
    (1406303 * (80*j/k) +
    (2127951 * (81*j/k) +
    (582380 * (82*j/k) +
    (2150022 * (91*j/k) +
    (2103785 * (92*j/k) +
    (2059024 * (93*j/k) +
    (2015676 * (94*j/k) +
    (2208752 * (95*j/k) +
    (2499889 * (96*j/k) +
    (1091569 * (97*j/k) +
    (1855286 * (98*j/k) +
    (2025624 * (99*j/k) +
    (1574733 * (100*j/k) +
    (1747232 * (101*j/k) +
    (1763003 * (102*j/k) +
    (1871882 * (103*j/k) +
    (1407128 * (104*j/k) +
    (2005092 * (105*j/k) +
    (1199177 * (106*j/k) +
    (1557631 * (107*j/k) +
    (1529050 * (108*j/k) +
    (1501250 * (109*j/k) +
    (1592006 * (110*j/k) +
    (1330069 * (111*j/k) +
    (3249841 * (112*j/k) +
    (937010 * (113*j/k) +
    (5691 * (114*j/k) +
    (1349324 * (115*j/k) +
    (1701120 * (116*j/k) +
    (928918 * (117*j/k) +
    (1281867 * (118*j/k) +
    (1260503 * (119*j/k) +
    (2433918 * (120*j/k) +
    (1533610 * (121*j/k) +
    (1180172 * (123*j/k) +
    (1161289 * (124*j/k) +
    (1550767 * (125*j/k) +
    (716947 * (126*j/k) +
    (1659312 * (127*j/k) +
    (2118953 * (128*j/k) +
    (1056957 * (130*j/k) +
    (1040942 * (131*j/k) +
    (1025289 * (132*j/k) +
    (1009986 * (133*j/k) +
    (995023 * (134*j/k) +
    (1130293 * (135*j/k) +
    (816176 * (136*j/k) +
    (952077 * (137*j/k) +
    (938378 * (138*j/k) +
    (924973 * (139*j/k) +
    (1810864 * (140*j/k) +
    (886436 * (142*j/k) +
    (1395444 * (143*j/k) +
    (340748 * (144*j/k) +
    (1025932 * (145*j/k) +
    (663017 * (146*j/k) +
    (827356 * (147*j/k) +
    (895066 * (148*j/k) +
    (1610737 * (149*j/k) +
    (784244 * (151*j/k) +
    (773992 * (152*j/k) +
    (763940 * (153*j/k) +
    (754083 * (154*j/k) +
    (1488832 * (155*j/k) +
    (725629 * (157*j/k) +
    (716502 * (158*j/k) +
    (1505198 * (159*j/k) +
    (1380261 * (161*j/k) +
    (673349 * (163*j/k) +
    (665187 * (164*j/k) +
    (1909829 * (165*j/k) +
    (1158686 * (166*j/k) +
    (1383874 * (167*j/k) +
    (3220544 * (168*j/k) +
    (734542 * (169*j/k) +
    (3961207 * (170*j/k) +
    (1151393 * (171*j/k) +
    (1063400 * (172*j/k) +
    (1195932 * (173*j/k) +
    (3349830 * (174*j/k) +
    (3854410 * (175*j/k) +
    (1929673 * (176*j/k) +
    (1342598 * (177*j/k) +
    (1835680 * (178*j/k) +
    (2407412 * (179*j/k) +
    (78591875 * (180*j/k) + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem uEq (j k : ℕ) : uSum j k = dot u (fun i => i*j/k) := by rfl

def v : Vec := [(4,1), (6,48164512), (10,43997535), (14,46041472), (15,9963379), (16,18450810), (19,29021428), (21,1962863), (23,1573427), (24,9067802), (25,11051350), (26,36065063), (27,8382398), (28,175387), (29,3080174), (31,5314313), (33,3733474), (34,6762730), (35,9378763), (36,77984063), (49,641831), (51,1547041), (53,627454), (55,3372037), (56,4360432), (57,1424727), (58,3277556), (59,4136831), (60,78349984), (83,455563), (84,1534810), (85,2503786), (86,1), (87,1770470), (88,3856728), (89,905770), (90,77684171), (122,308996), (129,507524), (141,1), (150,89484), (156,9485), (160,98896), (162,8469)]
def vSum (j k : ℕ) : ℕ :=
    (1 * (4*j/k) +
    (48164512 * (6*j/k) +
    (43997535 * (10*j/k) +
    (46041472 * (14*j/k) +
    (9963379 * (15*j/k) +
    (18450810 * (16*j/k) +
    (29021428 * (19*j/k) +
    (1962863 * (21*j/k) +
    (1573427 * (23*j/k) +
    (9067802 * (24*j/k) +
    (11051350 * (25*j/k) +
    (36065063 * (26*j/k) +
    (8382398 * (27*j/k) +
    (175387 * (28*j/k) +
    (3080174 * (29*j/k) +
    (5314313 * (31*j/k) +
    (3733474 * (33*j/k) +
    (6762730 * (34*j/k) +
    (9378763 * (35*j/k) +
    (77984063 * (36*j/k) +
    (641831 * (49*j/k) +
    (1547041 * (51*j/k) +
    (627454 * (53*j/k) +
    (3372037 * (55*j/k) +
    (4360432 * (56*j/k) +
    (1424727 * (57*j/k) +
    (3277556 * (58*j/k) +
    (4136831 * (59*j/k) +
    (78349984 * (60*j/k) +
    (455563 * (83*j/k) +
    (1534810 * (84*j/k) +
    (2503786 * (85*j/k) +
    (1 * (86*j/k) +
    (1770470 * (87*j/k) +
    (3856728 * (88*j/k) +
    (905770 * (89*j/k) +
    (77684171 * (90*j/k) +
    (308996 * (122*j/k) +
    (507524 * (129*j/k) +
    (1 * (141*j/k) +
    (89484 * (150*j/k) +
    (9485 * (156*j/k) +
    (98896 * (160*j/k) +
    (8469 * (162*j/k) + 0))))))))))))))))))))))))))))))))))))))))))))
theorem vEq (j k : ℕ) : vSum j k = dot v (fun i => i*j/k) := by rfl

def check (k : ℕ) : Bool :=
  (List.range (k+1)).all (fun j => decide (k*uSum j k ≤ den*180*j + k*vSum j k))

theorem ok0 : rowsTo check 0 := first _
theorem ok1 : rowsTo check 1 := nextRow ok0 (by decide +kernel)
theorem ok2 : rowsTo check 2 := nextRow ok1 (by decide +kernel)
theorem ok3 : rowsTo check 3 := nextRow ok2 (by decide +kernel)
theorem ok4 : rowsTo check 4 := nextRow ok3 (by decide +kernel)
theorem ok5 : rowsTo check 5 := nextRow ok4 (by decide +kernel)
theorem ok6 : rowsTo check 6 := nextRow ok5 (by decide +kernel)
theorem ok7 : rowsTo check 7 := nextRow ok6 (by decide +kernel)
theorem ok8 : rowsTo check 8 := nextRow ok7 (by decide +kernel)
theorem ok9 : rowsTo check 9 := nextRow ok8 (by decide +kernel)
theorem ok10 : rowsTo check 10 := nextRow ok9 (by decide +kernel)
theorem ok11 : rowsTo check 11 := nextRow ok10 (by decide +kernel)
theorem ok12 : rowsTo check 12 := nextRow ok11 (by decide +kernel)
theorem ok13 : rowsTo check 13 := nextRow ok12 (by decide +kernel)
theorem ok14 : rowsTo check 14 := nextRow ok13 (by decide +kernel)
theorem ok15 : rowsTo check 15 := nextRow ok14 (by decide +kernel)
theorem ok16 : rowsTo check 16 := nextRow ok15 (by decide +kernel)
theorem ok17 : rowsTo check 17 := nextRow ok16 (by decide +kernel)
theorem ok18 : rowsTo check 18 := nextRow ok17 (by decide +kernel)
theorem ok19 : rowsTo check 19 := nextRow ok18 (by decide +kernel)
theorem ok20 : rowsTo check 20 := nextRow ok19 (by decide +kernel)
theorem ok21 : rowsTo check 21 := nextRow ok20 (by decide +kernel)
theorem ok22 : rowsTo check 22 := nextRow ok21 (by decide +kernel)
theorem ok23 : rowsTo check 23 := nextRow ok22 (by decide +kernel)
theorem ok24 : rowsTo check 24 := nextRow ok23 (by decide +kernel)
theorem ok25 : rowsTo check 25 := nextRow ok24 (by decide +kernel)
theorem ok26 : rowsTo check 26 := nextRow ok25 (by decide +kernel)
theorem ok27 : rowsTo check 27 := nextRow ok26 (by decide +kernel)
theorem ok28 : rowsTo check 28 := nextRow ok27 (by decide +kernel)
theorem ok29 : rowsTo check 29 := nextRow ok28 (by decide +kernel)
theorem ok30 : rowsTo check 30 := nextRow ok29 (by decide +kernel)
theorem ok31 : rowsTo check 31 := nextRow ok30 (by decide +kernel)
theorem ok32 : rowsTo check 32 := nextRow ok31 (by decide +kernel)
theorem ok33 : rowsTo check 33 := nextRow ok32 (by decide +kernel)
theorem ok34 : rowsTo check 34 := nextRow ok33 (by decide +kernel)
theorem ok35 : rowsTo check 35 := nextRow ok34 (by decide +kernel)
theorem ok36 : rowsTo check 36 := nextRow ok35 (by decide +kernel)
theorem ok37 : rowsTo check 37 := nextRow ok36 (by decide +kernel)
theorem ok38 : rowsTo check 38 := nextRow ok37 (by decide +kernel)
theorem ok39 : rowsTo check 39 := nextRow ok38 (by decide +kernel)
theorem ok40 : rowsTo check 40 := nextRow ok39 (by decide +kernel)
theorem ok41 : rowsTo check 41 := nextRow ok40 (by decide +kernel)
theorem ok42 : rowsTo check 42 := nextRow ok41 (by decide +kernel)
theorem ok43 : rowsTo check 43 := nextRow ok42 (by decide +kernel)
theorem ok44 : rowsTo check 44 := nextRow ok43 (by decide +kernel)
theorem ok45 : rowsTo check 45 := nextRow ok44 (by decide +kernel)
theorem ok46 : rowsTo check 46 := nextRow ok45 (by decide +kernel)
theorem ok47 : rowsTo check 47 := nextRow ok46 (by decide +kernel)
theorem ok48 : rowsTo check 48 := nextRow ok47 (by decide +kernel)
theorem ok49 : rowsTo check 49 := nextRow ok48 (by decide +kernel)
theorem ok50 : rowsTo check 50 := nextRow ok49 (by decide +kernel)
theorem ok51 : rowsTo check 51 := nextRow ok50 (by decide +kernel)
theorem ok52 : rowsTo check 52 := nextRow ok51 (by decide +kernel)
theorem ok53 : rowsTo check 53 := nextRow ok52 (by decide +kernel)
theorem ok54 : rowsTo check 54 := nextRow ok53 (by decide +kernel)
theorem ok55 : rowsTo check 55 := nextRow ok54 (by decide +kernel)
theorem ok56 : rowsTo check 56 := nextRow ok55 (by decide +kernel)
theorem ok57 : rowsTo check 57 := nextRow ok56 (by decide +kernel)
theorem ok58 : rowsTo check 58 := nextRow ok57 (by decide +kernel)
theorem ok59 : rowsTo check 59 := nextRow ok58 (by decide +kernel)
theorem ok60 : rowsTo check 60 := nextRow ok59 (by decide +kernel)
theorem ok61 : rowsTo check 61 := nextRow ok60 (by decide +kernel)
theorem ok62 : rowsTo check 62 := nextRow ok61 (by decide +kernel)
theorem ok63 : rowsTo check 63 := nextRow ok62 (by decide +kernel)
theorem ok64 : rowsTo check 64 := nextRow ok63 (by decide +kernel)
theorem ok65 : rowsTo check 65 := nextRow ok64 (by decide +kernel)
theorem ok66 : rowsTo check 66 := nextRow ok65 (by decide +kernel)
theorem ok67 : rowsTo check 67 := nextRow ok66 (by decide +kernel)
theorem ok68 : rowsTo check 68 := nextRow ok67 (by decide +kernel)
theorem ok69 : rowsTo check 69 := nextRow ok68 (by decide +kernel)
theorem ok70 : rowsTo check 70 := nextRow ok69 (by decide +kernel)
theorem ok71 : rowsTo check 71 := nextRow ok70 (by decide +kernel)
theorem ok72 : rowsTo check 72 := nextRow ok71 (by decide +kernel)
theorem ok73 : rowsTo check 73 := nextRow ok72 (by decide +kernel)
theorem ok74 : rowsTo check 74 := nextRow ok73 (by decide +kernel)
theorem ok75 : rowsTo check 75 := nextRow ok74 (by decide +kernel)
theorem ok76 : rowsTo check 76 := nextRow ok75 (by decide +kernel)
theorem ok77 : rowsTo check 77 := nextRow ok76 (by decide +kernel)
theorem ok78 : rowsTo check 78 := nextRow ok77 (by decide +kernel)
theorem ok79 : rowsTo check 79 := nextRow ok78 (by decide +kernel)
theorem ok80 : rowsTo check 80 := nextRow ok79 (by decide +kernel)
theorem ok81 : rowsTo check 81 := nextRow ok80 (by decide +kernel)
theorem ok82 : rowsTo check 82 := nextRow ok81 (by decide +kernel)
theorem ok83 : rowsTo check 83 := nextRow ok82 (by decide +kernel)
theorem ok84 : rowsTo check 84 := nextRow ok83 (by decide +kernel)
theorem ok85 : rowsTo check 85 := nextRow ok84 (by decide +kernel)
theorem ok86 : rowsTo check 86 := nextRow ok85 (by decide +kernel)
theorem ok87 : rowsTo check 87 := nextRow ok86 (by decide +kernel)
theorem ok88 : rowsTo check 88 := nextRow ok87 (by decide +kernel)
theorem ok89 : rowsTo check 89 := nextRow ok88 (by decide +kernel)
theorem ok90 : rowsTo check 90 := nextRow ok89 (by decide +kernel)
theorem ok91 : rowsTo check 91 := nextRow ok90 (by decide +kernel)
theorem ok92 : rowsTo check 92 := nextRow ok91 (by decide +kernel)
theorem ok93 : rowsTo check 93 := nextRow ok92 (by decide +kernel)
theorem ok94 : rowsTo check 94 := nextRow ok93 (by decide +kernel)
theorem ok95 : rowsTo check 95 := nextRow ok94 (by decide +kernel)
theorem ok96 : rowsTo check 96 := nextRow ok95 (by decide +kernel)
theorem ok97 : rowsTo check 97 := nextRow ok96 (by decide +kernel)
theorem ok98 : rowsTo check 98 := nextRow ok97 (by decide +kernel)
theorem ok99 : rowsTo check 99 := nextRow ok98 (by decide +kernel)
theorem ok100 : rowsTo check 100 := nextRow ok99 (by decide +kernel)
theorem ok101 : rowsTo check 101 := nextRow ok100 (by decide +kernel)
theorem ok102 : rowsTo check 102 := nextRow ok101 (by decide +kernel)
theorem ok103 : rowsTo check 103 := nextRow ok102 (by decide +kernel)
theorem ok104 : rowsTo check 104 := nextRow ok103 (by decide +kernel)
theorem ok105 : rowsTo check 105 := nextRow ok104 (by decide +kernel)
theorem ok106 : rowsTo check 106 := nextRow ok105 (by decide +kernel)
theorem ok107 : rowsTo check 107 := nextRow ok106 (by decide +kernel)
theorem ok108 : rowsTo check 108 := nextRow ok107 (by decide +kernel)
theorem ok109 : rowsTo check 109 := nextRow ok108 (by decide +kernel)
theorem ok110 : rowsTo check 110 := nextRow ok109 (by decide +kernel)
theorem ok111 : rowsTo check 111 := nextRow ok110 (by decide +kernel)
theorem ok112 : rowsTo check 112 := nextRow ok111 (by decide +kernel)
theorem ok113 : rowsTo check 113 := nextRow ok112 (by decide +kernel)
theorem ok114 : rowsTo check 114 := nextRow ok113 (by decide +kernel)
theorem ok115 : rowsTo check 115 := nextRow ok114 (by decide +kernel)
theorem ok116 : rowsTo check 116 := nextRow ok115 (by decide +kernel)
theorem ok117 : rowsTo check 117 := nextRow ok116 (by decide +kernel)
theorem ok118 : rowsTo check 118 := nextRow ok117 (by decide +kernel)
theorem ok119 : rowsTo check 119 := nextRow ok118 (by decide +kernel)
theorem ok120 : rowsTo check 120 := nextRow ok119 (by decide +kernel)
theorem ok121 : rowsTo check 121 := nextRow ok120 (by decide +kernel)
theorem ok122 : rowsTo check 122 := nextRow ok121 (by decide +kernel)
theorem ok123 : rowsTo check 123 := nextRow ok122 (by decide +kernel)
theorem ok124 : rowsTo check 124 := nextRow ok123 (by decide +kernel)
theorem ok125 : rowsTo check 125 := nextRow ok124 (by decide +kernel)
theorem ok126 : rowsTo check 126 := nextRow ok125 (by decide +kernel)
theorem ok127 : rowsTo check 127 := nextRow ok126 (by decide +kernel)
theorem ok128 : rowsTo check 128 := nextRow ok127 (by decide +kernel)
theorem ok129 : rowsTo check 129 := nextRow ok128 (by decide +kernel)
theorem ok130 : rowsTo check 130 := nextRow ok129 (by decide +kernel)
theorem ok131 : rowsTo check 131 := nextRow ok130 (by decide +kernel)
theorem ok132 : rowsTo check 132 := nextRow ok131 (by decide +kernel)
theorem ok133 : rowsTo check 133 := nextRow ok132 (by decide +kernel)
theorem ok134 : rowsTo check 134 := nextRow ok133 (by decide +kernel)
theorem ok135 : rowsTo check 135 := nextRow ok134 (by decide +kernel)
theorem ok136 : rowsTo check 136 := nextRow ok135 (by decide +kernel)
theorem ok137 : rowsTo check 137 := nextRow ok136 (by decide +kernel)
theorem ok138 : rowsTo check 138 := nextRow ok137 (by decide +kernel)
theorem ok139 : rowsTo check 139 := nextRow ok138 (by decide +kernel)
theorem ok140 : rowsTo check 140 := nextRow ok139 (by decide +kernel)
theorem ok141 : rowsTo check 141 := nextRow ok140 (by decide +kernel)
theorem ok142 : rowsTo check 142 := nextRow ok141 (by decide +kernel)
theorem ok143 : rowsTo check 143 := nextRow ok142 (by decide +kernel)
theorem ok144 : rowsTo check 144 := nextRow ok143 (by decide +kernel)
theorem ok145 : rowsTo check 145 := nextRow ok144 (by decide +kernel)
theorem ok146 : rowsTo check 146 := nextRow ok145 (by decide +kernel)
theorem ok147 : rowsTo check 147 := nextRow ok146 (by decide +kernel)
theorem ok148 : rowsTo check 148 := nextRow ok147 (by decide +kernel)
theorem ok149 : rowsTo check 149 := nextRow ok148 (by decide +kernel)
theorem ok150 : rowsTo check 150 := nextRow ok149 (by decide +kernel)
theorem ok151 : rowsTo check 151 := nextRow ok150 (by decide +kernel)
theorem ok152 : rowsTo check 152 := nextRow ok151 (by decide +kernel)
theorem ok153 : rowsTo check 153 := nextRow ok152 (by decide +kernel)
theorem ok154 : rowsTo check 154 := nextRow ok153 (by decide +kernel)
theorem ok155 : rowsTo check 155 := nextRow ok154 (by decide +kernel)
theorem ok156 : rowsTo check 156 := nextRow ok155 (by decide +kernel)
theorem ok157 : rowsTo check 157 := nextRow ok156 (by decide +kernel)
theorem ok158 : rowsTo check 158 := nextRow ok157 (by decide +kernel)
theorem ok159 : rowsTo check 159 := nextRow ok158 (by decide +kernel)
theorem ok160 : rowsTo check 160 := nextRow ok159 (by decide +kernel)
theorem ok161 : rowsTo check 161 := nextRow ok160 (by decide +kernel)
theorem ok162 : rowsTo check 162 := nextRow ok161 (by decide +kernel)
theorem ok163 : rowsTo check 163 := nextRow ok162 (by decide +kernel)
theorem ok164 : rowsTo check 164 := nextRow ok163 (by decide +kernel)
theorem ok165 : rowsTo check 165 := nextRow ok164 (by decide +kernel)
theorem ok166 : rowsTo check 166 := nextRow ok165 (by decide +kernel)
theorem ok167 : rowsTo check 167 := nextRow ok166 (by decide +kernel)
theorem ok168 : rowsTo check 168 := nextRow ok167 (by decide +kernel)
theorem ok169 : rowsTo check 169 := nextRow ok168 (by decide +kernel)
theorem ok170 : rowsTo check 170 := nextRow ok169 (by decide +kernel)
theorem ok171 : rowsTo check 171 := nextRow ok170 (by decide +kernel)
theorem ok172 : rowsTo check 172 := nextRow ok171 (by decide +kernel)
theorem ok173 : rowsTo check 173 := nextRow ok172 (by decide +kernel)
theorem ok174 : rowsTo check 174 := nextRow ok173 (by decide +kernel)
theorem ok175 : rowsTo check 175 := nextRow ok174 (by decide +kernel)
theorem ok176 : rowsTo check 176 := nextRow ok175 (by decide +kernel)
theorem ok177 : rowsTo check 177 := nextRow ok176 (by decide +kernel)
theorem ok178 : rowsTo check 178 := nextRow ok177 (by decide +kernel)
theorem ok179 : rowsTo check 179 := nextRow ok178 (by decide +kernel)
theorem ok180 : rowsTo check 180 := nextRow ok179 (by decide +kernel)

theorem verified : lower u v 180 := by
  intro k hk hk' j hj
  have h := List.all_eq_true.mp (show (List.range (k+1)).all
    (fun j => decide (k*uSum j k ≤ den*180*j + k*vSum j k)) = true from ok180 k hk hk') j
      (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [← uEq,← vEq]
  exact of_decide_eq_true h

end L
end Whole.Five.Dual
