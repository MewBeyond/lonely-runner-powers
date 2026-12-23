import Orbit.Median

noncomputable section
open Finset
namespace Runner

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- These values serve only as integer witnesses. -/
def primeList : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
   67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,
   157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,
   257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,
   367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,
   467,479,487,491,499,503,509]

theorem prime_sweep : (List.range 513).filter (fun p => decide (Nat.Prime p)) = primeList := by
  decide +kernel

def small : Finset ℕ := ⟨primeList, by
  rw [← prime_sweep]
  exact List.nodup_range.filter _⟩

lemma small_eq : small = (range 513).filter Nat.Prime := by
  unfold small
  rw [List.toFinset_eq, ← prime_sweep, List.toFinset_filter, List.toFinset_range]
  simp

lemma small_mem {p : ℕ} : p ∈ small ↔ p.Prime ∧ p ≤ 512 := by
  rw [small_eq,mem_filter,mem_range]
  exact ⟨fun h => ⟨h.2,Nat.le_of_lt_succ h.1⟩,fun h => ⟨Nat.lt_succ_of_le h.2,h.1⟩⟩

lemma small_card : small.card = 97 := by decide +kernel

def witnesses (p : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if p < 227 then
    if p < 97 then
      if p < 41 then
        if p < 17 then
          if p < 7 then
            if p < 3 then
              (73486725, 1, 25582, 39685026)
            else
              if p < 5 then
                (61368585, 1, 20440, 23112042)
              else
                (48904257, 1, 17073, 11696070)
          else
            if p < 11 then
              (42111516, 1, 15670, 7467970)
            else
              if p < 13 then
                (34447588, 1, 14323, 4087675)
              else
                (31982623, 1, 13931, 3271464)
        else
          if p < 29 then
            if p < 19 then
              (28387936, 1, 13391, 2287712)
            else
              if p < 23 then
                (27018739, 3625, 13194, 1972400)
              else
                (24819192, 20492, 12887, 1528842)
          else
            if p < 31 then
              (22389549, 47565, 12559, 1122369)
            else
              if p < 37 then
                (21735648, 55429, 12473, 1026875)
              else
                (20091921, 74870, 12261, 811081)
      else
        if p < 67 then
          if p < 53 then
            if p < 43 then
              (19195843, 84727, 12147, 707329)
            else
              if p < 47 then
                (18793775, 88870, 12096, 663807)
              else
                (18065310, 95822, 12006, 589571)
          else
            if p < 59 then
              (17125970, 103538, 11890, 502302)
            else
              if p < 61 then
                (16328815, 108800, 11793, 435375)
              else
                (16088668, 110132, 11764, 416447)
        else
          if p < 79 then
            if p < 71 then
              (15431609, 113144, 11685, 367479)
            else
              if p < 73 then
                (15038985, 114489, 11638, 340138)
              else
                (14854448, 115001, 11616, 327770)
          else
            if p < 83 then
              (14342016, 116015, 11555, 295005)
            else
              if p < 89 then
                (14030606, 116339, 11518, 276203)
              else
                (13602053, 116422, 11468, 251659)
    else
      if p < 157 then
        if p < 127 then
          if p < 107 then
            if p < 101 then
              (13091529, 115983, 11409, 224373)
            else
              if p < 103 then
                (12858506, 115590, 11382, 212604)
              else
                (12746933, 115361, 11369, 207117)
          else
            if p < 109 then
              (12532903, 114846, 11344, 196858)
            else
              if p < 113 then
                (12430172, 114564, 11332, 192057)
              else
                (12232654, 113961, 11310, 183046)
        else
          if p < 139 then
            if p < 131 then
              (11613848, 111559, 11239, 156649)
            else
              if p < 137 then
                (11454880, 110821, 11221, 150304)
              else
                (11229138, 109693, 11195, 141592)
          else
            if p < 149 then
              (11157040, 109313, 11187, 138882)
            else
              if p < 151 then
                (10817813, 107401, 11149, 126595)
              else
                (10753896, 107018, 11141, 124364)
      else
        if p < 191 then
          if p < 173 then
            if p < 163 then
              (10569261, 105875, 11121, 118068)
            else
              if p < 167 then
                (10394546, 104741, 11101, 112309)
              else
                (10283147, 103993, 11089, 108737)
          else
            if p < 179 then
              (10123085, 102885, 11071, 103738)
            else
              if p < 181 then
                (9970846, 101795, 11054, 99127)
              else
                (9921728, 101436, 11048, 97670)
        else
          if p < 199 then
            if p < 193 then
              (9687404, 99677, 11022, 90912)
            else
              if p < 197 then
                (9642658, 99332, 11017, 89658)
              else
                (9555144, 98650, 11007, 87239)
          else
            if p < 211 then
              (9512344, 98313, 11003, 86072)
            else
              if p < 223 then
                (9267991, 96342, 10976, 79608)
              else
                (9042926, 94461, 10951, 73948)
  else
    if p < 367 then
      if p < 283 then
        if p < 257 then
          if p < 239 then
            if p < 229 then
              (8971755, 93853, 10943, 72215)
            else
              if p < 233 then
                (8936846, 93553, 10939, 71376)
              else
                (8868330, 92960, 10931, 69746)
          else
            if p < 241 then
              (8768681, 92089, 10920, 67422)
            else
              if p < 251 then
                (8736265, 91803, 10917, 66677)
              else
                (8579824, 90407, 10900, 63158)
        else
          if p < 271 then
            if p < 263 then
              (8490214, 89595, 10890, 61200)
            else
              if p < 269 then
                (8403576, 88803, 10880, 59346)
              else
                (8319747, 88030, 10871, 57587)
          else
            if p < 277 then
              (8292402, 87776, 10868, 57021)
            else
              if p < 281 then
                (8212086, 87027, 10859, 55380)
              else
                (8159924, 86537, 10854, 54332)
      else
        if p < 331 then
          if p < 311 then
            if p < 293 then
              (8134243, 86295, 10851, 53820)
            else
              if p < 307 then
                (8009666, 85112, 10837, 51385)
              else
                (7845221, 83530, 10819, 48285)
          else
            if p < 313 then
              (7800214, 83093, 10814, 47459)
            else
              if p < 317 then
                (7778023, 82877, 10812, 47055)
              else
                (7734249, 82450, 10807, 46265)
        else
          if p < 349 then
            if p < 337 then
              (7587112, 81003, 10791, 43674)
            else
              if p < 347 then
                (7526775, 80405, 10785, 42640)
              else
                (7429588, 79435, 10774, 41010)
          else
            if p < 353 then
              (7410635, 79246, 10772, 40697)
            else
              if p < 359 then
                (7373195, 78870, 10768, 40083)
              else
                (7318170, 78316, 10762, 39192)
    else
      if p < 439 then
        if p < 401 then
          if p < 383 then
            if p < 373 then
              (7246836, 77595, 10754, 38057)
            else
              if p < 379 then
                (7194793, 77067, 10749, 37243)
              else
                (7143946, 76549, 10743, 36459)
          else
            if p < 389 then
              (7110689, 76210, 10740, 35952)
            else
              if p < 397 then
                (7061733, 75709, 10734, 35215)
              else
                (6998130, 75055, 10728, 34272)
        else
          if p < 421 then
            if p < 409 then
              (6967019, 74735, 10724, 33817)
            else
              if p < 419 then
                (6906120, 74106, 10718, 32938)
              else
                (6832373, 73342, 10710, 31894)
          else
            if p < 431 then
              (6817928, 73192, 10708, 31692)
            else
              if p < 433 then
                (6747164, 72455, 10701, 30715)
              else
                (6733295, 72311, 10699, 30526)
      else
        if p < 467 then
          if p < 457 then
            if p < 443 then
              (6692238, 71882, 10695, 29971)
            else
              if p < 449 then
                (6665314, 71600, 10692, 29611)
              else
                (6625580, 71184, 10688, 29085)
          else
            if p < 461 then
              (6573778, 70639, 10682, 28408)
            else
              if p < 463 then
                (6548366, 70372, 10679, 28080)
              else
                (6535779, 70239, 10678, 27918)
        else
          if p < 491 then
            if p < 479 then
              (6510839, 69976, 10675, 27600)
            else
              if p < 487 then
                (6437834, 69205, 10667, 26682)
              else
                (6390616, 68705, 10662, 26099)
          else
            if p < 503 then
              if p < 499 then
                (6367425, 68459, 10660, 25816)
              else
                (6321851, 67975, 10655, 25265)
            else
              if p < 509 then
                (6299458, 67737, 10653, 24998)
              else
                (6266346, 67384, 10649, 24606)

def upN (p : ℕ) := (witnesses p).1
def testN (p : ℕ) := (witnesses p).2.1
def costN (p : ℕ) := (witnesses p).2.2.1
def lowN (p : ℕ) := (witnesses p).2.2.2

def sumUp (n : ℕ) : ℕ :=
  if n < 33 then
    if n < 17 then
      if n < 9 then
        if n < 5 then
          if n < 3 then
            if n < 2 then
              (100000000)
            else
              (39685027)
          else
            if n < 4 then
              (23112043)
            else
              (15749014)
        else
          if n < 7 then
            if n < 6 then
              (11696071)
            else
              (9172021)
          else
            if n < 8 then
              (7467971)
            else
              (6250000)
      else
        if n < 13 then
          if n < 11 then
            if n < 10 then
              (5341666)
            else
              (4641589)
          else
            if n < 12 then
              (4087676)
            else
              (3639919)
        else
          if n < 15 then
            if n < 14 then
              (3271465)
            else
              (2963667)
          else
            if n < 16 then
              (2703201)
            else
              (2480315)
    else
      if n < 25 then
        if n < 21 then
          if n < 19 then
            if n < 18 then
              (2287713)
            else
              (2119842)
          else
            if n < 20 then
              (1972401)
            else
              (1842016)
        else
          if n < 23 then
            if n < 22 then
              (1726001)
            else
              (1622196)
          else
            if n < 24 then
              (1528843)
            else
              (1444503)
      else
        if n < 29 then
          if n < 27 then
            if n < 26 then
              (1367981)
            else
              (1298282)
          else
            if n < 28 then
              (1234568)
            else
              (1176132)
        else
          if n < 31 then
            if n < 30 then
              (1122370)
            else
              (1072766)
          else
            if n < 32 then
              (1026876)
            else
              (984314)
  else
    if n < 49 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then
              (944746)
            else
              (907880)
          else
            if n < 36 then
              (873460)
            else
              (841260)
        else
          if n < 39 then
            if n < 38 then
              (811082)
            else
              (782748)
          else
            if n < 40 then
              (756103)
            else
              (731005)
      else
        if n < 45 then
          if n < 43 then
            if n < 42 then
              (707330)
            else
              (684964)
          else
            if n < 44 then
              (663808)
            else
              (643769)
        else
          if n < 47 then
            if n < 46 then
              (624765)
            else
              (606722)
          else
            if n < 48 then
              (589572)
            else
              (573252)
    else
      if n < 57 then
        if n < 53 then
          if n < 51 then
            if n < 50 then
              (557706)
            else
              (542884)
          else
            if n < 52 then
              (528738)
            else
              (515224)
        else
          if n < 55 then
            if n < 54 then
              (502303)
            else
              (489939)
          else
            if n < 56 then
              (478098)
            else
              (466749)
      else
        if n < 61 then
          if n < 59 then
            if n < 58 then
              (455863)
            else
              (445413)
          else
            if n < 60 then
              (435376)
            else
              (425728)
        else
          if n < 63 then
            if n < 62 then
              (416448)
            else
              (407516)
          else
            if n < 64 then
              (398914)
            else
              (390625)

end Runner
