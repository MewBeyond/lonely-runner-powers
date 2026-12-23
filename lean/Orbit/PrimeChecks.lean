import Orbit.PrimeData

noncomputable section
open Finset
namespace Runner

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Ntest (p v t : ℕ) :=
  (p-17)^4 * v^2 * 100000000^2 * (1000000+t)^3 <
    t^2 * (1000000-t) * (p-1)^4 * (100000000^2-v^2)^2

abbrev LocalTests (p : ℕ) :=
  let v := upN p
  let c := costN p
  let t := testN p
  let e := lowN p
  v < 100000000 ∧ 100000000^9 ≤ p^4 * v^9 ∧
  0 < t ∧ t ≤ 130000 ∧ Ntest p v t ∧ Ntest p v 710000 ∧
  10000 ≤ c ∧ (100000000+v)*10000^2 < (100000000-v)*c^2 ∧
  e < 100000000 ∧ p^4 * e^3 ≤ 100000000^3

lemma tests : ∀ p ∈ small, LocalTests p := by decide +kernel

lemma costs : ∏ p ∈ small, costN p ≤ 2^20 * (10000:ℕ)^97 := by decide +kernel

lemma wastes : (∑ p ∈ small, testN p ^ 3) * 100 < 7 * (1000000:ℕ)^3 := by
  decide +kernel

lemma densities : 4 * (∏ p ∈ small, p) ≤ 45 * ∏ p ∈ small, (p-1) := by decide +kernel

lemma corrections :
    (∏ p ∈ small, (100000000-lowN p)) * 360288439 * 10000 <
      10447 * (100000000:ℕ)^98 := by decide +kernel

lemma psums : ∀ i ∈ range 64, 100000000^3 ≤ (i+1)^4 * sumUp (i+1)^3 := by
  decide +kernel

lemma ptot : ∑ i ∈ range 64, sumUp (i+1) = 285288439 := by decide +kernel

end Runner
