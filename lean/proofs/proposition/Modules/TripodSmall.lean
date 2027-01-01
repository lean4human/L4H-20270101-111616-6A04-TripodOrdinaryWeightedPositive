import TripodFinite
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum

open Finset PowerSeries
open scoped BigOperators

namespace TripodOrdinary

private theorem coeff_mul_add_power (f : PowerSeries ℤ) (n j : ℕ) :
    coeff n (f * (1 + X^j)) = coeff n f + if j ≤ n then coeff (n-j) f else 0 := by
  rw [mul_add, map_add, mul_one, coeff_mul_X_pow']

private theorem coeff_mul_sub_power (f : PowerSeries ℤ) (n j : ℕ) :
    coeff n (f * (1 - X^j)) = coeff n f - if j ≤ n then coeff (n-j) f else 0 := by
  rw [mul_sub, map_sub, mul_one, coeff_mul_X_pow']

private theorem square_sub_power (j : ℕ) :
    (1-(X : PowerSeries ℤ)^j)^2 = (1-X^j)*(1-X^j) := pow_two _

private theorem coeff_mul_add_X (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (f*(1+X)) = coeff n f + if 1 ≤ n then coeff (n-1) f else 0 := by
  simpa only [pow_one] using coeff_mul_add_power f n 1

private theorem coeff_mul_sub_X (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (f*(1-X)) = coeff n f - if 1 ≤ n then coeff (n-1) f else 0 := by
  simpa only [pow_one] using coeff_mul_sub_power f n 1

theorem small_coeff_positive (n : ℕ) (hn : 1 ≤ n) (h6 : n ≤ 6) :
    0 < coeff n (plusProd (X : PowerSeries ℤ) n - 2 * minusProd X n + thetaProd X n) := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [map_add, map_sub, show (2 : PowerSeries ℤ) = C (2 : ℤ) by norm_num, coeff_C_mul]
    norm_num [plusProd, minusProd, thetaProd, Finset.prod_range_succ, square_sub_power,
      ← mul_assoc, coeff_mul_add_power, coeff_mul_sub_power, coeff_mul_add_X,
      coeff_mul_sub_X, coeff_one, coeff_X]

end TripodOrdinary
