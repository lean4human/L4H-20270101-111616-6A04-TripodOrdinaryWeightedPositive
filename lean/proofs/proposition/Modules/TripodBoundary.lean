import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TripodFinite
import D5.S3.Arith.ModularForms.WeightedJacobiSpecialization

open Filter Finset PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace TripodOrdinary

private theorem coeff_mul_high_factor {R : Type*} [CommRing R]
    (f : PowerSeries R) (n j : ℕ) (h : n < j) :
    coeff n (f * (1 - X ^ j)) = coeff n f := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ite_eq_right (not_le_of_gt h), sub_zero]

private theorem pentagonalProductCoeff_stable (n k l : ℕ) (hn : n ≤ k) (hk : k ≤ l) :
    coeff n (∏ i ∈ range l, (1 - X ^ (i + 1) : PowerSeries ℤ)) =
      coeff n (∏ i ∈ range k, (1 - X ^ (i + 1) : PowerSeries ℤ)) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ, prod_range_succ, coeff_mul_high_factor _ n (k + extra + 1) (by omega), ih]

/-- A sufficiently long finite Euler product already has its pentagonal coefficient. -/
theorem pentagonalProductCoeff_eq (n k : ℕ) (h : n ≤ k) :
    coeff n (minusProd (X : PowerSeries ℤ) k) =
      coeff n (pentagonalSeries ℤ) := by
  have he := tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ n)
  obtain ⟨l, hl⟩ := eventually_atTop.mp he
  exact (pentagonalProductCoeff_stable n k (max l k) h (le_max_right _ _)).symm.trans
    (hl _ (le_max_left _ _))

/-- Each coefficient of the Euler product is at most one. -/
theorem pentagonalProductCoeff_le_one (n k : ℕ) (h : n ≤ k) :
    coeff n (minusProd (X : PowerSeries ℤ) k) ≤ 1 := by
  rw [pentagonalProductCoeff_eq n k h]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨j, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    rcases neg_one_pow_eq_or ℤ j.natAbs with hj | hj <;> omega
  · rw [coeff_pentagonalSeries_eq_zero ℤ hn]
    omega

private theorem thetaProductCoeff_stable (n k l : ℕ) (hn : n ≤ k) (hk : k ≤ l) :
    coeff n (thetaProd (X : PowerSeries ℤ) l) = coeff n (thetaProd (X : PowerSeries ℤ) k) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction extra with
  | zero => rfl
  | succ extra ih =>
    simp only [thetaProd] at ih ⊢
    rw [Nat.add_succ, prod_range_succ, pow_two, ← mul_assoc, ← mul_assoc,
      coeff_mul_high_factor _ n (2 * (k + extra) + 1) (by omega),
      coeff_mul_high_factor _ n (2 * (k + extra) + 1) (by omega),
      coeff_mul_high_factor _ n (2 * (k + extra + 1)) (by omega), ih]

open D5.S3.Arith.ModularForms.WeightedJacobiSpecialization

private local instance : UniformSpace ℚ := ⊥
private local instance : DiscreteUniformity ℚ := ⟨rfl⟩

private theorem thetaProduct_map (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (thetaProd (X : PowerSeries ℤ) k) = finiteProduct 0 1 k := by
  simp only [thetaProd, finiteProduct, map_prod, map_mul, map_sub, map_one, map_pow,
    PowerSeries.map_X, zero_add, add_zero, prod_mul_distrib, Finset.prod_pow]
  ring

/-- The Jacobi limit computes an integer product coefficient after the cutoff. -/
theorem thetaProductCoeff_cast_eq (n k : ℕ) (h : n ≤ k) :
    (coeff (R := ℤ) n (thetaProd (X : PowerSeries ℤ) k) : ℚ) = coeff n (J 0 1) := by
  have hj := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mp
    (tendsto_finiteProduct 0 1) n
  have hc : Tendsto (fun l => coeff n (finiteProduct 0 1 l)) atTop
      (nhds (coeff (R := ℤ) n (thetaProd (X : PowerSeries ℤ) k) : ℚ)) := by
    apply tendsto_atTop_of_eventually_const (i₀ := k)
    intro l hl
    rw [← thetaProduct_map, coeff_map, thetaProductCoeff_stable n k l h hl]
    rfl
  exact tendsto_nhds_unique hc hj

private theorem weightedExponent_square (j : ℤ) :
    weightedExponent 0 1 j = j.natAbs ^ 2 := by
  have hj := twice_weightedExponent 0 1 j
  have hs : ((j.natAbs : ℕ) : ℤ) ^ 2 = j ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  have hm : (2 : ℤ) * (weightedExponent 0 1 j : ℤ) = 2 * j ^ 2 :=
    hj.trans (by ring)
  have he : (weightedExponent 0 1 j : ℤ) = (j.natAbs : ℤ) ^ 2 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [hm, hs]
  exact_mod_cast he

private def thetaTerm (n : ℕ) (j : ℤ) : ℚ :=
  if j.natAbs ^ 2 = n then (-1 : ℚ) ^ j.natAbs else 0

private theorem hasSum_thetaTerm (n : ℕ) :
    HasSum (thetaTerm n) (coeff n (J 0 1)) := by
  have h := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mp (hasSum_J 0 1) n
  convert h using 1
  funext j
  rw [thetaTerm, coeff_C_mul, coeff_X_pow, weightedExponent_square]
  by_cases hroot : j.natAbs ^ 2 = n
  · rw [ite_eq_left hroot, ite_eq_left hroot.symm, mul_one]
  · rw [ite_eq_right hroot, ite_eq_right (Ne.symm hroot), mul_zero]

private theorem thetaCoeff_eq_sum (n : ℕ) (s : Finset ℤ)
    (hs : ∀ j, j.natAbs ^ 2 = n → j ∈ s) :
    coeff n (J 0 1) = ∑ j ∈ s, thetaTerm n j :=
  (hasSum_thetaTerm n).unique <| hasSum_sum_of_ne_finset_zero fun j hj => by
    exact ite_eq_right (fun he => hj (hs j he))

/-- The product has vanishing coefficient away from the squares. -/
theorem thetaProductCoeff_eq_zero (n k : ℕ) (h : n ≤ k)
    (hn : ¬ ∃ r : ℕ, r ^ 2 = n) :
    coeff n (thetaProd (X : PowerSeries ℤ) k) = 0 := by
  have e := thetaProductCoeff_cast_eq n k h
  rw [thetaCoeff_eq_sum n ∅ (fun j hj => (hn ⟨j.natAbs, hj⟩).elim), sum_empty] at e
  exact_mod_cast e

/-- A positive square receives one term from each of its two integer roots. -/
theorem thetaProductCoeff_at_square (r k : ℕ) (hr : 0 < r) (h : r ^ 2 ≤ k) :
    coeff (r ^ 2) (thetaProd (X : PowerSeries ℤ) k) = 2 * (-1 : ℤ) ^ r := by
  have e := thetaProductCoeff_cast_eq (r ^ 2) k h
  have hs (j : ℤ) (hj : j.natAbs ^ 2 = r ^ 2) : j ∈ ({(r : ℤ), -(r : ℤ)} : Finset ℤ) := by
    have ha : j.natAbs = r := Nat.pow_left_injective (n := 2) (by decide) hj
    rw [← Int.natAbs_natCast r, Int.natAbs_eq_natAbs_iff] at ha
    simpa only [mem_insert, mem_singleton] using ha
  have hne : (r : ℤ) ∉ ({-(r : ℤ)} : Finset ℤ) := by
    simp only [mem_singleton]
    omega
  rw [thetaCoeff_eq_sum (r ^ 2) _ hs, sum_insert hne, sum_singleton] at e
  simp only [thetaTerm, Int.natAbs_natCast, Int.natAbs_neg, ite_true] at e
  have e' : (coeff (R := ℤ) (r ^ 2) (thetaProd (X : PowerSeries ℤ) k) : ℚ) = 2 * (-1 : ℚ) ^ r := by
    simpa only [two_mul] using e
  exact_mod_cast e'

theorem thetaProductCoeff_at_zero (k : ℕ) : coeff 0 (thetaProd (X : PowerSeries ℤ) k) = 1 := by
  simp only [thetaProd, coeff_zero_eq_constantCoeff, map_prod, map_mul, map_sub,
    map_pow, map_one, constantCoeff_X]
  apply prod_eq_one
  intro i _
  have he : 2 * (i + 1) ≠ 0 := by omega
  have ho : 2 * i + 1 ≠ 0 := by omega
  rw [zero_pow he, zero_pow ho]
  simp

/-- Each square-theta coefficient is bounded below by minus two. -/
theorem thetaProductCoeff_ge_neg_two (n k : ℕ) (h : n ≤ k) :
    -2 ≤ coeff n (thetaProd (X : PowerSeries ℤ) k) := by
  by_cases hn : ∃ r : ℕ, r ^ 2 = n
  · obtain ⟨r, rfl⟩ := hn
    cases r with
    | zero =>
      rw [zero_pow (by decide : 2 ≠ 0), thetaProductCoeff_at_zero]
      omega
    | succ r =>
      rw [thetaProductCoeff_at_square _ _ (by omega) h]
      rcases neg_one_pow_eq_or ℤ (r + 1) with hr | hr <;> rw [hr] <;> omega
  · rw [thetaProductCoeff_eq_zero n k h hn]
    omega

end TripodOrdinary
