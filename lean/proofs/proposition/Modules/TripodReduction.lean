import TripodGeometry

open scoped BigOperators
open Finset PowerSeries

namespace TripodOrdinary

private noncomputable abbrev q : Series := X

theorem cancelTower (K s : ℕ) (hs : s ≤ K) :
    project (K+1) (minusProd q K *
      (∏ j ∈ range K, tripodGeometric 1 (s+j+1))) =
      project (K+1) (minusProd q s) := by
  let π := project (K+1)
  change π (minusProd q K * _) = _
  have hsplit :
      minusProd q K = minusProd q s * ∏ j ∈ range (K-s), (1-q^(s+j+1)) := by
    unfold minusProd
    conv_lhs => rw [show K = s+(K-s) by omega, prod_range_add]
  have htower :
      (∏ j ∈ range K, π (tripodGeometric 1 (s+j+1))) =
        ∏ j ∈ range (K-s), π (tripodGeometric 1 (s+j+1)) := by
    exact eventually_constant_prod
      (fun j hj => high_geometric _ _ 1 (by omega) (by omega)) (by omega)
  rw [hsplit, map_mul, map_mul, map_prod, map_prod, htower, mul_assoc,
    ← prod_mul_distrib]
  have cancel : (∏ j ∈ range (K-s),
      π (1-q^(s+j+1)) * π (tripodGeometric 1 (s+j+1))) = 1 := by
    apply prod_eq_one
    intro j _
    rw [← map_mul, negative_inverse _ (by omega), map_one]
  rw [cancel, mul_one]

theorem project_weighted (K : ℕ) :
    project (K+1) (q * (evenProd q K *
      (∑ m ∈ range K, ∑ n ∈ range K,
        q^(m+n)*invProd (tripodGeometric (-1)) m*invProd (tripodGeometric (-1)) n*
          (∏ j ∈ range K, tripodGeometric 1 (m+n+j+1))))) =
      project (K+1) (plusProd q K *
        (q * ∑ m ∈ range K, ∑ n ∈ range K,
          q^(m+n)*arrayVal q (tripodGeometric (-1)) m n)) := by
  let π := project (K+1)
  let g := tripodGeometric (-1)
  let H := plusProd q K
  let P := minusProd q K
  let tail := fun s => ∏ j ∈ range K, tripodGeometric 1 (s+j+1)
  change π (q * (evenProd q K * (∑ m ∈ range K, ∑ n ∈ range K,
    q^(m+n)*invProd g m*invProd g n*tail (m+n)))) =
      π (H * (q * ∑ m ∈ range K, ∑ n ∈ range K, q^(m+n)*arrayVal q g m n))
  rw [← minus_mul_plus, ← mul_assoc q, ← mul_assoc H]
  simp only [mul_sum, map_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  let common := q^(m+n+1)*H*invProd g m*invProd g n
  calc
    _ = π (common * (P * tail (m+n))) := by
      congr 1
      unfold common P
      rw [pow_succ]
      ring
    _ = π (common * minusProd q (m+n)) := by
      by_cases h : m+n ≤ K
      · exact (map_mul π common _).trans
          ((congrArg (fun a => π common * a) (cancelTower K (m+n) h)).trans
            (map_mul π common _).symm)
      · have hz : π common = 0 := by
          have hm : π (q^(m+n+1)) = 0 := high_power (K+1) (m+n+1) (by omega)
          unfold common
          simp only [map_mul, hm, zero_mul]
        calc
          _ = π common * π (P * tail (m+n)) := map_mul π _ _
          _ = π common * π (minusProd q (m+n)) := by rw [hz, zero_mul, zero_mul]
          _ = _ := (map_mul π common _).symm
    _ = _ := by
      congr 1
      unfold common arrayVal
      rw [pow_succ]
      ring

theorem project_closed (K : ℕ) :
    project (K+1) (plusProd q K *
        (q * ∑ m ∈ range K, ∑ n ∈ range K,
          q^(m+n)*arrayVal q (tripodGeometric (-1)) m n)) =
    project (K+1) (plusProd q K - 2*minusProd q K + thetaProd q K) := by
  let π := project (K+1)
  let g := tripodGeometric (-1)
  let H := plusProd q K
  let P := minusProd q K
  let U := invProd g K
  have hHU : H*U = 1 := plus_mul_inv q g (fun j => positive_inverse (j+1) (by omega)) K
  have hHπ : π H * π U = 1 := by rw [← map_mul, hHU, map_one]
  have hPπ : π (minusProd q (2*K)) = π P :=
    project_stable (K+1) K (2*K) (by omega) (by omega)
  have hPU : π (P*U) = π (thetaProd q K) := by
    have hsq := congrArg π (theta_numerator q K)
    rw [← minus_mul_plus] at hsq
    simp only [map_pow, hPπ, map_mul] at hsq
    have hP : π P * π (invProd (tripodGeometric 1) K) = 1 := by
      rw [← map_mul]
      unfold P minusProd invProd
      rw [← prod_mul_distrib, prod_eq_one, map_one]
      intro j _
      exact negative_inverse (j+1) (by omega)
    have hunitP : IsUnit (π P) := IsUnit.of_mul_eq_one _ hP
    have hp : (π P) = π H * π (thetaProd q K) := by
      apply hunitP.mul_left_cancel
      calc
        π P * π P = (π P)^2 := by rw [pow_two]
        _ = _ := hsq.trans (mul_assoc _ _ _)
    rw [map_mul, hp]
    calc
      _ = π (thetaProd q K) * (π H * π U) := by ring
      _ = _ := by rw [hHπ, mul_one]
  change π (H * (q * ∑ m ∈ range K, ∑ n ∈ range K, q^(m+n)*arrayVal q g m n)) =
    π (H - 2*P + thetaProd q K)
  rw [rectangleIdentity q g (fun j => positive_inverse (j+1) (by omega))]
  change π (H * (1-2*P*U+minusProd q (2*K)*U^2)) = _
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_pow]
  rw [hPπ]
  have hlast : π P * π U = π (thetaProd q K) := by simpa using hPU
  calc
    _ = π H - 2*π P*(π H*π U) + (π P*π U)*(π H*π U) := by ring
    _ = _ := by rw [hHπ, mul_one, mul_one, hlast]

theorem weighted_closed (d : ℕ) :
    tripodWeightedCoeff 1 1 1 2 (-1) (-1) 1 d =
      coeff (d+1) (plusProd (X : Series) (d+1) - 2*minusProd X (d+1) + thetaProd X (d+1)) := by
  have h := (project_weighted (d+1)).trans (project_closed (d+1))
  have hc := (projects_equal _ _ _).mp h (d+1) (by omega)
  have hshift (f : Series) : coeff (d+1) (q * f) = coeff d f := by
    simpa only [q, pow_one] using (coeff_X_pow_mul f 1 d)
  rw [hshift] at hc
  simpa only [tripodWeightedCoeff, tripodTrunc, evenProd, invProd, q, one_mul] using hc

end TripodOrdinary
