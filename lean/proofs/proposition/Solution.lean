-- trureturing-ref: cfcacc77d0736d270649006d446e99c61bcd4a4a
import Target
import TripodReduction
import TripodDistinct
import TripodBoundary
import TripodSmall

theorem wishpool_solution : wishpool_target_prop := by
  intro d
  rw [TripodOrdinary.weighted_closed]
  by_cases hsmall : d + 1 ≤ 6
  · exact le_of_lt (TripodOrdinary.small_coeff_positive (d+1) (by omega) hsmall)
  · have hH := TripodOrdinary.coeff_plusProd_ge_five (d+1) (d+1) (by omega) le_rfl
    have hP := TripodOrdinary.pentagonalProductCoeff_le_one (d+1) (d+1) le_rfl
    have hT := TripodOrdinary.thetaProductCoeff_ge_neg_two (d+1) (d+1) le_rfl
    change 5 ≤ PowerSeries.coeff (d+1)
      (TripodOrdinary.plusProd (PowerSeries.X : PowerSeries ℤ) (d+1)) at hH
    rw [map_add, map_sub,
      show (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) by norm_num, PowerSeries.coeff_C_mul]
    omega
