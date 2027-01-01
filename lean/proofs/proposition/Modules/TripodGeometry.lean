import Target
import TripodFinite
import Mathlib.RingTheory.Ideal.Quotient.Basic

open scoped BigOperators
open Finset PowerSeries

namespace TripodOrdinary

theorem geometric_inverse (s : ℤ) (d : ℕ) (hd : 0 < d) :
    (1 - C s * (X : PowerSeries ℤ)^d) * tripodGeometric s d = 1 := by
  ext t
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul']
  simp only [tripodGeometric, coeff_mk, coeff_one]
  by_cases htd : d ≤ t
  · have h0 : t ≠ 0 := by omega
    have hdvd := Nat.dvd_sub_iff_left htd (Nat.dvd_refl d)
    have hdiv := Nat.div_eq_sub_div hd htd
    by_cases h : d ∣ t
    · simp [htd, h0, h, hdvd, hdiv, pow_succ, mul_comm]
    · simp [htd, h0, h, hdvd]
  · by_cases ht : t = 0
    · subst t
      simp [htd]
    · have hnd : ¬ d ∣ t := fun h => htd (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) h)
      simp [htd, ht, hnd]

theorem positive_inverse (d : ℕ) (hd : 0 < d) :
    (1 + (X : PowerSeries ℤ)^d) * tripodGeometric (-1) d = 1 := by
  simpa using geometric_inverse (-1) d hd

theorem negative_inverse (d : ℕ) (hd : 0 < d) :
    (1 - (X : PowerSeries ℤ)^d) * tripodGeometric 1 d = 1 := by
  simpa using geometric_inverse 1 d hd

abbrev Series := PowerSeries ℤ

noncomputable def cut (k : ℕ) : Ideal Series := Ideal.span {(X : Series)^k}

noncomputable def project (k : ℕ) : Series →+* Series ⧸ cut k :=
  Ideal.Quotient.mk (cut k)

theorem projects_equal (k : ℕ) (f g : Series) :
    project k f = project k g ↔ ∀ n < k, coeff n f = coeff n g := by
  rw [project, Ideal.Quotient.mk_eq_mk_iff_sub_mem, cut, Ideal.mem_span_singleton,
    X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem high_power (k j : ℕ) (h : k ≤ j) :
    project k ((X : Series)^j) = 0 := by
  rw [← map_zero (project k), projects_equal]
  intro n hn
  simp [coeff_X_pow, show n ≠ j by omega]

theorem high_geometric (k j : ℕ) (s : ℤ) (hj : 0 < j) (h : k ≤ j) :
    project k (tripodGeometric s j) = 1 := by
  have he := congrArg (project k) (geometric_inverse s j hj)
  simpa [high_power k j h] using he

theorem project_stable (k a b : ℕ) (ha : k ≤ a+1) (hab : a ≤ b) :
    project k (minusProd (X : Series) b) = project k (minusProd (X : Series) a) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold minusProd at *
    rw [Nat.add_succ, prod_range_succ, map_mul, map_sub, map_one,
      high_power k (a+t+1) (by omega), sub_zero, mul_one, ih]

end TripodOrdinary
