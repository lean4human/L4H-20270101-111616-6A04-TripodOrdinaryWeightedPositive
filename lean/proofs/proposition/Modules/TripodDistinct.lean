import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Basic

open Finset
open scoped BigOperators

namespace TripodOrdinary

private def partWeight (s : Finset ℕ) : ℕ := ∑ j ∈ s, (j+1)

private theorem coeffPlusProd (k n : ℕ) :
    PowerSeries.coeff n (∏ j ∈ range k, (1+(PowerSeries.X : PowerSeries ℤ)^(j+1))) =
      (((range k).powerset.filter (fun s => n = partWeight s)).card : ℤ) := by
  calc
    _ = ∑ s ∈ (range k).powerset, (if n = partWeight s then (1 : ℤ) else 0) := by
      rw [Finset.prod_one_add, map_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow]
      rfl
    _ = ∑ s ∈ (range k).powerset.filter (fun s => n = partWeight s), (1 : ℤ) := by
      rw [Finset.sum_filter]
    _ = _ := by simp

theorem coeff_plusProd_nonneg (k n : ℕ) :
    0 ≤ PowerSeries.coeff n (∏ j ∈ range k, (1+(PowerSeries.X : PowerSeries ℤ)^(j+1))) := by
  rw [coeffPlusProd]
  omega

/-- The five tails describe partitions obtained by adjoining a part of size at least four. -/
theorem coeff_plusProd_ge_five (k n : ℕ) (hn : 7 ≤ n) (hk : n ≤ k) :
    5 ≤ PowerSeries.coeff n (∏ j ∈ range k, (1+(PowerSeries.X : PowerSeries ℤ)^(j+1))) := by
  let tails : Finset (Finset ℕ) := {∅, {0}, {1}, {2}, {0, 1}}
  have hcard : tails.card = 5 := by decide
  have hsmall (s : Finset ℕ) (hs : s ∈ tails) : s ⊆ range 3 := by
    simp only [tails, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
  have hweight (s : Finset ℕ) (hs : s ∈ tails) : partWeight s ≤ 3 := by
    simp only [tails, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
  let largeIndex (s : Finset ℕ) := n-partWeight s-1
  let parts (s : Finset ℕ) := insert (largeIndex s) s
  have hlarge (s : Finset ℕ) (hs : s ∈ tails) : 3 ≤ largeIndex s := by
    have h := hweight s hs
    dsimp [largeIndex]
    omega
  have hfilter (s : Finset ℕ) (hs : s ∈ tails) :
      (parts s).filter (fun j => j < 3) = s := by
    ext j
    have hl := hlarge s hs
    have hsmallj : j ∈ s → j < 3 := fun hj => mem_range.mp (hsmall s hs hj)
    simp only [parts, mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hj, hlt⟩
      · omega
      · exact hj
    · intro hj
      exact ⟨Or.inr hj, hsmallj hj⟩
  have hinj : Set.InjOn parts (↑tails : Set (Finset ℕ)) := by
    intro s hs t ht he
    have hf := congrArg (fun u : Finset ℕ => u.filter (fun j => j < 3)) he
    rwa [hfilter s hs, hfilter t ht] at hf
  have hsub :
      tails.image parts ⊆ (range k).powerset.filter (fun s => n = partWeight s) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    have hl := hlarge s hs
    have hw := hweight s hs
    have hsnot : largeIndex s ∉ s := by
      intro hslarge
      have hlt := mem_range.mp (hsmall s hs hslarge)
      omega
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro j hj
      apply mem_range.mpr
      rcases mem_insert.mp hj with rfl | hj
      · dsimp [largeIndex]
        omega
      · have hlt := mem_range.mp (hsmall s hs hj)
        omega
    · unfold partWeight parts
      rw [sum_insert hsnot]
      change n = largeIndex s + 1 + partWeight s
      dsimp [largeIndex]
      omega
  have hbound := card_le_card hsub
  rw [card_image_of_injOn hinj, hcard] at hbound
  rw [coeffPlusProd]
  omega

end TripodOrdinary
