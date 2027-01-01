import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace TripodOrdinary

variable {R : Type*} [CommRing R]

/-- The single-cell identity behind the ordinary tripod rectangle sum. -/
theorem fourCorners (a x y z u v : R)
    (hu : (1+x)*u = 1) (hv : (1+y)*v = 1) :
    a - ((1-z)*a*u) - ((1-z)*a*v) + ((1-z)*(1-x*y)*a*u*v) = z*a := by
  calc
    _ = (a*((1+x)*(1+y) - (1-z)*(1+y) - (1-z)*(1+x) + (1-z)*(1-x*y)))*u*v := by
      rw [show (a*((1+x)*(1+y) - (1-z)*(1+y) - (1-z)*(1+x) + (1-z)*(1-x*y)))*u*v =
        a*((1+x)*u)*((1+y)*v) - (1-z)*a*u*((1+y)*v) -
          (1-z)*a*v*((1+x)*u) + (1-z)*(1-x*y)*a*u*v by ring]
      rw [hu, hv]
      ring
    _ = z*a*((1+x)*u)*((1+y)*v) := by ring
    _ = z*a := by rw [hu, hv, mul_one, mul_one]

theorem sumDifferences (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ range k, (f i - f (i+1))) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

theorem rectangle (k l : ℕ) (a : ℕ → ℕ → R) :
    (∑ m ∈ range k, ∑ n ∈ range l,
      (a m n - a (m+1) n - a m (n+1) + a (m+1) (n+1))) =
      a 0 0 - a k 0 - a 0 l + a k l := by
  calc
    _ = ∑ m ∈ range k, (∑ n ∈ range l,
      ((a m n-a (m+1) n)-(a m (n+1)-a (m+1) (n+1)))) := by
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro n _
      ring
    _ = ∑ m ∈ range k, ((a m 0-a (m+1) 0)-(a m l-a (m+1) l)) := by
      apply sum_congr rfl
      intro m _
      exact sumDifferences (fun n => a m n-a (m+1) n) l
    _ = _ := by
      rw [sum_sub_distrib, sumDifferences (fun m => a m 0), sumDifferences (fun m => a m l)]
      ring

def minusProd (q : R) (k : ℕ) : R := ∏ j ∈ range k, (1-q^(j+1))

def plusProd (q : R) (k : ℕ) : R := ∏ j ∈ range k, (1+q^(j+1))

def invProd (g : ℕ → R) (k : ℕ) : R := ∏ j ∈ range k, g (j+1)

def arrayVal (q : R) (g : ℕ → R) (m n : ℕ) : R :=
  minusProd q (m+n) * invProd g m * invProd g n

theorem plus_mul_inv (q : R) (g : ℕ → R)
    (hg : ∀ j, (1+q^(j+1))*g (j+1) = 1) (k : ℕ) :
    plusProd q k * invProd g k = 1 := by
  unfold plusProd invProd
  rw [← prod_mul_distrib]
  exact prod_eq_one (fun j _ => hg j)

theorem array_difference (q : R) (g : ℕ → R)
    (hg : ∀ j, (1+q^(j+1))*g (j+1) = 1) (m n : ℕ) :
    arrayVal q g m n - arrayVal q g (m+1) n - arrayVal q g m (n+1) +
      arrayVal q g (m+1) (n+1) = q^(m+n+1)*arrayVal q g m n := by
  let a := arrayVal q g m n
  let x := q^(m+1)
  let y := q^(n+1)
  let z := q^(m+n+1)
  let u := g (m+1)
  let v := g (n+1)
  have hb : arrayVal q g (m+1) n = (1-z)*a*u := by
    dsimp [z, a, u, arrayVal]
    rw [show m+1+n = m+n+1 by omega]
    unfold minusProd invProd
    rw [prod_range_succ _ (m+n), prod_range_succ _ m]
    ring
  have hc : arrayVal q g m (n+1) = (1-z)*a*v := by
    dsimp [z, a, v, arrayVal]
    rw [show m+(n+1) = m+n+1 by omega]
    unfold minusProd invProd
    rw [prod_range_succ _ (m+n), prod_range_succ _ n]
    ring
  have hd : arrayVal q g (m+1) (n+1) = (1-z)*(1-x*y)*a*u*v := by
    dsimp [z, x, y, a, u, v, arrayVal]
    rw [show m+1+(n+1) = (m+n+1)+1 by omega]
    unfold minusProd invProd
    rw [prod_range_succ _ (m+n+1), prod_range_succ _ (m+n),
      prod_range_succ _ m, prod_range_succ _ n, ← pow_add,
      show m+1+(n+1) = (m+n+1)+1 by omega]
    ring
  rw [hb, hc, hd]
  exact fourCorners a x y z u v (hg m) (hg n)

theorem rectangleIdentity (q : R) (g : ℕ → R)
    (hg : ∀ j, (1+q^(j+1))*g (j+1) = 1) (k : ℕ) :
    q*(∑ m ∈ range k, ∑ n ∈ range k, q^(m+n)*arrayVal q g m n) =
      1-2*minusProd q k*invProd g k+minusProd q (2*k)*invProd g k^2 := by
  calc
    _ = ∑ m ∈ range k, ∑ n ∈ range k,
      (arrayVal q g m n - arrayVal q g (m+1) n -
        arrayVal q g m (n+1) + arrayVal q g (m+1) (n+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      rw [array_difference q g hg, pow_succ]
      ring
    _ = _ := by
      rw [rectangle]
      simp only [arrayVal, Nat.zero_add, Nat.add_zero, minusProd, invProd, range_zero,
        prod_empty, mul_one, two_mul]
      rw [show k+k = k*2 by omega, mul_comm k 2]
      ring

theorem prod_range_pairs (f : ℕ → R) (k : ℕ) :
    (∏ j ∈ range (2*k), f j) = ∏ j ∈ range k, f (2*j) * f (2*j+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, prod_range_succ, prod_range_succ, ih,
      prod_range_succ]
    ring

def evenProd (q : R) (k : ℕ) : R := ∏ j ∈ range k, (1 - q^(2*(j+1)))

def thetaProd (q : R) (k : ℕ) : R :=
  ∏ j ∈ range k, (1 - q^(2*(j+1))) * (1 - q^(2*j+1))^2

theorem minus_mul_plus (q : R) (k : ℕ) :
    minusProd q k * plusProd q k = evenProd q k := by
  rw [minusProd, plusProd, evenProd, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [show 2*(j+1) = (j+1)+(j+1) by omega, pow_add q (j+1) (j+1)]
  ring

theorem theta_numerator (q : R) (k : ℕ) :
    minusProd q (2*k)^2 = evenProd q k * thetaProd q k := by
  rw [minusProd, prod_range_pairs, evenProd, thetaProd, pow_two, ← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [show 2*j+1+1 = 2*(j+1) by omega]
  ring

end TripodOrdinary
