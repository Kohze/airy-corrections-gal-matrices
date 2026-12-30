import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace BinaryCost
open Real Finset

/-- p,q are probabilities and r and t are their geometric means.
    The variables u,v are the two off-diagonal square roots. -/
theorem tangent_identity (p q r t u v : ℝ)
    (ht : t^2=q*(1-q)) (hpq : u^2=p*(1-q)) (hqp : v^2=q*(1-p))
    (huv : u*v = r*t) :
    t*(2*t-2*r)+(1-2*q)*(p-q)=(u-v)^2 := by
  linarith

theorem difference (p q u v : ℝ) (hu : u^2=p*(1-q)) (hv : v^2=q*(1-p)) :
    p-q=(u-v)*(u+v) := by
  linarith

theorem secant_cost (p q u v t : ℝ) (ht : t^2=q*(1-q)) (ht0 : 0 ≤ t)
    (hu : u^2=p*(1-q)) (hv : v^2=q*(1-p)) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    t*(u+v)^2 ≤ 4*t^3 + |p-q| := by
  have h1 : |1-2*q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 := le_trans (le_abs_self ((p-q)*(1-2*q))) (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1 : |(p-q)*(1-2*q)| ≤ |p-q|)
  have ht1 : t ≤ 1/2 := by nlinarith [sq_nonneg (q-1/2)]
  have he : (u+v)^2 ≤ 4*t^2+2*|p-q| := by linarith [sq_nonneg (u-v)]
  linarith [mul_le_mul_of_nonneg_left he ht0, mul_le_mul_of_nonneg_right ht1 (abs_nonneg (p-q))]

theorem dual_estimate (p q u v t z a : ℝ) (ha : 0 < a) (ht : 0 < t)
    (h : p-q=(u-v)*(u+v)) (hb : t*(u+v)^2 ≤ 4*t^3+|p-q|) :
    2*z*(p-q)-z^2*(4*t^3+|p-q|)/a ≤ a*(u-v)^2/t := by
  have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg z) ht.le)
  rw [h] at *
  field_simp
  nlinarith only [hh,sq_nonneg (a*(u-v)-z*t*(u+v))]

theorem strong_cost (p q u v t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (h : p-q=(u-v)*(u+v)) (hb : (u+v)^2 ≤ 1) :
    2*(p-q)^2 ≤ (u-v)^2/t := by
  rw [le_div_iff₀ ht, h, mul_pow]
  have h1 : (u+v)^2*t ≤ 1/2 :=
    (mul_le_of_le_one_left ht.le hb).trans ht1
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (u-v))]

theorem coefficient (a t l : ℝ) (ha : 0 < a) (ht : 0 < t) :
    let k := a*l/(4*t)
    k*(t^2*l)=a*t*l^2/4 ∧ k^2*(4*t^3)/a=a*t*l^2/4 := by
  dsimp
  constructor <;> field_simp

theorem average_gap {ι : Type} (s : Finset ι) (P p r : ι → ℝ)
    (a t q : ℝ) (hp : ∑ i ∈ s, P i = 1) (hq : ∑ i ∈ s, P i*p i=q) :
    ∑ i ∈ s, P i*(2*t+a*(p i-q)-2*r i) = 2*t-∑ i ∈ s, P i*(2*r i) := by
  calc
    _ = (∑ i ∈ s, P i)*(2*t-a*q)+a*(∑ i ∈ s, P i*p i)-∑ i ∈ s, P i*(2*r i) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hp,hq]; ring

#print axioms tangent_identity
#print axioms difference
#print axioms secant_cost
#print axioms dual_estimate
#print axioms strong_cost
#print axioms coefficient
#print axioms average_gap
end BinaryCost
