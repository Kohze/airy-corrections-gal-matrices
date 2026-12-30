import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Transport
open Finset Real

theorem reflected_exponents (t y : ℝ) :
    let r := 1+t*y/2
    let d := (2-t/2)*y
    2*(1+y) = r+(1+d) ∧ 2*(1-y+t*y)=r+(1-(d-t*y)) := by
  dsimp
  constructor <;> ring

/-- At each matrix entry the original term is the geometric mean
    of the balanced and reflected terms. -/
theorem midpoint_form {ι : Type} (s : Finset ι) (A B C : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ A i) (hb : ∀ i ∈ s, 0 ≤ B i)
    (hc : ∀ i ∈ s, 0 ≤ C i) (he : ∀ i ∈ s, A i ^ 2 = B i * C i) :
    (∑ i ∈ s, A i)^2 ≤ (∑ i ∈ s, B i)*(∑ i ∈ s, C i) := by
  have hh := sum_mul_sq_le_sq_mul_sq s (fun i => √(B i)) (fun i => √(C i))
  have eb : ∑ i ∈ s, (√(B i))^2 = ∑ i ∈ s, B i :=
    sum_congr rfl fun i hi => sq_sqrt (hb i hi)
  have ec : ∑ i ∈ s, (√(C i))^2 = ∑ i ∈ s, C i :=
    sum_congr rfl fun i hi => sq_sqrt (hc i hi)
  have ea : ∑ i ∈ s, √(B i)*√(C i) = ∑ i ∈ s, A i := by
    apply sum_congr rfl
    intro i hi
    rw [← sqrt_mul (hb i hi),← he i hi,sqrt_sq (ha i hi)]
  rw [eb,ec,ea] at hh
  exact hh

theorem halfway (a b : ℝ) :
    ((a^3+b^3)/2)^2 ≤ (a^2+b^2)/2*((a^4+b^4)/2) := by
  nlinarith only [sq_nonneg (a*b*(a-b))]

theorem midpoint_scalar (x y m : ℝ)
    (h : m ≤ (1/3)*((x+y)/2)^2+(2/3)*((x^2+y^2)/2)) :
    m + (x-y)^2/12 ≤ (x^2+y^2)/2 := by linarith

theorem sum_midpoint {ι : Type} (s : Finset ι) (x y m : ι → ℝ)
    (hx : ∑ i ∈ s, x i ^ 2 = 1) (hy : ∑ i ∈ s, y i ^ 2 = 1)
    (hm : ∀ i ∈ s, m i + (x i - y i)^2/12 ≤ (x i ^ 2 + y i ^ 2)/2) :
    (∑ i ∈ s, m i) + (∑ i ∈ s, (x i - y i)^2)/12 ≤ 1 := by
  have H := sum_le_sum hm
  simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, hx, hy] at H
  linarith

theorem psd_midpoint (a b c : ℝ) (h : 0 ≤ a+b-2*c) :
    c ≤ (a+b+2*c)/4 := by linarith

/-- All bilinear forms are divided by the common norm bound. -/
theorem transported (original balanced reflected middle mass dist loss : ℝ)
    (ho : 1-loss ≤ original) (hl : loss ≤ 1)
    (hcs : original^2 ≤ balanced*reflected) (hr : reflected ≤ 1)
    (hb : 0 ≤ balanced) (hp : balanced ≤ middle)
    (hn : middle ≤ mass) (hu : mass + dist/12 ≤ 1) :
    dist ≤ 24*loss := by
  have h := mul_le_of_le_one_right hb hr
  nlinarith [sq_nonneg loss]

theorem derivative_entropy (Q q y B L W : ℝ) (hq : 0 < q)
    (hd : Q=q^2*y/2) :
    -2*Q/q^2*L + 2/q*(Q*W + q*y/2*B) = y*(B-(L-q*W)) := by
  rw [hd]
  field_simp
  ring

theorem escort (Z H W y : ℝ) (hy : 0 < y)
    (h : W=y*(H-Z)) (hw : 0 ≤ W) : Z ≤ H := by
  nlinarith

#print axioms reflected_exponents
#print axioms midpoint_form
#print axioms halfway
#print axioms midpoint_scalar
#print axioms sum_midpoint
#print axioms psd_midpoint
#print axioms transported
#print axioms derivative_entropy
#print axioms escort
end Transport
