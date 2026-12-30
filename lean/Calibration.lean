import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Calibration
open Real

theorem hamming_factor (v x t u : ℝ) (hv : 0 < v) (ht : 0 < t)
    (h : 2*t*x = v*(1-2*u)) :
    4*(v*t*(2*x)^2/4)/v^3 = (1-2*u)^2/t := by
  have hh := congrArg (fun z => z^2) h
  field_simp
  linarith

theorem corrected_site (c b t y A B : ℝ) (h : c+b=A)
    (hd : t ≤ b) (h0 : 0 ≤ y*B) (h1 : y*B ≤ b-t) :
    |c+y*B-(A-t)| ≤ b-t := by
  rw [abs_le]
  constructor <;> linarith

theorem root_stability (x y c d : ℝ) (hx : 0 ≤ x) (hc : 0 < c)
    (hy : c ≤ y) (hd : |x^3-y^3| ≤ d) :
    |x-y| ≤ d/c^2 := by
  have hp : 0 ≤ y := by linarith
  have hb : c^2 ≤ x^2+x*y+y^2 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ |x-y| *(x^2+x*y+y^2) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = |x^3-y^3| := by
      rw [← abs_of_nonneg (show 0 ≤ x^2+x*y+y^2 by positivity),← abs_mul]
      congr 1
      ring
    _ ≤ _ := hd

theorem inverse_symbol (z s h κ : ℂ) (hs : s ≠ 0) (hh : 3-h ≠ 0)
    (hq : z*(κ-s+z)*(2*s-z) ≠ 0) :
    (-(s^2)*(3-h)/(z*(κ-s+z)*(2*s-z))) *
      (-(z*(κ-s+z)*(2*s-z))/(s^2*(3-h)))=1 := by
  generalize z*(κ-s+z)*(2*s-z) = D at *
  generalize 3-h = E at *
  field_simp

theorem cube_pole (z : ℂ) (hz : 3*z ≠ 1) :
    (z-1/3)*(1/(3*z-1))=1/3 := by
  rw [← mul_div_assoc,div_eq_iff (sub_ne_zero.mpr hz)]
  ring

theorem reciprocal_balance (x : ℝ) :
    x/3+3*(x/6) = x-x/6 := by ring

theorem exponent_check (a : ℝ) (ha : 1 < a) (hb : a < 2) :
    let η := (2-a)/100
    0 < η ∧ η < 1/100 ∧ η < (2-a)/80 ∧
    η < 1/28-2*η ∧ η < 1/12-2*η ∧ η < 1/9-3*η ∧
    1/5 < 1/3-η := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem normalized_value (κ s : ℂ) (hs : s ≠ 0) (hk : κ ≠ 0) :
    -s/(s*(κ-s+s)) = -1/κ := by
  rw [sub_add_cancel]
  field_simp

#print axioms normalized_value
#print axioms hamming_factor
#print axioms corrected_site
#print axioms root_stability
#print axioms inverse_symbol
#print axioms cube_pole
#print axioms reciprocal_balance
#print axioms exponent_check
end Calibration
