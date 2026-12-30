import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Score
open Real Finset

theorem fiber (p f₀ f₁ : ℝ) :
    (1-p)*(0-p)*f₀+p*(1-p)*f₁ = p*(1-p)*(f₁-f₀) := by ring

theorem displacement (p m w L : ℝ) (hp : 0 < p) (hp1 : p < 1) (hm : 0 < m) :
    (L + log (m*p))/w - (L + log (m*(1-p)))/w =
    -log ((1-p)/p)/w := by
  have h := sub_pos.mpr hp1
  rw [log_mul hm.ne' hp.ne',log_mul hm.ne' h.ne',log_div h.ne' hp.ne']
  ring

theorem fiber_error (p f₀ f₁ d₀ d₁ h e : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h₀ : |f₁-f₀+h*d₀| ≤ e) (h₁ : |f₁-f₀+h*d₁| ≤ e) :
    |(1-p)*(0-p)*f₀+p*(1-p)*f₁+h*p*(1-p)*((1-p)*d₀+p*d₁)| ≤ p*(1-p)*e := by
  have hq := sub_nonneg.mpr hp1
  have hf : |(1-p)*(f₁-f₀+h*d₀)+p*(f₁-f₀+h*d₁)| ≤ e := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
    linarith [mul_le_mul_of_nonneg_left h₀ hq,mul_le_mul_of_nonneg_left h₁ hp]
  rw [show (1-p)*(0-p)*f₀+p*(1-p)*f₁+h*p*(1-p)*((1-p)*d₀+p*d₁) =
      p*(1-p)*((1-p)*(f₁-f₀+h*d₀)+p*(f₁-f₀+h*d₁)) by ring,
      abs_mul,abs_of_nonneg (mul_nonneg hp hq)]
  exact mul_le_mul_of_nonneg_left hf (mul_nonneg hp hq)

variable {Ω ι : Type}
def avg (s : Finset Ω) (P f : Ω → ℝ) := ∑ x ∈ s, P x * f x

theorem orthogonal_sum (s : Finset Ω) (P : Ω → ℝ) (X : ι → Ω → ℝ) (T : Finset ι)
    (ho : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → avg s P (fun x => X i x * X j x) = 0) :
    avg s P (fun x => (∑ i ∈ T, X i x)^2) =
    ∑ i ∈ T, avg s P (fun x => (X i x)^2) := by
  classical
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, avg s P (fun x => X i x * X j x) := by
      unfold avg
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      rw [mul_comm (X j x)]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single_of_mem i hi]
      · simp only [sq]
      · intro j hj hji
        exact ho i hi j hj (Ne.symm hji)

theorem martingale_cost (s : Finset Ω) (P M F : Ω → ℝ) (a b : ℝ)
    (hp : ∀ x ∈ s, 0 ≤ P x) (hm : avg s P (fun x => M x ^ 2) ≤ a)
    (hf : avg s P (fun x => F x ^ 2) ≤ b) (t : ℝ) (ht : 0 < t) :
    |avg s P (fun x => M x * F x)| ≤ (a*t^2+b)/(2*t) := by
  have hb (x : Ω) : 2*t*|M x * F x| ≤ M x ^ 2*t^2+F x^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (t*|M x|-|F x|),sq_abs (M x),sq_abs (F x),
      congrArg (fun z => t^2*z) (sq_abs (M x))]
  unfold avg at *
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∑ x ∈ s, |P x * (M x * F x)|) * (2*t) :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ x ∈ s, P x*M x^2)*t^2 + ∑ x ∈ s, P x*F x^2 := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      rw [abs_mul,abs_of_nonneg (hp x hx)]
      linarith [mul_le_mul_of_nonneg_left (hb x) (hp x hx)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hm (sq_nonneg t)) hf

theorem dual_projection (s : Finset Ω) (P M T D C F : Ω → ℝ) (w : ℝ)
    (hp : ∀ x ∈ s, 0 ≤ P x)
    (h : ∀ x ∈ s, 2 * F x * (M x - T x) - C x * (F x)^2 ≤ w^2 * D x) :
    -2*avg s P (fun x => T x * F x) - avg s P (fun x => C x * F x^2) -
      2*|avg s P (fun x => M x * F x)| ≤ w^2*avg s P D := by
  have H : 2*avg s P (fun x => M x * F x) -2*avg s P (fun x => T x * F x) -
      avg s P (fun x => C x * F x^2) ≤ w^2*avg s P D := by
    unfold avg
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro x hx
    linarith [mul_le_mul_of_nonneg_left (h x hx) (hp x hx)]
  linarith [neg_le_abs (avg s P (fun x => M x*F x))]

#print axioms fiber
#print axioms displacement
#print axioms fiber_error
#print axioms orthogonal_sum
#print axioms martingale_cost
#print axioms dual_projection
end Score
