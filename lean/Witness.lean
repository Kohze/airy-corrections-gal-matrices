import TensorAiry.Curvature
import TensorAiry.Score

noncomputable section
namespace Witness
open Real Finset Score BinaryCost

def cost (v p q : ℝ) :=
  v*(√(p*(1-q))-√(q*(1-p)))^2 / √(q*(1-q))
def allowance (v p q k : ℝ) :=
  k^2*(4*(√(q*(1-q)))^3 + |p-q|)/v

theorem pointwise (v p q x k f : ℝ) (hv : 0 < v) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (det : q*(1-q)=0 → p=q) :
    2*f*(k*(x-q)-k*(x-p))-allowance v p q k * f^2 ≤ cost v p q := by
  by_cases h : q*(1-q)=0
  · rw [det h]
    simp [allowance,cost,h]
  have ht := lt_of_le_of_ne (mul_nonneg hq (sub_nonneg.mpr hq1)) (Ne.symm h)
  have ht' := sqrt_pos_of_pos ht
  have ha := sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hq1))
  have hb := sq_sqrt (mul_nonneg hq (sub_nonneg.mpr hp1))
  have h1 := difference _ _ _ _ ha hb
  have h2 := secant_cost _ _ _ _ _ (sq_sqrt ht.le) ht'.le ha hb hq hq1
  have hh := dual_estimate _ _ _ _ _ (k*f) v hv ht' h1 h2
  unfold cost allowance
  convert hh using 1
  ring

variable {Ω ι : Type}
theorem linearity (s : Finset Ω) (T : Finset ι) (P f : Ω → ℝ) (a : ι → Ω → ℝ) :
    avg s P (fun x => (∑ i ∈ T, a i x)*f x) =
    ∑ i ∈ T, avg s P (fun x => a i x*f x) := by
  unfold avg
  simp only [sum_mul,mul_sum]
  rw [sum_comm]

/-- A finite certificate. k includes orientation and inverse window width.
    F and G are the values of a test and its derivative. The hypotheses
    give orthogonality and one error bound per fiber-averaged derivative.
    All probabilities, arrays and tests may be nonuniform. -/
theorem projection (s : Finset Ω) (T : Finset ι) (P F G : Ω → ℝ)
    (x p q k b : ι → Ω → ℝ) (v e : ι → ℝ) (V Z t : ℝ)
    (hP : ∀ a ∈ s, 0 ≤ P a)
    (hv : ∀ i ∈ T, 0 < v i)
    (hr : ∀ i ∈ T, ∀ a ∈ s, 0 ≤ p i a ∧ p i a ≤ 1 ∧ 0 ≤ q i a ∧
       q i a ≤ 1 ∧ (q i a*(1-q i a)=0 → p i a=q i a))
    (orth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
       avg s P (fun a => (k i a*(x i a-q i a))*(k j a*(x j a-q j a))) = 0)
    (hV : ∑ i ∈ T, avg s P (fun a => (k i a*(x i a-q i a))^2) ≤ V)
    (hZ : avg s P (fun a => F a ^ 2) ≤ Z)
    (ht : 0 < t)
    (fiber : ∀ i ∈ T, avg s P (fun a => k i a*(x i a-p i a)*F a) +
        avg s P (fun a => b i a * G a) ≤ e i) :
    2*(∑ i ∈ T, avg s P (fun a => b i a*G a)) -
      (∑ i ∈ T, avg s P (fun a => allowance (v i) (p i a) (q i a) (k i a) * F a^2))
      - 2*(∑ i ∈ T, e i) - 2*((V*t^2+Z)/(2*t)) ≤
      ∑ i ∈ T, avg s P (fun a => cost (v i) (p i a) (q i a)) := by
  let Y := fun i a => k i a*(x i a-q i a)
  let W := fun i a => k i a*(x i a-p i a)
  let D := fun i a => cost (v i) (p i a) (q i a)
  let C := fun i a => allowance (v i) (p i a) (q i a) (k i a)
  have he := orthogonal_sum s P Y T orth
  have hb := martingale_cost s P (fun a => ∑ i ∈ T, Y i a) F V Z
    hP (he.le.trans hV) hZ t ht
  have h1 (a : Ω) (ha : a ∈ s) :
      2*F a*((∑ i ∈ T, Y i a)-(∑ i ∈ T, W i a)) -
        (∑ i ∈ T, C i a)*F a^2 ≤ (1:ℝ)^2 * (∑ i ∈ T, D i a) := by
    rw [one_pow,one_mul,← sum_sub_distrib,mul_sum,sum_mul,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨a1,a2,a3,a4,a5⟩ := hr i hi a ha
    exact pointwise _ _ _ _ _ _ (hv i hi) a1 a2 a3 a4 a5
  have hh := dual_projection s P (fun a => ∑ i ∈ T, Y i a)
    (fun a => ∑ i ∈ T, W i a) (fun a => ∑ i ∈ T, D i a)
    (fun a => ∑ i ∈ T, C i a) F 1 hP h1
  rw [linearity s T P F W,linearity s T P (fun a => F a ^ 2) C,one_pow,one_mul] at hh
  have h2 : avg s P (fun a => ∑ i ∈ T, D i a) = ∑ i ∈ T, avg s P (D i) := by
    unfold avg
    simp only [mul_sum]
    rw [sum_comm]
  rw [h2] at hh
  have hf := sum_le_sum fiber
  rw [sum_add_distrib] at hf
  dsimp only [W,D,C] at hh
  linarith

#print axioms pointwise
#print axioms linearity
#print axioms projection
end Witness
