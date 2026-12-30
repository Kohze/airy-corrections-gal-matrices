import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace AiryBarrier
open Finset Real

def score (b d : ℝ → ℝ) (r : ℝ) := -2*d r / b r

theorem riccati {b d : ℝ → ℝ} {M r L : ℝ} (hm : 0 < M) (hb : 0 < b r)
    (h1 : HasDerivAt b (d r) r) (h2 : HasDerivAt d ((r-L)*b r/(4*M)) r) :
    r + M*(2*deriv (score b d) r - (score b d r)^2) = L := by
  have hh := ((h2.const_mul (-2)).div h1 hb.ne').deriv
  unfold score
  change r+M*(2*deriv ((fun x => -2*d x) / b) r - (-2*d r/b r)^2)=L
  rw [hh]
  field_simp
  ring

theorem shifted_scale {c M a e r f g : ℝ} (hc : 0 < c) (h : c^3=4*M)
    (hf : 2*g-f^2= -4*((r+e)/c-a)) :
    r+M*(2*(g/c^2)-(f/c)^2)=c*a-e := by
  have hm : M=c^3/4 := by linarith
  rw [hm]
  field_simp at hf ⊢
  linarith [congrArg (fun z => c*z) hf]

theorem square_identity (b d f g M r : ℝ) :
    r*b^2 + 4*M*d^2 - (r+M*(2*g-f^2))*b^2 =
    M*(2*d+f*b)^2-2*M*(g*b^2+2*f*b*d) := by ring

theorem boundary_tail (e : ℝ) (he : 0 < e)
    (r : ℝ) (hr : r ≤ -e/2) : 1 ≤ (-r)*(2/e) := by
  rw [← mul_div_assoc,le_div_iff₀ he]
  linarith

theorem integrate {ι : Type} (s : Finset ι) (P R A E : ι → ℝ) (L M : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (h1 : ∑ i ∈ s, P i = 1)
    (h : ∀ i ∈ s, L ≤ R i + M*A i + E i) :
    L ≤ (∑ i ∈ s, P i*R i)+M*(∑ i ∈ s, P i*A i)+∑ i ∈ s, P i*E i := by
  have hh := sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp i hi))
  rw [← sum_mul,h1,one_mul] at hh
  refine hh.trans (le_of_eq ?_)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Assemble the scaled score, information and transport estimates. -/
theorem barrier (m H R A B G loss tail projection flow : ℝ) (hm : 0 ≤ m)
    (hH : R ≤ H) (hA : G ≤ R + m*A + tail)
    (hp : m*B ≤ loss + projection) (ht : A ≤ B + flow) :
    G - tail - projection - m*flow ≤ H + loss := by
  linarith [mul_le_mul_of_nonneg_left ht hm]

theorem ground_transform (p r t v z : ℝ) (h : v*(r-t)=z)
    (f g : ℝ) :
    p*v*r*f*g = p*(v*t+z)*f^2 - p*v*r*(f-g)^2/2 +
      p*v*r*(g^2-f^2)/2 := by
  rw [← h]
  ring

theorem diffusion (v t l n w : ℝ) (hn : w^3=n) (hw : 0 < w) :
    n*(v*(2*t)*l^2)/(2*w^2) = w*4*(v*t*l^2/4) := by
  rw [← hn]
  field_simp

#print axioms riccati
#print axioms shifted_scale
#print axioms square_identity
#print axioms boundary_tail
#print axioms integrate
#print axioms barrier
#print axioms ground_transform
#print axioms diffusion
end AiryBarrier
