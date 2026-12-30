module

public import Strichartz.MultiplierMoving
import all Strichartz.MultiplierMoving

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integrability and cancellation of the full real correction term. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

include ha in
theorem real_form_time_integrable (P : ℝ[X]) (f g : LineH) :
    Integrable (fun t : ℝ => Free.Gauss.OscTime.μ a t*(evolvedForm P a c t f g).re) := by
  simpa only [Function.comp_apply,Complex.reCLM_apply,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    Complex.reCLM.integrable_comp (time_form_integrable ha c P f g)

theorem correction_real_cancellation (z : ℂ) (b : LineH)
    (hb : ⟪unitPacket ha c,b⟫_ℂ=0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t*
      (evolvedForm correctionPolynomial a c t (z • unitPacket ha c) b).re)=0 := by
  have hz : (∫ t : ℝ, (Free.Gauss.OscTime.μ a t:ℂ)*
      evolvedForm correctionPolynomial a c t (z • unitPacket ha c) b)=0 := by
    apply time_average_disjoint ha c
    intro n
    by_cases hn : n=0
    · subst n
      have hg : (shifted ha c).repr b 0=0 := by
        simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hb
      rw [hg,mul_zero]
    · have hg : (shifted ha c).repr (z • unitPacket ha c) n=0 := by
        rw [← shifted_zero ha c,map_smul]
        simp [HilbertBasis.repr_self,lp.single_apply,Ne.symm hn]
      rw [hg,map_zero,zero_mul]
  have he := Complex.reCLM.integral_comp_comm
    (time_form_integrable ha c correctionPolynomial (z • unitPacket ha c) b)
  rw [hz] at he
  simpa only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,map_zero] using he

end Strichartz.Schmidt.Replace
