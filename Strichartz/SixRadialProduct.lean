module

public import Strichartz.SixRadialWeight
import all Strichartz.SixRadialWeight

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Square integrability on the positive quadrant

Integrating in the scale first gives a multiple of the radial input
energy. In reverse order the amplitude times the input belongs to
both L¹ and L² for almost every scale, as needed for Plancherel.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Six.Radial

def sample (n : ℕ) (A B : ℝ) (f : RadialH) (a s : ℝ) :=
  (window n A B a s:ℂ) * f s

def density (n : ℕ) (A B : ℝ) (f : RadialH) (p : ℝ × ℝ) :=
  ‖sample n A B f p.1 p.2‖^2 / (2*p.1^2)

variable (n : ℕ) (A B : ℝ) (f : RadialH)

theorem energy : (∫ s, ‖f s‖^2 ∂halfLine) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem sample_measurable : Measurable (Function.uncurry (sample n A B f)) :=
  (window_cont n A B).measurable.complex_ofReal.mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)

theorem sample_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (sample n A B f a) halfLine :=
  (window_mem n A B ha).integrable_mul (Lp.memLp f)

theorem density_nonneg (p : ℝ × ℝ) : 0 ≤ density n A B f p := by
  unfold density
  positivity

theorem density_integral {s : ℝ} (hs : 0 < s) :
    Integrable (fun a => density n A B f (a,s)) halfLine ∧
      (∫ a, density n A B f (a,s) ∂halfLine) = factor n A B / ((n:ℝ)+1) * ‖f s‖^2 := by
  have he (a : ℝ) : density n A B f (a,s) =
      window n A B a s ^ 2 / (2*a^2) * ‖f s‖^2 := by
    simp only [density,sample,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  simp_rw [he]
  refine ⟨(window_a n A B hs).1.mul_const _,?_⟩
  rw [integral_mul_const,(window_a n A B hs).2]

theorem quadrant :
    Integrable (density n A B f) (halfLine.prod halfLine) ∧
      (∫ p, density n A B f p ∂halfLine.prod halfLine) =
        factor n A B / ((n:ℝ)+1) * ‖f‖^2 := by
  have hm : Measurable (density n A B f) :=
    ((sample_measurable n A B f).norm.pow_const 2).div
      (measurable_const.mul (measurable_fst.pow_const 2))
  have he : (fun s => ∫ a, density n A B f (a,s) ∂halfLine) =ᵐ[halfLine]
      fun s => factor n A B / ((n:ℝ)+1) * ‖f s‖^2 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => (density_integral n A B f hs).2
  have hi : Integrable (density n A B f) (halfLine.prod halfLine) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => (density_integral n A B f hs).1
    · simp only [Real.norm_of_nonneg (density_nonneg n A B f _)]
      have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
      exact (hv.const_mul _).congr he.symm
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi,integral_congr_ae he,integral_const_mul,energy]

theorem sample_mem :
    ∀ᵐ a ∂halfLine, MemLp (sample n A B f a) 2 halfLine := by
  filter_upwards [(quadrant n A B f).1.prod_right_ae,ae_restrict_mem measurableSet_Ioi] with a hi ha
  change 0 < a at ha
  apply (memLp_two_iff_integrable_sq_norm (sample_integrable n A B f ha).1).mpr
  refine (hi.mul_const (2*a^2)).congr (.of_forall fun s => ?_)
  exact div_mul_cancel₀ _ (by positivity : 2*a^2 ≠ 0)

end Strichartz.Free.Six.Radial
