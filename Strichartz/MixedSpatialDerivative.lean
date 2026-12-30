module

public import Strichartz.MixedDerivativeScalar
import all Strichartz.MixedDerivativeScalar

import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Differentiation of the spatial 10/3 moment, including at zeros. -/
noncomputable section
open MeasureTheory Real Filter Topology
namespace Strichartz.MixedDerivative
set_option maxHeartbeats 1200000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def envelope (f g : X → ℂ) (x : X) := (‖f x‖+‖g x‖)^(10/3:ℝ)
def spatial (f g : X → ℂ) (r : ℝ) := ∫ x, ‖f x+r • g x‖^(10/3:ℝ) ∂μ

theorem slope_measurable {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => slope (f x) (g x)) := by
  exact ((measurable_const.mul (hf.norm.pow_const (4/3:ℝ))).mul
    (Complex.continuous_re.measurable.comp ((Complex.continuous_conj.measurable.comp hf).mul hg)))

theorem envelope_measurable {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (envelope f g) := (hf.norm.add hg.norm).pow_const (10/3:ℝ)

theorem translated_envelope_le (a b : ℂ) (r : ℝ) :
    (‖a+r • b‖+‖b‖)^(10/3:ℝ) ≤ (|r|+2)^(10/3:ℝ)*(‖a‖+‖b‖)^(10/3:ℝ) := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have h := norm_add_le a (r • b)
  rw [Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  change ‖a+r • b‖ ≤ ‖a‖+|r| * ‖b‖ at h
  nlinarith [norm_nonneg a,norm_nonneg b,abs_nonneg r,mul_nonneg (abs_nonneg r) (norm_nonneg a)]

theorem envelope_translate {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : Integrable (envelope f g) μ) (r : ℝ) :
    Integrable (envelope (fun x => f x+r • g x) g) μ := by
  refine (he.const_mul ((|r|+2)^(10/3:ℝ))).mono'
    (envelope_measurable (hf.add (hg.const_smul r)) hg).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold envelope; positivity)]
    exact translated_envelope_le (f x) (g x) r

theorem spatial_deriv_zero {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : Integrable (envelope f g) μ) :
    Integrable (fun x => slope (f x) (g x)) μ ∧
      HasDerivAt (spatial (μ:=μ) f g) (∫ x, slope (f x) (g x) ∂μ) 0 := by
  have hzero : Integrable (fun x => ‖f x+(0:ℝ) • g x‖^(10/3:ℝ)) μ := by
    simp only [Complex.real_smul,Complex.ofReal_zero,zero_mul,add_zero]
    refine he.mono' (hf.norm.pow_const (10/3:ℝ)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (x₀:=(0:ℝ)) (F:=fun (r:ℝ) (x:X) => ‖f x+r • g x‖^(10/3:ℝ))
    (F':=fun (r:ℝ) (x:X) => slope (f x+r • g x) (g x))
    (s:=Set.Ioo (-1) 1) (bound:=fun x => (10/3:ℝ)*envelope f g x)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun r => ((hf.add (hg.const_smul r)).norm.pow_const (10/3:ℝ)).aestronglyMeasurable)
    hzero
    (by simpa only [Complex.real_smul,Complex.ofReal_zero,zero_mul,add_zero] using
      (slope_measurable hf hg).aestronglyMeasurable)
    (ae_of_all _ fun x r hr => slope_bound (f x) (g x) (by rw [abs_le]; constructor <;> linarith [hr.1,hr.2]))
    (he.const_mul _) (ae_of_all _ fun x r _ => affine_deriv (f x) (g x) r)
  simp only [zero_smul,add_zero] at h
  refine ⟨h.1, h.2.congr_of_eventuallyEq ?_⟩
  exact Filter.Eventually.of_forall fun r => rfl

theorem spatial_deriv {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : Integrable (envelope f g) μ) (r : ℝ) :
    Integrable (fun x => slope (f x+r • g x) (g x)) μ ∧
      HasDerivAt (spatial (μ:=μ) f g) (∫ x, slope (f x+r • g x) (g x) ∂μ) r := by
  obtain ⟨hi,hd⟩ := spatial_deriv_zero (hf.add (hg.const_smul r)) hg (envelope_translate hf hg he r)
  refine ⟨hi,?_⟩
  have ht := hd.comp_of_eq r ((hasDerivAt_id r).sub_const r) (by simp)
  simp only [sub_self,mul_one] at ht
  convert ht using 1
  ext s
  unfold spatial
  congr 1
  ext x
  change ‖f x+s • g x‖^(10/3:ℝ)=‖(f x+r • g x)+(s-r) • g x‖^(10/3:ℝ)
  simp only [Complex.real_smul,Complex.ofReal_sub,sub_mul]
  congr 2
  ring

end Strichartz.MixedDerivative
