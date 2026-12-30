module

public import Strichartz.ProjectFactorBound
import all Strichartz.ProjectFactorBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A normalized line Gaussian for every admissible plane width -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss.Line

theorem exists_width {a : ℂ} (ha : 0 < a.re) :
    ∃ q : LineH, Width a q := by
  let f := fun x : ℝ => Complex.exp (-a*(↑x:ℂ)^2/2)
  have h (x : ℝ) : ‖f x‖^2 = exp (-a.re*x^2) := by
    unfold f
    rw [Complex.norm_exp,← exp_natCast_mul]
    congr 1
    simp only [Complex.div_ofNat_re,← Complex.ofReal_pow,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Nat.cast_ofNat]
    ring
  have hm : MemLp f 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (show Continuous f by unfold f; fun_prop).aestronglyMeasurable).mpr ?_
    simp only [h]
    by_contra hn
    have he := integral_gaussian a.re
    rw [integral_undef hn] at he
    exact (show 0 < √(π/a.re) by positivity).ne he
  let q : LineH := hm.toLp f
  have he : ⇑q =ᵐ[volume] f := hm.coeFn_toLp
  have hn : q ≠ 0 := by
    intro hz
    rw [hz] at he
    obtain ⟨x,h₁,h₂⟩ := (he.and (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))).exists
    exact Complex.exp_ne_zero _ (h₁.symm.trans h₂)
  have hp := norm_pos_iff.mpr hn
  let C := (↑‖q‖:ℂ)⁻¹
  refine ⟨C • q,?_,ha,C,0,by simp [C,hn],?_⟩
  · rw [norm_smul,show ‖C‖ = ‖q‖⁻¹ by simp [C],inv_mul_cancel₀ hp.ne']
  filter_upwards [he,Lp.coeFn_smul C q] with x hx he'
  simp only [he',Pi.smul_apply,smul_eq_mul,hx,f,_root_.zero_apply,add_zero,
    Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs]

end Strichartz.Free.Gauss.Line
