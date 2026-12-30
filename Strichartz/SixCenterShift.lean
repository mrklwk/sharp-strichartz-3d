module

public import Strichartz.SixCenterScale
import all Strichartz.SixCenterScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The center coefficients as L² inner products -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six

def modulate (ξ x : Plane₂) := Complex.exp (↑(2*π*⟪x,ξ⟫_ℝ)*Complex.I)

theorem shifted_mem (p : PhaseSpace) (w : PlaneH) :
    MemLp (fun x => modulate p.2 x * w (x-p.1)) 2 volume := by
  have hm := (Lp.memLp w).comp_measurePreserving (measurePreserving_sub_right volume p.1)
  have hc : Continuous (modulate p.2) := by unfold modulate; fun_prop
  apply hm.mono (hc.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,modulate,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Function.comp_apply,le_refl]

def displaced (p : PhaseSpace) (w : PlaneH) : PlaneH := (shifted_mem p w).toLp _

theorem displaced_ae (p : PhaseSpace) (w : PlaneH) :
    ∀ᵐ x ∂volume, displaced p w x = modulate p.2 x * w (x-p.1) :=
  (shifted_mem p w).coeFn_toLp

theorem center_inner (f w : PlaneH) (p : PhaseSpace) :
    center f w p = ⟪displaced p w,f⟫_ℂ := by
  obtain ⟨y,ξ⟩ := p
  rw [center_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [displaced_ae (y,ξ) w] with x hx
  simp only [hx,RCLike.inner_apply,modulate,map_mul,← Complex.exp_conj,
    Complex.conj_ofReal,Complex.conj_I,neg_mul,Complex.ofReal_neg,mul_neg]
  ring

theorem displaced_inner (p : PhaseSpace) (w v : PlaneH) :
    ⟪displaced p w,displaced p v⟫_ℂ = ⟪w,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  erw [← integral_sub_right_eq_self (fun x => ⟪w x,v x⟫_ℂ) p.1]
  apply integral_congr_ae
  filter_upwards [displaced_ae p w,displaced_ae p v] with x h₁ h₂
  have hm : modulate p.2 x * conj (modulate p.2 x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,modulate,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]
  rw [h₁,h₂]
  simp only [RCLike.inner_apply,map_mul]
  linear_combination v (x-p.1) * conj (w (x-p.1)) * hm

theorem displaced_norm (p : PhaseSpace) (w : PlaneH) : ‖displaced p w‖ = ‖w‖ := by
  have h := displaced_inner p w w
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast h

end Strichartz.Free.Six
