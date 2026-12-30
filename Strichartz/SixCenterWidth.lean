module

public import Strichartz.SixCenterFrame
import all Strichartz.SixCenterFrame
public import Strichartz.SixProbeBase
import all Strichartz.SixProbeBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Width and center of the displaced ground window -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Six
open Gauss

variable {a : ℂ} (ha : 0 < a.re) (p : PhaseSpace)

theorem wave_tangent : ∀ᵐ x : Plane₂ ∂volume,
    wave ha p 1 x = ↑(Gauss.Line.Fock.scale a*(x-p.1).ofLp.1) * wave ha p 0 x ∧
    wave ha p 2 x = ↑(Gauss.Line.Fock.scale a*(x-p.1).ofLp.2) * wave ha p 0 x ∧
    wave ha p 3 x = (1-(↑a.re:ℂ)*(↑‖x-p.1‖:ℂ)^2)*wave ha p 0 x :=
  (wave_ae ha p).mono fun _ h => h.2

theorem wave_centered : Stability.SixProbe.centered (wave ha p 0) a.re p.1 := by
  filter_upwards [wave_ae ha p] with x hx
  rw [hx.1,modulate,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    gaussian,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity),
    Complex.norm_exp,sq,← Real.exp_add,← Complex.ofReal_pow]
  simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  congr 2
  ring

private def lin (a : ℂ) (p : PhaseSpace) : Plane₂ →L[ℝ] ℂ :=
  a • (Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ Plane₂ p.1)) +
  ((↑(2*π):ℂ)*Complex.I) • (Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ Plane₂ p.2))

private theorem lin_apply (a : ℂ) (p : PhaseSpace) (x : Plane₂) :
    lin a p x = a * ↑⟪p.1,x⟫_ℝ + (↑(2*π):ℂ)*Complex.I * ↑⟪p.2,x⟫_ℝ := rfl

theorem wave_width : Width a (wave ha p 0) := by
  have hw : (↑√(a.re/π):ℂ) ≠ 0 := by exact_mod_cast (show √(a.re/π) ≠ 0 by positivity)
  refine ⟨(wave_orthonormal ha p).norm_eq_one 0,ha,
    (↑√(a.re/π):ℂ)*Complex.exp (-a*(↑‖p.1‖:ℂ)^2/2),lin a p,
    mul_ne_zero hw (Complex.exp_ne_zero _),?_⟩
  filter_upwards [wave_ae ha p] with x hx
  rw [hx.1,modulate,gaussian,mul_left_comm,← Complex.exp_add,
    mul_assoc (↑√(a.re/π):ℂ),← Complex.exp_add,lin_apply,← Complex.ofReal_pow,norm_sub_sq_real,
    real_inner_comm x p.1,real_inner_comm x p.2]
  congr 2
  push_cast
  ring

end Strichartz.Free.Six
