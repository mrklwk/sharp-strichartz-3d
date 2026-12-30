module

public import Strichartz.SharpGaussHessian
import all Strichartz.SharpGaussHessian
public import Strichartz.SharpGaussTangentCenter
import all Strichartz.SharpGaussTangentCenter
public import Strichartz.SharpGaussFinite
import all Strichartz.SharpGaussFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Necessary conditions on the residual at the closest Gaussian -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss

def stat (g v : H) (A B : ℂ) (L : R3 →L[ℝ] ℂ) (k : ℕ) :=
  ∫ x, ⟪v x,g x⟫_ℂ * (A * (↑‖x‖:ℂ)^2 + L x + B)^k

def TangentZero (g v : H) : Prop :=
  stat g v 0 0 0 0 = 0 ∧
    ∀ (a : ℝ) (L : R3 →L[ℝ] ℝ), stat g v a 0 (Complex.ofRealCLM.comp L) 1 = 0

def Curvature (g v : H) : Prop :=
  ∀ (A B : ℂ) (L : R3 →L[ℝ] ℂ), ‖stat g v A B L 2‖ ≤
    ∫ x, ‖g x‖^2 * ‖A * (↑‖x‖:ℂ)^2 + L x + B‖^2

variable {f g : H} {c s : ℝ}

theorem Closest.orthogonal (a : Closest f g c s) : TangentZero g (res f g c) := by
  have hip : ⟪c • f,g⟫_ℂ = 1 := by
    rw [show c • f = (c:ℂ) • f from (Complex.coe_smul c f).symm,inner_smul_left]
    simpa using a.ip
  have hs : ⟪g,g⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,a.gauss.unit]
  have hm : ∀ h : H, Gaussian h → ‖⟪c • f,h⟫_ℂ‖ ≤ ‖⟪c • f,g⟫_ℂ‖ := by
    intro h hh
    rw [hip,norm_one,show c • f = (c:ℂ) • f from (Complex.coe_smul c f).symm,inner_smul_left,
      norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg a.pos.le]
    exact a.max h hh
  have hg : ∀ h : H, Gaussian h → ‖⟪g,h⟫_ℂ‖ ≤ ‖⟪g,g⟫_ℂ‖ := by
    intro h hh
    rw [hs,norm_one]
    simpa only [a.gauss.unit,hh.unit,one_mul] using norm_inner_le_norm (𝕜 := ℂ) g h
  constructor
  · simp only [stat,pow_zero,mul_one]
    exact (show ⟪res f g c,g⟫_ℂ = 0 by rw [res,inner_sub_left,hip,hs,sub_self])
  intro b L
  let T := fun x : R3 => b * ‖x‖^2 + L x
  have ht : Tiltable g T := tiltable a.gauss b L
  have hT : Measurable T := by unfold T; fun_prop
  obtain ⟨hi,h₁⟩ := tangent a.gauss hm ht hT
  obtain ⟨hj,h₂⟩ := tangent a.gauss hg ht hT
  rw [hip] at h₁
  rw [hs] at h₂
  refine Eq.trans ?_ ((integral_sub hi hj).trans (sub_eq_zero.mpr (h₁.trans h₂.symm)))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (c • f) g] with x hx
  simp only [res,hx,Pi.sub_apply,inner_sub_left,sub_mul,T,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,add_zero,pow_one]

theorem Closest.curvature (a : Closest f g c s) : Curvature g (res f g c) := a.hessian

end Strichartz.Free.Gauss
