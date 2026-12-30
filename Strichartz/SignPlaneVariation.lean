module

public import Strichartz.SignPlaneBridge
import all Strichartz.SignPlaneBridge
public import Mathlib.Analysis.InnerProductSpace.Calculus
import all Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import all Mathlib.Analysis.Calculus.LocalExtr.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Norm and first-variation identities at the exact plane maximizer. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed

variable {F : H} {p : PlaneH} {v : LineH} {a : ℂ} {c : ℝ}

def input (F : H) (p : PlaneH) (v : LineH) (c : ℝ) :=
  c • F - (Projection.A*c^2) • separatedInput p v

theorem mass (hc : PlaneComponent F a p v c) (hf : ‖F‖ = 1) :
    ‖input F p v c‖^2 = (1-Projection.A*c^2)^2+(c^2-1) := by
  rw [input,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,hf,hc.unit,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  linear_combination -2 * (Projection.A*c^2) * hc.pair

/-- A curve of plane Gaussians, parametrized on a neighborhood of zero.
We only need the derivative of its scalar coefficient. -/
def Variation (F : H) (p : PlaneH) (v : LineH) (c z : ℝ) :=
  ∃ r : ℝ → PlaneH, r 0 = p ∧ (∀ᶠ t in 𝓝 0, ∃ b : ℂ, Width b (r t)) ∧
    HasDerivAt (fun t => ‖(c:ℂ)*⟪F,separatedInput (r t) v⟫_ℂ‖^2) (2*z) 0

theorem stationary (hc : PlaneComponent F a p v c) (hb : BestPlane F p v)
    {z : ℝ} (h : Variation F p v c z) : z = 0 := by
  obtain ⟨r,hr,hw,hd⟩ := h
  have hm : IsLocalMax (fun t => ‖(c:ℂ)*⟪F,separatedInput (r t) v⟫_ℂ‖^2) 0 := by
    filter_upwards [hw] with t ht
    obtain ⟨b,hb'⟩ := ht
    rw [hr,norm_mul,norm_mul,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (hb b (r t) v hb' hc.line) (sq_nonneg _)
  linarith only [hm.hasDerivAt_eq_zero hd]


def Velocity (p : PlaneH) (v : LineH) (w : H) :=
  ∃ r : ℝ → PlaneH, r 0 = p ∧ (∀ᶠ t in 𝓝 0, ∃ b : ℂ, Width b (r t)) ∧
    HasDerivAt (fun t => separatedInput (r t) v) w 0

theorem velocity_re (hc : PlaneComponent F a p v c) (hb : BestPlane F p v)
    {w : H} (h : Velocity p v w) : ((c:ℂ) * ⟪F,w⟫_ℂ).re = 0 := by
  obtain ⟨r,hr,hw,hd⟩ := h
  refine stationary hc hb ⟨r,hr,hw,?_⟩
  have h₁ := ((hasDerivAt_const (0:ℝ) F).inner ℂ hd)
  have h₂ := (h₁.const_mul (c:ℂ)).norm_sq
  have he : (c:ℂ) * ⟪F,separatedInput (r 0) v⟫_ℂ = 1 := by
    rw [hr,hc.tests,inner_self_eq_norm_sq_to_K,hc.line]
    norm_num
  rw [he,inner_zero_left,add_zero,real_inner_eq_re_inner ℂ,RCLike.inner_apply'] at h₂
  simpa using h₂

theorem velocity_zero (hc : PlaneComponent F a p v c) (hb : BestPlane F p v)
    {w : H} (h : Velocity p v w) (hi : Velocity p v (Complex.I • w)) :
    (c:ℂ) * ⟪F,w⟫_ℂ = 0 := by
  have hr := velocity_re hc hb h
  have him := velocity_re hc hb hi
  rw [inner_smul_right,mul_left_comm,Complex.mul_re,Complex.I_re,Complex.I_im] at him
  apply Complex.ext
  · exact hr
  · simp only [Complex.zero_im]; linarith only [him]

end Strichartz.Free.Gauss.Signed
