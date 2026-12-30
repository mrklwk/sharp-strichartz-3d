module

public import Strichartz.SixPower
import all Strichartz.SixPower
public import Strichartz.PolarFrames
import all Strichartz.PolarFrames

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Adding a particle by an orthogonal change in two planar variables. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six

def energy (M : Phase) := (-2*π)⁻¹*M.ofLp.2
def coord (k : ℝ) (M : Phase) : Plane₂ × ℝ :=
  let X := (√k)⁻¹ • M.ofLp.1
  (X,(energy M-‖X‖^2)/2)

theorem coord_cont (k : ℝ) : Continuous (coord k) := by unfold coord energy; fun_prop

theorem energy_add (x : Plane₂) (M : Phase) :
    energy (momentum x + M) = ‖x‖^2 + energy M := by
  change (-2*π)⁻¹*(-2*π*‖x‖^2 + M.ofLp.2) = _
  rw [mul_add,inv_mul_cancel_left₀ (by positivity : -2*π ≠ 0)]
  rfl

theorem energy_single (x : Plane₂) : energy (momentum x) = ‖x‖^2 :=
  inv_mul_cancel_left₀ (by positivity : -2*π ≠ 0) _

theorem coord_one (x : Plane₂) : coord 1 (momentum x) = (x,0) := by
  change ((√1)⁻¹ • x,(energy (momentum x)-‖(√1)⁻¹ • x‖^2)/2) = _
  simp [energy_single]

def rotate (a b : ℝ) (z : Plane₂ × Plane₂) : Plane₂ × Plane₂ :=
  (a • z.1 + b • z.2,b • z.1 - a • z.2)

theorem rotate_sq {a b : ℝ} (h : a^2+b^2 = 1) (z : Plane₂ × Plane₂) :
    ‖(rotate a b z).1‖^2 + ‖(rotate a b z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  simp only [rotate,norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination (‖z.1‖^2+‖z.2‖^2) * h

def rotateLin {a b : ℝ} (h : a^2+b^2 = 1) :
    WithLp 2 (Plane₂ × Plane₂) →ₗᵢ[ℝ] WithLp 2 (Plane₂ × Plane₂) where
  toFun x := WithLp.toLp 2 (rotate a b x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [rotate,smul_add] <;> abel
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [rotate,smul_add,smul_sub,smul_comm a c,smul_comm b c]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 x]
    exact rotate_sq h _

theorem rotate_preserving {a b : ℝ} (h : a^2+b^2 = 1) :
    MeasurePreserving (rotate a b) (V.prod V) (V.prod V) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_ofLp Plane₂ Plane₂).comp
    (((rotateLin h).toLinearIsometryEquiv rfl).measurePreserving.comp
      (WithLp.volume_preserving_toLp Plane₂ Plane₂))

def mix (k : ℝ) := rotate (√(k+1))⁻¹ ((√(k+1))⁻¹*√k)

theorem mix_unit {k : ℝ} (hk : 0 < k) :
    (√(k+1))⁻¹^2+((√(k+1))⁻¹*√k)^2 = 1 := by
  rw [mul_pow,inv_pow,sq_sqrt hk.le,sq_sqrt (by positivity : 0 ≤ k+1)]
  field_simp
  ring

theorem update {k : ℝ} (hk : 0 < k) (x : Plane₂) (M : Phase) :
    coord (k+1) (momentum x + M) =
      ((mix k (x,(coord k M).1)).1, ‖(mix k (x,(coord k M).1)).2‖^2/2+(coord k M).2) := by
  have hx : (coord (k+1) (momentum x + M)).1 = (mix k (x,(coord k M).1)).1 := by
    change (√(k+1))⁻¹ • (x + M.ofLp.1) = (√(k+1))⁻¹ • x +
      ((√(k+1))⁻¹*√k) • ((√k)⁻¹ • M.ofLp.1)
    rw [smul_add,mul_smul,smul_inv_smul₀ (sqrt_pos.mpr hk).ne']
  refine Prod.ext hx ?_
  change (energy (momentum x + M)-‖(coord (k+1) (momentum x + M)).1‖^2)/2 =
    ‖(mix k (x,(coord k M).1)).2‖^2/2+(energy M-‖(coord k M).1‖^2)/2
  rw [hx,energy_add]
  have h := rotate_sq (mix_unit hk) (x,(coord k M).1)
  change ‖(mix k (x,(coord k M).1)).1‖^2 + ‖(mix k (x,(coord k M).1)).2‖^2 =
    ‖x‖^2 + ‖(coord k M).1‖^2 at h
  linarith only [h]

end Strichartz.Free.Stability.Six
