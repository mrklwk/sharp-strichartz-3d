module

public import Strichartz.Signed
import all Strichartz.Signed
public import Strichartz.SmoothEulerApprox
import all Strichartz.SmoothEulerApprox

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The signed projection bound for a maximizing sequence
The sign of the intercept allows the use of the exact supremum on the
left, even before passing to a limit. No attainment hypothesis is needed.
-/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Variational
open Lens SmoothMax
variable {a β C σ c y : ℝ}

/-- Integrated scalar support with the actual Euler pairing. -/
theorem signed_pairing (h : SupportingLine a β C σ) (f g : H)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (he : y^3 = c^2) :
    y*(C-σ)*J f + y*σ*(c*pairing f g) ≤
    square volume (U f) (U g) c a + β*(c^2)^2 * J g := by
  have hp : ∀ r : ℝ, Integrable (fun z => ‖U f z + r • (c • U g z)‖^(10/3:ℝ)) := by
    intro r
    have hl := linear_U 1 (r*c) f g
    rw [one_smul] at hl
    apply (finite (f + (r*c) • g)).congr
    filter_upwards [hl] with z hz
    apply congrArg density
    exact hz.trans (congrArg₂ (· + ·) (one_smul ℝ (U f z)) (smul_smul r c (U g z)).symm)
  have hsq := mixed_scaled_integrable (a := a) (f := U f) (v := U g) (c := c) (finite g) hp
  have hlin := euler_integrable (f := U f) (g := fun z => c • U g z) hp
  have ha : Integrable (fun z => (y*(C-σ))*‖U f z‖^(10/3:ℝ)) := (finite f).const_mul _
  have hb := hlin.const_mul (y*σ)
  have hd : Integrable (fun z => (β*(c^2)^2)*‖U g z‖^(10/3:ℝ)) := (finite g).const_mul _
  have hi := integral_mono (ha.add hb) (hsq.add hd) (fun z => h.scaled (U f z) (U g z) hc hy he)
  simp only [Pi.add_apply] at hi
  rw [integral_add ha hb, integral_add hsq hd] at hi
  simp only [integral_const_mul] at hi
  have hx : (∫ z, ‖U f z‖^(4/3:ℝ)*(star (U f z)*(c • U g z)).re) = c * pairing f g := by
    unfold pairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [mul_smul_comm, Complex.smul_re, smul_eq_mul]
    ring
  rw [hx] at hi
  exact hi

/-- Quantitative signed estimate for arbitrary unit inputs with normalized overlap. -/
theorem signed_deficit (h : SupportingLine a β C σ) {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (he : y^3 = c^2) (hip : c*⟪f,g⟫_ℝ = 1) :
    value J * y * C ≤ square volume (U f) (U g) c a + β*(c^2)^2 * J g +
        y*σ*c*Real.sqrt (2*value J*(value J-J f)) := by
  have hp := signed_pairing h f g hc hy he
  have hu := euler_deficit hf g
  rw [hg,one_pow,mul_one] at hu
  have hs := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq_eq_abs] at hs
  have hu' := (neg_le_abs (pairing f g - value J * ⟪f,g⟫_ℝ)).trans hs
  have hs' := mul_le_mul_of_nonneg_left hu' (mul_nonneg (mul_nonneg hy h.slope_nonneg) hc)
  have h0 := h.tangent 0 le_rfl
  norm_num at h0
  have hl : C-σ ≤ 0 := by linarith only [h0]
  have hr := mul_nonpos_of_nonpos_of_nonneg hl
    (mul_nonneg hy (sub_nonneg.mpr (law.le_value hf)))
  have he' := congrArg (fun x : ℝ => y*σ*value J*x) hip
  linarith only [hp,hs',hr,he']

theorem signed_weight (h : SupportingLine a β C σ) {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    {W : ℝ} (hw : 0 ≤ W) (hip : Real.sqrt W * ⟪f,g⟫_ℝ = 1) :
    value J * W^(1/3:ℝ) * C ≤ square volume (U f) (U g) (Real.sqrt W) a + β*W^2 * J g +
        W^(1/3:ℝ)*σ*Real.sqrt W*Real.sqrt (2*value J*(value J-J f)) := by
  have he : (W^(1/3:ℝ))^3 = (Real.sqrt W)^2 := by
    rw [Real.sq_sqrt hw,show (1/3:ℝ) = (↑(3:ℕ))⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hw (by decide : (3:ℕ) ≠ 0)
  have ht := signed_deficit h hf hg (Real.sqrt_nonneg W) (Real.rpow_nonneg hw (1/3:ℝ)) he hip
  rw [Real.sq_sqrt hw] at ht
  exact ht

end Strichartz.Free.Variational

