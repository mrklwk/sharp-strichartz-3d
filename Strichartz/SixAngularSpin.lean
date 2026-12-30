module

public import Strichartz.SixPolyMon
import all Strichartz.SixPolyMon

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two angular powers must agree. A rotation through π/(a − b)
reverses the sign of every off-diagonal integrand. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

private def spin (z : ℂ) (x : Plane₂) : Plane₂ :=
  WithLp.toLp 2 ((z*zeta x).re,(z*zeta x).im)

private theorem zeta_spin (z : ℂ) (x : Plane₂) : zeta (spin z x) = z*zeta x := by
  change (↑(z*zeta x).re:ℂ) + Complex.I*↑(z*zeta x).im = _
  rw [mul_comm Complex.I,Complex.re_add_im]

private def spinLin {z : ℂ} (hz : ‖z‖ = 1) : Plane₂ →ₗᵢ[ℝ] Plane₂ where
  toFun := spin z
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [spin,zeta,Complex.mul_re,Complex.mul_im] <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [spin,zeta,Complex.mul_re,Complex.mul_im] <;> ring
  norm_map' x := by
    change ‖spin z x‖ = ‖x‖
    rw [← norm_zeta,zeta_spin,norm_mul,hz,one_mul,norm_zeta]

private theorem reversing_phase {a b : ℕ} (hne : a ≠ b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^a * conj z^b = -1 := by
  let t := π/((a:ℝ)-b)
  refine ⟨Complex.exp ((t:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I _,?_⟩
  have hd : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,← Complex.exp_add,← Complex.exp_pi_mul_I]
  congr 1
  dsimp only [t]
  push_cast
  field_simp
  ring

theorem angular_zero {a b : ℕ} (hne : a ≠ b) (f : ℝ → ℂ) :
    (∫ x : Plane₂, zeta x^a * conj (zeta x)^b * f (‖x‖^2/2) ∂V) = 0 := by
  obtain ⟨z,hz,h⟩ := reversing_phase hne
  let L := (spinLin hz).toLinearIsometryEquiv rfl
  let g := fun x : Plane₂ => zeta x^a * conj (zeta x)^b * f (‖x‖^2/2)
  have he (x : Plane₂) : g (L x) = -g x := by
    have hx : zeta (L x) = z * zeta x := zeta_spin _ _
    unfold g
    rw [L.norm_map,hx,map_mul,mul_pow,mul_pow,mul_mul_mul_comm,h,neg_one_mul,neg_mul]
  have hi := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding g
  simp only [he,integral_neg] at hi
  exact neg_eq_self.mp hi

theorem angular_diag (a : ℕ) (x : Plane₂) :
    zeta x^a * conj (zeta x)^a = (↑‖x‖:ℂ)^(2*a) := by
  rw [← mul_pow,Complex.mul_conj',norm_zeta,pow_mul]

theorem angular_integrable (a b : ℕ) {f : ℝ → ℂ} (hf : Measurable f)
    (hi : Integrable (fun x : Plane₂ => (↑‖x‖:ℂ)^(a+b) * f (‖x‖^2/2)) V) :
    Integrable (fun x : Plane₂ => zeta x^a * conj (zeta x)^b * f (‖x‖^2/2)) V := by
  have hc : Continuous (fun x : Plane₂ => zeta x^a * conj (zeta x)^b) :=
    (zeta_continuous.pow a).mul ((Complex.continuous_conj.comp zeta_continuous).pow b)
  refine hi.mono (hc.measurable.mul (hf.comp (show Measurable
    (fun x : Plane₂ => ‖x‖^2/2) by fun_prop))).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [norm_mul,norm_pow,Complex.norm_conj,norm_zeta,Complex.norm_real,
    Real.norm_eq_abs,abs_norm,pow_add,le_refl]

end Strichartz.Free.Stability.Six
