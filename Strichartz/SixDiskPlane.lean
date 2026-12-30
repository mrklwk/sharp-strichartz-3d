module

public import Strichartz.SixAngular
import all Strichartz.SixAngular

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Angular averaging in the first plane when the radial weight depends
on some remaining energy. A polynomial majorant justifies Fubini. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

variable {μ : Measure ℝ} (a b : ℕ) (u v : ℂ) {f : ℝ → ℂ} (hf : Measurable f)
  (hi : ∀ j : ℕ, Integrable (fun z : Plane₂ × ℝ =>
    (↑‖z.1‖:ℂ)^j * f (‖z.1‖^2/2+z.2)) (V.prod μ))

include hf hi in
theorem disk_integrable :
    Integrable (fun z : Plane₂ × ℝ =>
      (u+v*zeta z.1)^a * conj (u+v*zeta z.1)^b * f (‖z.1‖^2/2+z.2)) (V.prod μ) := by
  let C (j : ℕ) := ‖v‖^j * ‖u‖^(a+b-j) * ((a+b).choose j:ℝ)
  have hi' := integrable_finsetSum (range (a+b+1)) (fun j _ => (hi j).norm.const_mul (C j))
  have hc : Continuous (fun z : Plane₂ × ℝ => u + v*zeta z.1) :=
    continuous_const.add (continuous_const.mul (zeta_continuous.comp continuous_fst))
  have hg := (hc.pow a).mul ((Complex.continuous_conj.comp hc).pow b)
  refine hi'.mono' (hg.measurable.mul (hf.comp (show Measurable
    (fun z : Plane₂ × ℝ => ‖z.1‖^2/2+z.2) by fun_prop))).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [norm_mul,norm_pow,Complex.norm_conj,← pow_add,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hz : ‖u+v*zeta z.1‖ ≤ ‖v‖*‖z.1‖+‖u‖ := by
    simpa only [norm_mul,norm_zeta,add_comm] using norm_add_le u (v*zeta z.1)
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hz (a+b)) (norm_nonneg _)) ?_
  rw [add_pow,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [mul_pow]
  unfold C
  ring

include hf hi in
theorem disk_angular [SFinite μ] :
    (∫ z : Plane₂ × ℝ, (u+v*zeta z.1)^a * conj (u+v*zeta z.1)^b *
      f (‖z.1‖^2/2+z.2) ∂V.prod μ) =
      ∑ j ∈ range (min a b+1), ((a.choose j:ℂ)*(b.choose j:ℂ)*u^(a-j)*
        conj u^(b-j)*(v*conj v)^j) *
          (∫ z : Plane₂ × ℝ, (↑‖z.1‖:ℂ)^(2*j) * f (‖z.1‖^2/2+z.2) ∂V.prod μ) := by
  let C (j : ℕ) := (a.choose j:ℂ)*(b.choose j:ℂ)*u^(a-j)*conj u^(b-j)*(v*conj v)^j
  let g (j : ℕ) (t : ℝ) := ∫ x : Plane₂, (↑‖x‖:ℂ)^(2*j) * f (‖x‖^2/2+t) ∂V
  have hg (j : ℕ) : Integrable (fun t => C j * g j t) μ :=
    (hi (2*j)).integral_prod_right.const_mul _
  have hh : ∀ᵐ t ∂μ, ∀ j : ℕ, Integrable
      (fun x : Plane₂ => (↑‖x‖:ℂ)^j * f (‖x‖^2/2+t)) V :=
    ae_all_iff.mpr fun j => (hi j).prod_left_ae
  rw [integral_prod_symm _ (disk_integrable a b u v hf hi)]
  calc
    _ = ∫ t, ∑ j ∈ range (min a b+1), C j * g j t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh] with t ht
      exact angular_moment a b u v (f := fun r => f (r+t))
        (hf.comp (measurable_id.add measurable_const)) (fun j _ => ht j)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hg j)]
      apply sum_congr rfl
      intro j _
      rw [integral_prod_symm _ (hi (2*j))]
      exact integral_const_mul (C j) (g j)

end Strichartz.Free.Stability.Six
