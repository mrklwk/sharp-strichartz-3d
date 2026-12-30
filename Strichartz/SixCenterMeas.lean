module

public import Strichartz.SixCenterTest
import all Strichartz.SixCenterTest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Joint strong measurability of the Gaussian window family -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Six

abbrev Params := (ℝ × ℝ) × PhaseSpace

private def shape (i : Fin 4) (q : Params) (x : Plane₂) :=
  let z := x - q.2.1
  let a := q.1.1
  let c := ![(1:ℂ),↑(√(2*a)*z.ofLp.1),↑(√(2*a)*z.ofLp.2),
    (1-(a:ℂ)*(↑‖z‖:ℂ)^2)] i
  c * (modulate q.2.2 x * gaussian (width q.1) z)

private theorem shape_cont (i : Fin 4) : Continuous (Function.uncurry (shape i)) := by
  change Continuous (fun z : Params × Plane₂ => shape i z.1 z.2)
  fin_cases i <;> simp [shape] <;> unfold modulate gaussian width <;> fun_prop

private theorem shape_ae (i : Fin 4) (q : Params) :
    ⇑(family q.1 q.2 i) =ᵐ[volume] shape i q := by
  by_cases h : 0 < q.1.1
  · have he : 0 < (width q.1).re := by rwa [width_re]
    rw [family,dif_pos he]
    filter_upwards [wave_ae he q.2] with x hx
    rw [width_re] at hx
    fin_cases i <;> simp [shape,hx.2.1,hx.2.2.1,hx.2.2.2,hx.1]
  · rw [family,dif_neg (by rwa [width_re])]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane₂)] with x hx
    have hs : √(q.1.1/π) = 0 := sqrt_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) pi_pos.le)
    simp only [hx,Pi.zero_apply,shape,gaussian,width_re,hs,Complex.ofReal_zero,zero_mul,mul_zero]

private theorem family_inner_measurable (i : Fin 4) (f : PlaneH) :
    StronglyMeasurable (fun q : Params => ⟪f,family q.1 q.2 i⟫_ℂ) := by
  have he : (fun q : Params => ⟪f,family q.1 q.2 i⟫_ℂ) =
      fun q => ∫ x : Plane₂, ⟪f x,shape i q x⟫_ℂ := by
    ext q
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [shape_ae i q] with x hx
    rw [hx]
  rw [he]
  apply StronglyMeasurable.integral_prod_right
  exact ((Lp.stronglyMeasurable f).comp_measurable measurable_snd).inner
    (shape_cont i).stronglyMeasurable

theorem family_measurable (i : Fin 4) :
    StronglyMeasurable (fun q : Params => family q.1 q.2 i) := by
  let e := Radial.planeBasis
  let f (j : ℕ × ℕ) (q : Params) := ⟪e j,family q.1 q.2 i⟫_ℂ • e j
  have hm (j : ℕ × ℕ) : StronglyMeasurable (f j) :=
    (family_inner_measurable i (e j)).smul_const _
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun s : Finset (ℕ × ℕ) => ∑ j ∈ s, f j)
    (fun s => s.stronglyMeasurable_sum fun j _ => hm j) (tendsto_pi_nhds.mpr fun q => ?_)
  simp only [Finset.sum_apply,f,← HilbertBasis.repr_apply_apply]
  exact e.hasSum_repr (family q.1 q.2 i)

end Strichartz.Free.Six
