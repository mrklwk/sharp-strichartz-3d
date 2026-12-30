module

public import Strichartz.WeightedLowAngularTime
import all Strichartz.WeightedLowAngularTime

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Weighted finite angular convexity, including sectors of zero mass. -/
noncomputable section
open MeasureTheory Finset
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow

variable {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem sector_square_point (D : Finset ι) (m R : ι → ℝ)
    (hm : ∀ i ∈ D,0≤m i) (hzero : ∀ i ∈ D,m i=0 → R i=0) :
    (∑ i ∈ D,R i)^2≤(∑ i ∈ D,m i)*(∑ i ∈ D,(R i)^2/m i) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul D (r:=R)
    (fun i hi => div_nonneg (sq_nonneg (R i)) (hm i hi)) hm (fun i hi => by
      by_cases hz : m i=0
      · simp [hz,hzero i hi hz]
      · exact (div_mul_cancel₀ ((R i)^2) hz).symm.le)
  simpa only [mul_comm] using h

theorem sector_square_bound (D : Finset ι) (m : ι → ℝ) (R : ι → Ω → ℝ)
    (w : Ω → ℝ) (B : ℝ) (hm : ∀ i ∈ D,0≤m i)
    (hw : ∀ t,0≤w t) (hwm : AEStronglyMeasurable w ν)
    (hRm : ∀ i ∈ D,AEStronglyMeasurable (R i) ν)
    (hzero : ∀ i ∈ D,m i=0 → ∀ t,R i t=0)
    (hi : ∀ i ∈ D,Integrable (fun t => w t*(R i t)^2) ν)
    (hb : ∀ i ∈ D,(∫ t,w t*(R i t)^2 ∂ν)≤B*(m i)^2) :
    Integrable (fun t => w t*(∑ i ∈ D,R i t)^2) ν ∧
      (∫ t,w t*(∑ i ∈ D,R i t)^2 ∂ν)≤B*(∑ i ∈ D,m i)^2 := by
  let M := ∑ i ∈ D,m i
  have hM : 0≤M := sum_nonneg hm
  have hc (t : Ω) : w t*(∑ i ∈ D,R i t)^2≤M*∑ i ∈ D,(w t*(R i t)^2)/m i := by
    have h := mul_le_mul_of_nonneg_left
      (sector_square_point D m (fun i => R i t) hm (fun i hi hz => hzero i hi hz t)) (hw t)
    convert h using 1 <;> simp only [M,mul_sum] <;>
      congr 1 <;> ext i <;> ring
  have hmajor : Integrable (fun t => M*∑ i ∈ D,(w t*(R i t)^2)/m i) ν :=
    (integrable_finsetSum D (fun i hi' => (hi i hi').div_const _)).const_mul M
  have hl : Integrable (fun t => w t*(∑ i ∈ D,R i t)^2) ν := by
    have hmeas : AEStronglyMeasurable (fun t => w t*(∑ i ∈ D,R i t)^2) ν := by
      convert (hwm.mul ((Finset.aestronglyMeasurable_sum D hRm).pow 2)) using 1
      ext t
      simp only [Pi.mul_apply,Pi.pow_apply,Finset.sum_apply]
    apply hmajor.mono' hmeas
    exact .of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw t) (sq_nonneg _))]
      exact hc t
  refine ⟨hl,?_⟩
  calc
    _ ≤ ∫ t,M*∑ i ∈ D,(w t*(R i t)^2)/m i ∂ν := integral_mono hl hmajor hc
    _ = M*∑ i ∈ D,(∫ t,w t*(R i t)^2 ∂ν)/m i := by
      rw [integral_const_mul,integral_finsetSum _ (fun i hi' => (hi i hi').div_const _)]
      simp only [integral_div]
    _ ≤ M*∑ i ∈ D,B*m i := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply sum_le_sum
      intro i hi'
      calc
        _ ≤ (B*(m i)^2)/m i := div_le_div_of_nonneg_right (hb i hi') (hm i hi')
        _ = B*m i := by
          by_cases hz : m i=0
          · simp [hz]
          · field_simp
    _ = _ := by rw [←mul_sum]; dsimp only [M]; ring

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
