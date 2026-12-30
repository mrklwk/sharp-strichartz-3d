module

public import Strichartz.SharpExtractYoung
import all Strichartz.SharpExtractYoung
public import Strichartz.CubePlane
import all Strichartz.CubePlane
public import Strichartz.SharpExtractNear
import all Strichartz.SharpExtractNear

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The tensor cube forces a planar concentration for small Schmidt tails

For a product g ⊗ v, the cube of the line integral is the spatial mass
of v ⊗ v ⊗ v. This yields the product bound directly in free coordinates,
with the actual supremum and without any line stability assumption.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens Variational SmoothMax

namespace Extract

theorem slice_cube (v : LineH) (t : ℝ) :
    slice (separatedInput (lineSquare v) v) t =
      (Strichartz.mass volume (fun y => lineRep v (t,y)))^3 := by
  have h := product_mass (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun z => planeRep (lineSquare v) (t,z))
    (g := fun y => lineRep v (t,y)) (v := fun y => lineRep v (t,y))
    (Cube.flow_factor_rep t v v)
  rw [slice_product,show (3:ℕ) = 2+1 by decide,pow_succ,sq]
  exact congrArg (· * Strichartz.mass volume (fun y => lineRep v (t,y))) h

theorem lower_K : 2323/10000 ≤ value J := by
  apply le_trans _ gaussian_le_value
  apply (sq_le_sq₀ (by norm_num) constant_pos.le).mp
  rw [constant,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
    show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

end Extract

namespace Decomposition
open Extract Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem leading_product_upper : 3*J d.G ≤ (1/2)*d.headPlane + value J := by
  let g := d.g o₁
  let v := d.v o₁
  let V := separatedInput (lineSquare v) v
  have hv : ‖v‖ = 1 := d.line.norm_eq_one _
  have hu : ‖V‖ = 1 := by unfold V; rw [factor_norm,lineSquare_norm,hv,one_mul,one_mul]
  obtain ⟨iF,eF⟩ := slice_full d.G
  obtain ⟨iV,eV⟩ := slice_full V
  obtain ⟨iP,eP⟩ := d.free_fourth o₁
  have hP := iP.integral_prod_left
  have hl := iF.const_mul 3
  have hr := hP.const_mul (1/2)
  have hb := integral_mono_ae hl (hr.add iV) (by
    filter_upwards [iP.prod_right_ae] with t ht
    obtain ⟨ig,eg⟩ := plane_unit (d.plane.norm_eq_one o₁) t
    have hc : 0 ≤ Strichartz.mass volume (fun y => lineRep v (t,y)) :=
      integral_nonneg fun _ => by positivity
    change 3 * slice (separatedInput g v) t ≤ _ + slice (separatedInput (lineSquare v) v) t
    rw [slice_product,slice_cube]
    exact young_slice hc ig eg ht)
  rw [integral_add' hr iV,integral_const_mul,integral_const_mul,eF,eV,
    ← integral_prod _ iP] at hb
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left eP (by norm_num)) (law.le_value hu))

theorem leading_product_lower (hm : LateMaximum n F) :
    (10*d.first - 7 - 1/100000)*value J ≤ 3*J d.G := by
  have hk := law.value_pos
  have hb := euler_deficit d.unit d.G
  have he : ⟪F,d.G⟫_ℝ = d.first := d.direction_pair o₁
  rw [he,d.G_unit,one_pow,mul_one] at hb
  have ht : value J*d.first - pairing F d.G ≤ value J/10^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb,mul_le_mul_of_nonneg_left hm.2.2.2.2 hk.le,sq_nonneg (value J)]
  linarith only [ht,pairing_bound F d.G,law.le_value d.unit]

theorem leading_plane_lower (hm : LateMaximum n F) :
    (20*d.first - 16 - 1/50000)*value J ≤ d.headPlane := by
  linarith only [d.leading_product_lower hm,d.leading_product_upper]

theorem small_tail_plane (hm : LateMaximum n F) (ht : d.t ≤ 9/50) :
    1 - d.headPlane < 29/200 := by
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have hq := pow_le_pow_left₀ ht₀ ht 2
  have hp : 9841/10000 ≤ d.first := by
    apply (sq_le_sq₀ (by norm_num) d.first_pos.le).mp
    linarith only [d.scale_id,mul_le_mul_of_nonneg_left hq (sq_nonneg d.first)]
  have hs : 20*(9841/10000:ℝ) - 16 - 1/50000 ≤ 20*d.first - 16 - 1/50000 :=
    by linarith only [hp]
  have hk := mul_le_mul hs lower_K (by norm_num) (by linarith only [hp])
  linarith only [hk,d.leading_plane_lower hm]

theorem small_tail_extract (hm : LateMaximum n F) (ht : d.t ≤ 9/50)
    {a : ℂ} {p : PlaneH} (hp : Width a p)
    (hs : 29/66*(1-d.planeHit p^2) ≤ 1-d.headPlane) :
    PlaneLarge F := by
  by_contra h
  have he := (d.near_plane_radius h hp (d.small_tail_plane hm ht) hs).1
  linarith only [ht,he]

end Decomposition
end Strichartz.Free
