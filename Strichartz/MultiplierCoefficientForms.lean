module

public import Strichartz.SchmidtMultiplierSplit
import all Strichartz.SchmidtMultiplierSplit
public import Strichartz.ReplaceApply
import all Strichartz.ReplaceApply

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact coefficient and Gram identities in the Gaussian replacement. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1600000

theorem real_smul_add_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (r s : ℝ) (x y : V) :
    ‖(r:ℂ) • x+(s:ℂ) • y‖^2=
      r^2*‖x‖^2+s^2*‖y‖^2+2*r*s*(⟪x,y⟫_ℂ).re := by
  rw [norm_add_sq (𝕜:=ℂ)]
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  change r^2*‖x‖^2+2*((s:ℂ)*((r:ℂ)*⟪x,y⟫_ℂ)).re+s^2*‖y‖^2=_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero]
  ring

namespace Decomposition
variable {F : H} {ι : Type} [Nonempty ι] (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem input_split : F=(d.first:ℂ) • d.G+(d.tail:ℂ) • d.R := by
  change F=d.first • d.G+d.tail • (d.tail⁻¹ • (F-d.first • d.G))
  rw [smul_smul,mul_inv_cancel₀ d.tail_pos.ne',one_smul]
  abel

theorem normalized_coefficient (hp : d.BestLine a p) :
    planeCoefficient p ((d.mag p:ℂ) • F)=
      d.g o₁+((d.t/d.lineHit p:ℝ):ℂ) • planeCoefficient p d.R := by
  have hh := (d.best_line_pos hp).ne'
  have hf := d.first_pos.ne'
  have hi : ⟪p,d.v o₁⟫_ℂ=(d.lineHit p:ℂ) := by
    rw [← inner_conj_symm,hp.2.1,Complex.conj_ofReal]
  have hc : (d.mag p:ℂ)*(d.first:ℂ)*(d.lineHit p:ℂ)=1 := by
    exact_mod_cast (show d.mag p*d.first*d.lineHit p=1 by
      unfold mag
      field_simp)
  have ht : (d.mag p:ℂ)*(d.tail:ℂ)=((d.t/d.lineHit p:ℝ):ℂ) := by
    unfold mag t
    push_cast
    field_simp
  have he := congrArg (fun f : H => planeCoefficient p ((d.mag p:ℂ) • f)) d.input_split
  simp only [map_add,map_smul,G,planeCoefficient_factor,hi,smul_add,smul_smul] at he
  rw [hc,one_smul,ht] at he
  simpa only [map_smul] using he

theorem replacement_coefficient (hp : d.BestLine a p) (hu : d.miss p<1) :
    planeCoefficient p ((d.mag p:ℂ) • F)-
      ((Schmidt.Replace.a*d.mag p^2:ℝ):ℂ) • d.g o₁=
      (Schmidt.Replace.q d.t (d.ratio p):ℂ) • d.g o₁+
        ((d.t/d.lineHit p:ℝ):ℂ) • planeCoefficient p d.R := by
  rw [d.normalized_coefficient hp,d.mag_sq hu]
  unfold Schmidt.Replace.q
  push_cast
  rw [sub_smul,one_smul]
  abel

omit [Nonempty ι] in
theorem coefficient_norm (p : LineH) (r s : ℝ) :
    ‖(r:ℂ) • d.g o₁+(s:ℂ) • planeCoefficient p d.R‖^2=
      r^2+s^2*‖planeCoefficient p d.R‖^2 := by
  rw [real_smul_add_norm,d.remainder_coefficient_orthogonal,d.plane.norm_eq_one]
  norm_num

omit [Nonempty ι] in
theorem coefficient_projected_norm (p : LineH) (r s : ℝ) :
    ‖planarProjectionMap (d.g o₁) ((r:ℂ) • d.g o₁+(s:ℂ) • planeCoefficient p d.R)‖^2=
      r^2*d.headPlane+s^2*‖planarProjectionMap (d.g o₁) (planeCoefficient p d.R)‖^2+
        2*r*s*(planarCrossMap (d.g o₁) (planeCoefficient p d.R)).re := by
  rw [map_add,map_smul,map_smul,real_smul_add_norm]
  have he : ‖planarProjectionMap (d.g o₁) (d.g o₁)‖^2=d.headPlane :=
    (plane_projection _ _).2.symm
  rw [he]
  rfl

omit [Nonempty ι] in
theorem coefficient_projected_half (p : LineH) :
    ‖planarProjectionMap (d.g o₁) (planeCoefficient p d.R)‖^2 ≤
      ‖planeCoefficient p d.R‖^2/2 := by
  have h := planar_orthogonal_half (d.plane.norm_eq_one o₁) (d.remainder_coefficient_orthogonal p)
  rwa [(plane_projection _ _).2] at h

end Decomposition
end Strichartz.Free
