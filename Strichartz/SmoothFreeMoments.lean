module

public import Strichartz.SmoothBound
import all Strichartz.SmoothBound
public import Strichartz.PolarInverse
import all Strichartz.PolarInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Mixed free spacetime moments of the leading Schmidt factors

With the free moments normalized as below, both angular identities use
the same coefficient π/2 in the inverse lens transform. The planar
moment recovers the entry of the Gram matrix. The line moment is bounded
by the reciprocal size of the permutation orbit of the three factors.
-/
noncomputable section
open MeasureTheory Real
open scoped Classical
namespace Strichartz.Free.Decomposition
open Lens ProductL2 Collision

private theorem period_shift {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]

variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem free_fourth (i : Unit ⊕ ι) :
    Integrable (fun z => 4*‖planeRep (d.g (.inl ())) z‖^2 * ‖planeRep (d.g i) z‖^2) ∧
    (∫ z, 4*‖planeRep (d.g (.inl ())) z‖^2 * ‖planeRep (d.g i) z‖^2) ≤ d.X (.inl ()) i := by
  let p := d.g (.inl ())
  let q := d.g i
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    unfold Plane
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hm : Measurable (fourthField p q) := by
    rw [← pairOsc_sq]
    exact (measurable_pairOsc p q).norm.pow_const (2:ℕ)
  have hi := (plane_projection p q).1
  let u := fun z => 4*‖planeRep p z‖^2 * ‖planeRep q z‖^2
  have hu : Measurable u :=
    (measurable_const.mul ((planeRep_measurable p).norm.pow_const (2:ℕ))).mul
      ((planeRep_measurable q).norm.pow_const (2:ℕ))
  have how (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ Plane+2) *
        (π/2 * u (time θ,(cos θ)⁻¹ • x)) := by
    have hd : Module.finrank ℝ Plane + 2 = 4 := by simp [Plane,Module.finrank_prod]
    simp only [u,fourthField,Strichartz.Space.plane,planeOsc,if_pos ht,planeFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ+π,x) = fourthField p q (θ,-x) := by
    simp only [fourthField,Strichartz.Space.plane,planeOsc,if_neg (period_shift ht),
      if_pos ht,add_sub_cancel_right]
  obtain ⟨hiu,he⟩ := Polar.angular_inverse (show 0 < π/2 by positivity) hu hm hi how hor
  rw [show π/(2*(π/2)) = 1 by field_simp,one_mul] at he
  exact ⟨hiu,he.le⟩

theorem free_sixth (i : Unit ⊕ ι) :
    Integrable (fun z => (2*√3)*‖lineRep (d.v (.inl ())) z‖^4 * ‖lineRep (d.v i) z‖^2) ∧
    (∫ z, (2*√3)*‖lineRep (d.v (.inl ())) z‖^4 * ‖lineRep (d.v i) z‖^2) ≤
      (if i = Sum.inl () then 1 else (1/3:ℝ)) := by
  let p := d.v (.inl ())
  let q := d.v i
  have hm : Measurable (sixthField p p q) := by
    rw [← tripleOsc_sq]
    exact (measurable_tripleOsc p p q).norm.pow_const (2:ℕ)
  obtain ⟨hi,hproj⟩ := line_projection p p q
  let u := fun z => (2*√3)*‖lineRep p z‖^4 * ‖lineRep q z‖^2
  have hu : Measurable u :=
    (measurable_const.mul ((lineRep_measurable p).norm.pow_const (4:ℕ))).mul
      ((lineRep_measurable q).norm.pow_const (2:ℕ))
  have how (θ : ℝ) (ht : θ ∈ window) (x : ℝ) :
      sixthField p p q (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ ℝ+2) *
        (π/2 * u (time θ,(cos θ)⁻¹ • x)) := by
    have hc := cos_pos_of_mem_Ioo ht
    have hd : Module.finrank ℝ ℝ + 2 = 3 := by simp
    have hpow (a : ℝ) : a^4 = (a^2)^2 := pow_mul a 2 2
    simp only [u,hpow,sixthField,lineOsc,if_pos ht,lineFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd,← Real.sqrt_eq_rpow,inv_pow,Real.sq_sqrt hc.le]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : ℝ) :
      sixthField p p q (θ+π,x) = sixthField p p q (θ,-x) := by
    simp only [sixthField,lineOsc,if_neg (period_shift ht),if_pos ht,add_sub_cancel_right]
  obtain ⟨hiu,he⟩ := Polar.angular_inverse (show 0 < π/2 by positivity) hu hm hi how hor
  rw [show π/(2*(π/2)) = 1 by field_simp,one_mul,hproj] at he
  refine ⟨hiu,he.trans_le ?_⟩
  have hs := Smooth.three_symm (generators ℝ) d.line
  dsimp only [p,q]
  split_ifs with hi
  · subst i
    exact hs.one _
  · exact hs.three (Or.inr (Ne.symm hi))

end Strichartz.Free.Decomposition
