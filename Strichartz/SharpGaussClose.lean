module

public import Strichartz.SharpGaussIntegral
import all Strichartz.SharpGaussIntegral
public import Strichartz.SharpGaussError
import all Strichartz.SharpGaussError
public import Strichartz.SharpGaussEuler
import all Strichartz.SharpGaussEuler
public import Strichartz.SharpGaussPoint
import all Strichartz.SharpGaussPoint

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The Gaussian test for approximate maxima
No attainment of the free supremum is needed. All integrals are for the
actual spacetime representative and the loss is proportional to the deficit.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

variable {f g : H} {c s : ℝ}

theorem Moments.test (m : Moments f g c s) (hg : Gaussian g)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hu : s ≤ 809/191) (he : c^2 = 1+s) :
    (1+s)^(2/3:ℝ)*c*pairing f g ≤
      eta s*((1+s)*(1+s)^(2/3:ℝ))*J f + upper s*constant := by
  by_cases h : s ≤ 3/5
  · have hp : Majorant (9/1000) (991/1000) (691/300) (471/1000) (55/10000)
        (1125/1000) (9/100) := point_first
    rw [eta,if_pos h]
    linarith only [test_integral hp m hg hc he, m.low hs h]
  · have hp : Majorant (703/100000) (104/100) (24677/10000) (549/1000)
        (1185/100000) (10806/10000) (802/10000) := point_second
    rw [eta,if_neg h]
    linarith only [test_integral hp m hg hc he, m.high (lt_of_not_ge h) hu]

theorem Moments.close (m : Moments f g c s) (hg : Gaussian g)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hu : s ≤ 809/191) (he : c^2 = 1+s)
    (hf : ‖f‖ = 1) (hip : c * ⟪f,g⟫_ℝ = 1)
    (hd : value J - J f ≤ value J/10^14) :
    value J - constant ≤ 180000*(value J-J f) ∧
    value J*s ≤ 676*(value J-J f) := by
  have hmax := law.le_value hf
  refine compare law.value_pos gaussian_le_value (sub_nonneg.mpr hmax) hd hs hu ?_
  have hl := euler_gaussian hf hg.unit hip
  rw [he,add_sub_cancel_left] at hl
  have hle := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1+s)^(2/3:ℝ))
  have ha := mul_le_mul_of_nonneg_left hmax (mul_nonneg (eta_nonneg s)
    (by positivity : 0 ≤ (1+s)*(1+s)^(2/3:ℝ)))
  unfold lower
  linarith only [hle,ha,m.test hg hc hs hu he]

def Witness (f : H) : Prop :=
  ∃ (g : H) (c s : ℝ), Gaussian g ∧ 0 ≤ c ∧ 0 ≤ s ∧ s ≤ 809/191 ∧
    c^2 = 1+s ∧ c * ⟪f,g⟫_ℝ = 1 ∧ Moments f g c s

theorem Witness.close (w : Witness f) (hf : ‖f‖ = 1)
    (hd : value J - J f ≤ value J/10^14) :
    value J - constant ≤ 180000*(value J-J f) := by
  obtain ⟨g,c,s,hg,hc,hs,hu,he,hip,m⟩ := w
  exact (m.close hg hc hs hu he hf hip hd).1

theorem Witness.rigidity (w : Witness f) (hf : ‖f‖ = 1) (heq : J f = value J) :
    Gaussian f := by
  obtain ⟨g,c,s,hg,hc,hs,hu,he,hip,m⟩ := w
  have hp := law.value_pos
  have hd : value J - J f ≤ value J/10^14 := by rw [heq,sub_self]; positivity
  have hz := (m.close hg hc hs hu he hf hip hd).2
  rw [heq,sub_self,mul_zero] at hz
  have hs0 := le_antisymm (nonpos_of_mul_nonpos_right hz hp) hs
  have hc1 : c = 1 := by nlinarith only [hc,he,hs0]
  have h := gauss_dist hf hg.unit hip
  rw [hc1,one_smul,one_pow,sub_self] at h
  have hf' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  exact hf' ▸ hg

end Strichartz.Free.Gauss
