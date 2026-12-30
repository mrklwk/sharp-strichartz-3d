module

public import Strichartz.SixCenterMeas
import all Strichartz.SixCenterMeas
public import Strichartz.SixRadial
import all Strichartz.SixRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Computing the squared coefficient by first integrating the center -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six
open ProductL2 Radial

variable (n : ℕ) (F : Full) (i : Fin 4)

def weighted (q : Params) := ‖⟪test n q.1 q.2 i,F⟫_ℂ‖^2 / (4*π*q.1.1^2)

def afterCenter (t : ℝ × ℝ) :=
  let k := (n:ℝ)+3
  let b := ‖R n 1 0 F t‖^2
  let c := ‖R n (n+2) (-1) F t‖^2
  (if i = 3 then (b+c)/k^3 else b/k^2) / (4*π*t.1^2)

theorem test_basic (t : ℝ × ℝ) (p : PhaseSpace) (hi : i ≠ 3) :
    ⟪test n t p i,F⟫_ℂ = ⟪family t (√((n:ℝ)+3) • p) i,R n 1 0 F t⟫_ℂ := by
  simp only [test,if_neg hi,inner_R]

theorem test_radial (t : ℝ × ℝ) (p : PhaseSpace) :
    ⟪test n t p 3,F⟫_ℂ =
      (⟪family t (√((n:ℝ)+3) • p) 3,R n 1 0 F t⟫_ℂ +
       ⟪family t (√((n:ℝ)+3) • p) 0,R n (n+2) (-1) F t⟫_ℂ) / (↑√((n:ℝ)+3):ℂ) := by
  simp only [test,if_true,inner_smul_left,inner_add_left,inner_R,map_inv₀,
    Complex.conj_ofReal,div_eq_inv_mul]

theorem test_vertical {t : ℝ × ℝ} (ht : 0 < t.1) :
    Integrable (fun p => weighted n F i (t,p)) ∧
    (∫ p, weighted n F i (t,p)) = afterCenter n F i t := by
  have ha : 0 < (width t).re := by rwa [width_re]
  have hk : 0 < (n:ℝ)+3 := by positivity
  by_cases hi : i = 3
  · subst i
    obtain ⟨h₁,h₂⟩ := wave_radial ha _ hk (R n 1 0 F t) (R n (n+2) (-1) F t)
    simp only [weighted,afterCenter,if_true,test_radial,family_eq ht]
    refine ⟨h₁.div_const _,?_⟩
    rw [integral_div,h₂]
  · obtain ⟨h₁,h₂⟩ := wave_frame ha _ hk (R n 1 0 F t) i
    simp only [weighted,afterCenter,if_neg hi,test_basic _ _ _ _ _ hi,family_eq ht]
    refine ⟨h₁.div_const _,?_⟩
    rw [integral_div,h₂]

theorem afterCenter_integral :
    Integrable (afterCenter n F i) parameters ∧
    (∫ t, afterCenter n F i t ∂parameters) = ‖F‖^2 / (((n:ℝ)+3)^2*(n+1)) := by
  obtain ⟨hb,eb⟩ := contraction_basic n F
  obtain ⟨hc,ec⟩ := contraction_tangent n F
  unfold afterCenter
  by_cases hi : i = 3
  · simp only [if_pos hi,div_right_comm _ (((n:ℝ)+3)^3) (4*π*(_ : ℝ)^2)]
    simp only [add_div]
    refine ⟨(hb.div_const _).add (hc.div_const _),?_⟩
    rw [integral_add (hb.div_const _) (hc.div_const _),integral_div,integral_div,
      eb,ec]
    field_simp
    ring
  · simp only [if_neg hi,div_right_comm _ (((n:ℝ)+3)^2) (4*π*(_ : ℝ)^2)]
    refine ⟨hb.div_const _,?_⟩
    rw [integral_div,eb]
    field_simp

end Strichartz.Free.Six
