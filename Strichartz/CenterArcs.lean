module

public import Strichartz.CenterArcIntegral
import all Strichartz.CenterArcIntegral
public import Strichartz.ArcCombine
import all Strichartz.ArcCombine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The two-arc gain for the actual free Schmidt expansion -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate Classical
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax Extract Center

variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

variable [Countable ι] [Nonempty ι]
variable (cₐ : Coefficients) (hcₐ : cₐ.Valid)
include hcₐ

set_option maxHeartbeats 800000 in
theorem arc_center_coeff {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {I : Set ℝ} (hI : MeasurableSet I) :
    3*(cₐ.c₀*J d.G + Schmidt.cross volume (U d.G) (U d.R)) ≤
    Center.scale*(q₁*((2*cₐ.c₁)*d.headPlane + (2*cₐ.c₂)*d.mixedPlane) +
      lineRate q₀*(cₐ.c₃*(1-d.gap₆) + cₐ.c₄*(805/1000)*(1-d.gapG)) -
      ((q₁-q₀)*((2*cₐ.c₁)*(∫ t in I, d.P₄ t))) - ((lineRate q₀-lineRate q₁)*(cₐ.c₃*(∫ t in Iᶜ, d.P₆ t)+cₐ.c₄*(805/1000)*(∫ t in Iᶜ, Extract.slice d.lineCube t/constant)))) := by
  obtain ⟨iw,-⟩ := slice_full d.lineCube
  obtain ⟨ig,eg⟩ := slice_full d.G
  obtain ⟨ip,ep⟩ := d.free_fourth o₁
  obtain ⟨iq,eq⟩ := d.remainder_plane
  obtain ⟨im,em⟩ := d.free_sixth o₁
  have ij := deriv_integrable d.G d.R
  have hh := arc_coeff_integral cₐ hcₐ hq₀ hq hI ip.integral_prod_left iq.integral_prod_left
      im.integral_prod_left iw ((ig.const_mul (cₐ.c₀)).add ij.integral_prod_left)
      (by
        filter_upwards [(finite d.G).prod_right_ae,ij.prod_right_ae,ip.prod_right_ae,
          iq.prod_right_ae,im.prod_right_ae] with t hit hjt hpt hqt hmt
        refine ⟨?_,?_,?_,?_,?_⟩
        · apply integral_nonneg; intro z; dsimp; positivity
        · apply integral_nonneg; intro z; dsimp [planeDensity]; positivity
        · apply integral_nonneg; intro z; dsimp; positivity
        · unfold Extract.slice Strichartz.mass; apply integral_nonneg; intro z; dsimp; positivity
        intro q hq'
        have h := slice_bound_coeff cₐ hcₐ d t hq' hit hjt hpt hqt hmt
        rw [mean_eq,mul_pow,c_cube] at h
        simp only [Pi.add_apply,lineCube,slice_cube]
        exact h)
  rw [integral_add' (ig.const_mul _) ij.integral_prod_left, integral_const_mul,eg,
    ← integral_prod _ ij,← integral_prod _ ip, ← integral_prod _ iq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ Center.scale by
    have := law.value_pos; unfold Center.scale; positivity))
  unfold gap₆ gapG
  rw [sub_sub_cancel,sub_sub_cancel,integral_div,← (slice_full d.lineCube).2]
  exact sub_le_sub (sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ep (by have := hcₐ.c₁_pos; positivity))
        (mul_le_mul_of_nonneg_left eq (by have := hcₐ.c₂_nonneg; positivity)))
        (hq₀.trans_le hq).le) le_rfl) le_rfl) le_rfl

/-- The fourth coefficient in the time-arc data already includes the
Gaussian conversion factor 805/1000. -/
def CoefficientsMatch (r : TwoArcs.Data) (c : Center.Coefficients) : Prop :=
  r.c₀ = c.c₀ ∧ r.c₁ = c.c₁ ∧ r.c₂ = c.c₂ ∧ r.c₃ = c.c₃ ∧
    r.c₄ = c.c₄*(805/1000)

set_option maxHeartbeats 800000 in
theorem centered_coefficients {r : TwoArcs.Data} (hr : CoefficientsMatch r cₐ)
    (hq₀ : 0 < r.q₀) (hq : r.q₀ ≤ r.q₁) {I : Set ℝ} (hI : MeasurableSet I) :
    d.Centered r I := by
  have h := d.arc_center_coeff cₐ hcₐ hq₀ hq hI
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hr
  unfold Centered arcLine arcPlane TwoArcs.α
  rw [h₀,h₁,h₂,h₃,h₄]
  unfold Center.scale Center.lineRate at h
  linarith only [h]

omit hcₐ in
theorem centered_second {r : TwoArcs.Data}
    (hr : CoefficientsMatch r Coefficients.secondRow)
    (hq₀ : 0 < r.q₀) (hq : r.q₀ ≤ r.q₁) {I : Set ℝ} (hI : MeasurableSet I) :
    d.Centered r I :=
  d.centered_coefficients Coefficients.secondRow Coefficients.secondRow_valid hr hq₀ hq hI

omit hcₐ in
theorem centered_third {r : TwoArcs.Data}
    (hr : CoefficientsMatch r Coefficients.thirdRow)
    (hq₀ : 0 < r.q₀) (hq : r.q₀ ≤ r.q₁) {I : Set ℝ} (hI : MeasurableSet I) :
    d.Centered r I :=
  d.centered_coefficients Coefficients.thirdRow Coefficients.thirdRow_valid hr hq₀ hq hI

end Strichartz.Free.Decomposition
