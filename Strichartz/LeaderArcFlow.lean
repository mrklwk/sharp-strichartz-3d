module

public import Strichartz.LeaderArc
import all Strichartz.LeaderArc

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

def lineCube := separatedInput (lineSquare (d.v o₁)) (d.v o₁)
def P₄ (t : ℝ) := ∫ x, 4*‖planeRep (d.g o₁) (t,x)‖^2*‖planeRep (d.g o₁) (t,x)‖^2
def P₆ (t : ℝ) := third (fun y => lineRep (d.v o₁) (t,y))
def P₁₀ (t : ℝ) := Extract.slice d.lineCube t / value J
def gap₆ := 1-∫ t, d.P₆ t
def gap₁₀ := 1-∫ t, d.P₁₀ t
def planeSaving (I : Set ℝ) (q₀ q₁ : ℝ) :=
  (q₁-q₀)*(3397/1000*(∫ t in I, d.P₄ t))
def lineSaving (I : Set ℝ) (q₀ q₁ : ℝ) :=
  (lineRate q₀-lineRate q₁)*(7047/10000*(∫ t in Iᶜ, d.P₆ t) +
     9987/10000*(805/1000)*(∫ t in Iᶜ, d.P₁₀ t))

theorem gap₆_nonneg : 0 ≤ d.gap₆ := by
  obtain ⟨hi,he⟩ := d.free_sixth o₁
  erw [if_pos rfl,integral_prod _ hi] at he
  exact sub_nonneg.mpr he

theorem gap₁₀_nonneg : 0 ≤ d.gap₁₀ := by
  have hu : ‖d.lineCube‖ = 1 := by
    rw [lineCube,factor_norm,lineSquare_norm,d.line.norm_eq_one,one_mul,one_mul]
  unfold gap₁₀ P₁₀
  rw [integral_div,(slice_full d.lineCube).2]
  exact sub_nonneg.mpr ((div_le_iff₀ law.value_pos).mpr (by rw [one_mul]; exact law.le_value hu))

variable [Countable ι] [Nonempty ι]

set_option maxHeartbeats 400000 in
theorem arc_center {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {I : Set ℝ} (hI : MeasurableSet I) :
    3*(17/10*J d.G + Schmidt.cross volume (U d.G) (U d.R)) ≤
    Center.scale*(q₁*(3397/1000*d.headPlane + 516/10000*d.mixedPlane) +
      lineRate q₀*(7047/10000*(1-d.gap₆) + 9987/10000*(805/1000)*(1-d.gap₁₀)) -
      d.planeSaving I q₀ q₁ - d.lineSaving I q₀ q₁) := by
  obtain ⟨iw,-⟩ := slice_full d.lineCube
  obtain ⟨ig,eg⟩ := slice_full d.G
  obtain ⟨ip,ep⟩ := d.free_fourth o₁
  obtain ⟨iq,eq⟩ := d.remainder_plane
  obtain ⟨im,em⟩ := d.free_sixth o₁
  have ij := deriv_integrable d.G d.R
  have hh := arc_integral hq₀ hq hI ip.integral_prod_left iq.integral_prod_left
      im.integral_prod_left iw ((ig.const_mul (17/10)).add ij.integral_prod_left)
      (by
        filter_upwards [(finite d.G).prod_right_ae,ij.prod_right_ae,ip.prod_right_ae,
          iq.prod_right_ae,im.prod_right_ae] with t hit hjt hpt hqt hmt
        refine ⟨?_,?_,?_,?_,?_⟩
        · apply integral_nonneg; intro z; dsimp; positivity
        · apply integral_nonneg; intro z; dsimp [planeDensity]; positivity
        · apply integral_nonneg; intro z; dsimp; positivity
        · unfold Extract.slice Strichartz.mass; apply integral_nonneg; intro z; dsimp; positivity
        intro q hq'
        have h := slice_bound_scale d t hq' hit hjt hpt hqt hmt
        rw [mean_eq,mul_pow,c_cube] at h
        simp only [Pi.add_apply,lineCube,slice_cube]
        exact h)
  rw [integral_add' (ig.const_mul _) ij.integral_prod_left, integral_const_mul,eg,
    ← integral_prod _ ij,← integral_prod _ ip, ← integral_prod _ iq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ Center.scale by
    have := law.value_pos; unfold Center.scale; positivity))
  unfold gap₆ gap₁₀ planeSaving lineSaving P₁₀
  rw [sub_sub_cancel,sub_sub_cancel,integral_div,integral_div]
  exact sub_le_sub (sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ep (by norm_num)) (mul_le_mul_of_nonneg_left eq (by norm_num)))
        (hq₀.trans_le hq).le) le_rfl) le_rfl) le_rfl

end Strichartz.Free.Decomposition
