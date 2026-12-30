module

public import Strichartz.ProjectFactorModel
import all Strichartz.ProjectFactorModel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # One crossing for the normalized line overlap distribution
In this file μ(x) is the area of the superlevel set at b * level(x).
The hypotheses on μ are the two integrated differential inequalities. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Projection.Model

theorem upper_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    x*exp (1-x) ≤ y*exp (1-y) := by
  have he : x ≤ y*exp (x-y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (hx.trans h))
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h)]
  apply (le_div_iff₀ (exp_pos _)).mp
  rwa [mul_div_assoc,← exp_sub,show (1-y)-(1-x)=x-y by ring]

theorem level_mono : MonotoneOn level (Ioc 0 1) := by
  intro x hx y hy h
  unfold level
  by_cases h₁ : x ≤ u
  · rw [if_pos h₁]
    by_cases h₂ : y ≤ u
    · rw [if_pos h₂]
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le
    · rw [if_neg h₂]
      exact (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
        (upper_mono u₀.le (le_of_not_ge h₂) hy.2)
  · rw [if_neg h₁,if_neg (not_le.mpr ((lt_of_not_ge h₁).trans_le h))]
    exact upper_mono hx.1.le h hy.2

theorem level_pos {x : ℝ} (hx : 0 < x) : 0 < level x := by
  unfold level
  split <;> positivity

theorem level_le_one {x : ℝ} (hx : x ∈ Ioc 0 1) : level x ≤ 1 := by
  have h := level_mono hx (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) hx.2
  simpa only [level,if_neg u₁.not_ge,sub_self,exp_zero,mul_one] using h

def density (μ : ℝ → ℝ) (x : ℝ) := jac x * μ x

structure Shape (μ : ℝ → ℝ) : Prop where
  low_order : ∀ x y, 0 < x → x ≤ y → y ≤ u → 0 < μ y →
    μ y + log y ≤ μ x + log x
  high_order : ∀ x y, u ≤ x → x ≤ y → y < 1 → 0 < μ y →
    μ y / (1-y) ≤ μ x / (1-x)

variable {μ : ℝ → ℝ}

theorem low_compare {x : ℝ} (hx : x ≤ u) :
    model x < density μ x ↔ L < μ x + log x := by
  unfold model density jac
  rw [if_pos hx,if_pos hx,low,mul_lt_mul_iff_right₀ (exp_pos _)]
  exact sub_lt_iff_lt_add

theorem high_compare {x : ℝ} (hx : u ≤ x) (hx' : x < 1) :
    model x < density μ x ↔ K < μ x / (1-x) := by
  have he : model x < density μ x ↔ K*(1-x) < μ x := by
    unfold model density jac
    rcases hx.eq_or_lt with rfl|h
    · rw [if_pos le_rfl,if_pos le_rfl,low,mul_lt_mul_iff_right₀ (exp_pos _),L,add_sub_cancel_right]
    · rw [if_neg h.not_ge,if_neg h.not_ge,high]
      have hn : 0 < 1-x := sub_pos.mpr hx'
      rw [show K*(1-x)^2*exp (1-x) = ((1-x)*exp (1-x))*(K*(1-x)) by ring,
        mul_lt_mul_iff_right₀ (mul_pos hn (exp_pos _))]
  exact he.trans (lt_div_iff₀ (sub_pos.mpr hx')).symm

theorem positive_end {y : ℝ} (hy : y ∈ Ioc 0 1)
    (hd : model y < density μ y) : y < 1 := by
  rcases hy.2.eq_or_lt with rfl|h
  · simp [model,density,jac,high,u₁.not_ge] at hd
  exact h

theorem Shape.crossing (hs : Shape μ) {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1)
    (h : x ≤ y) (hd : model y < density μ y) : model x < density μ x := by
  have hk : 0 < K := div_pos (sub_pos.mpr u₁) u₀
  by_cases h₁ : y ≤ u
  · have hd' := (low_compare h₁).mp hd
    have hm : 0 < μ y := by
      unfold L at hd'
      linarith only [hd',log_le_log hy.1 h₁,mul_pos hk (sub_pos.mpr u₁)]
    apply (low_compare (h.trans h₁)).mpr
    exact hd'.trans_le (hs.low_order x y hx.1 h h₁ hm)
  · have hy' := positive_end hy hd
    have hd' := (high_compare (le_of_not_ge h₁) hy').mp hd
    have hm : 0 < μ y := (mul_pos hk (sub_pos.mpr hy')).trans ((lt_div_iff₀
      (sub_pos.mpr hy')).mp hd')
    by_cases h₂ : u ≤ x
    · apply (high_compare h₂ (h.trans_lt hy')).mpr
      exact hd'.trans_le (hs.high_order x y h₂ h hy' hm)
    · have hu := hd'.trans_le (hs.high_order u y le_rfl (le_of_not_ge h₁) hy' hm)
      have ht := (lt_div_iff₀ (sub_pos.mpr u₁)).mp hu
      have hm' := (mul_pos hk (sub_pos.mpr u₁)).trans ht
      have hxu := le_of_not_ge h₂
      apply (low_compare hxu).mpr
      exact (add_lt_add_left ht _).trans_le (hs.low_order x u hx.1 hxu le_rfl hm')


theorem Shape.threshold (hs : Shape μ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x ∈ Ioc 0 1,
      level x*density μ x - level x*model x ≤ t*(density μ x-model x) := by
  let S := insert (0:ℝ) {z | ∃ x ∈ Ioc 0 1, model x < density μ x ∧ z = level x}
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro z (rfl|⟨x,hx,_,rfl⟩)
    · exact zero_le_one
    · exact level_le_one hx
  refine ⟨sSup S,le_csSup hb (show 0 ∈ S by exact Or.inl rfl),?_⟩
  intro x hx
  rw [← mul_sub]
  by_cases h : model x < density μ x
  · have hm : level x ∈ S := Or.inr ⟨x,hx,h,rfl⟩
    exact mul_le_mul_of_nonneg_right (le_csSup hb hm) (sub_nonneg.mpr h.le)
  · have hm : sSup S ≤ level x := by
      apply csSup_le (show S.Nonempty from ⟨0,Or.inl rfl⟩)
      rintro z (rfl|⟨y,hy,hp,rfl⟩)
      · exact (level_pos hx.1).le
      · exact level_mono hy hx (le_of_not_ge (fun hxy => h (hs.crossing hx hy hxy hp)))
    exact mul_le_mul_of_nonpos_right hm (sub_nonpos.mpr (le_of_not_gt h))

theorem Shape.comparison (hs : Shape μ)
    (hi : IntegrableOn (density μ) (Ioc 0 1))
    (hm : IntegrableOn (fun x => level x*density μ x) (Ioc 0 1))
    (ha : (∫ x in Ioc 0 1, density μ x) ≤ 1/b) :
    4*b^2*(∫ x in Ioc 0 1, level x*density μ x) ≤ modelMass := by
  obtain ⟨t,ht,he⟩ := hs.threshold
  have h := setIntegral_mono_on (hm.sub model_moment.1) ((hi.sub model_area.1).const_mul t)
    measurableSet_Ioc he
  simp only [Pi.sub_apply] at h
  rw [integral_sub hm model_moment.1,integral_const_mul,integral_sub hi model_area.1] at h
  have hn := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (ha.trans model_area.2.le))
  rw [← model_moment.2]
  exact mul_le_mul_of_nonneg_left (sub_nonpos.mp (h.trans hn)) (by positivity)

end Strichartz.Projection.Model
