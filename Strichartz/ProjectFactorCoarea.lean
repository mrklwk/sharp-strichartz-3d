module

public import Strichartz.ProjectFactorLevels
import all Strichartz.ProjectFactorLevels

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # From regular-level inequalities to the integrated comparison

The density ρ is per unit x with the piecewise parametrization level(x).
P is the level perimeter divided by π, and H is the integral of the
reciprocal log gradient along the level divided by π. We use only the
integrated coarea formula and almost-everywhere level inequalities. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Projection.Model

structure Coarea (μ ρ : ℝ → ℝ) : Prop where
  order : AntitoneOn μ (Ioo 0 1)
  diff : ∀ x y, 0 < x → x ≤ y → y < 1 →
    IntegrableOn ρ (Ioc x y) ∧ (∫ t in Ioc x y, ρ t) = μ x - μ y
  regular : ∀ᵐ x ∂volume.restrict (Ioo 0 1), 0 < μ x →
    ∃ P H : ℝ, ρ x * level x = H * jac x ∧
      4*μ x ≤ P^2 ∧ P^2 ≤ 4*μ x * H ∧
      (u < x → x*μ x ≤ (1-x)^2 * H)

variable {μ ρ : ℝ → ℝ}

theorem Coarea.low_bound (hc : Coarea μ ρ) {x y : ℝ} (hx : 0 < x)
    (h : x ≤ y) (hy : y ≤ u) (hp : 0 < μ y) :
    μ y + log y ≤ μ x + log x := by
  have hy' := hy.trans_lt u₁
  have hy₀ := hx.trans_le h
  obtain ⟨hi,he⟩ := hc.diff x y hx h hy'
  have ht : Ioc x y ⊆ Ioo 0 1 := fun t k => ⟨hx.trans k.1,k.2.trans_lt hy'⟩
  have hb : ∀ᵐ t ∂volume.restrict (Ioc x y), t⁻¹ ≤ ρ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset ht hc.regular] with t h₁ h₂
    have hm := hp.trans_le (hc.order (ht h₁) ⟨hy₀,hy'⟩ h₁.2)
    obtain ⟨P,H,hd,hP,hH,_⟩ := h₂ hm
    have hg : 1 ≤ H := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*μ t by positivity)
      rw [mul_one]
      exact hP.trans hH
    rw [level,if_pos (h₁.2.trans hy),jac,if_pos (h₁.2.trans hy),← mul_assoc] at hd
    rw [inv_le_iff_one_le_mul₀ (ht h₁).1]
    exact hg.trans_eq (mul_right_cancel₀ (exp_pos _).ne' hd).symm
  have hn : (0:ℝ) ∉ uIcc x y := by rw [uIcc_of_le h]; exact fun k => hx.not_ge k.1
  have hi' : IntervalIntegrable (fun t : ℝ => t⁻¹) volume x y :=
    (continuousOn_id.inv₀ (fun _ h₁ h₂ => hn (h₂ ▸ h₁))).intervalIntegrable
  have hmono := integral_mono_ae hi'.1 hi hb
  rw [← intervalIntegral.integral_of_le h,integral_inv_of_pos hx hy₀,
    log_div hy₀.ne' hx.ne', he] at hmono
  linarith only [hmono]

theorem Coarea.high_bound (hc : Coarea μ ρ) {x y : ℝ} (hx : u ≤ x)
    (h : x ≤ y) (hy : y < 1) (hp : 0 < μ y) :
    μ y / (1-y) ≤ μ x / (1-x) := by
  have hx₀ := u₀.trans_le hx
  have hy₀ := hx₀.trans_le h
  let R := fun t => μ t / (1-t)
  let S := R '' Icc x y
  have hpos (t : ℝ) (ht : t ∈ Icc x y) : 0 < μ t :=
    hp.trans_le (hc.order ⟨hx₀.trans_le ht.1,ht.2.trans_lt hy⟩ ⟨hy₀,hy⟩ ht.2)
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (div_pos (hpos t ht) (sub_pos.mpr (ht.2.trans_lt hy))).le
  let m := sInf S
  have hm (t : ℝ) (ht : t ∈ Icc x y) : m ≤ R t :=
    csInf_le hb (show R t ∈ S from ⟨t,ht,rfl⟩)
  have hmy : m*(1-y) ≤ μ y := (le_div_iff₀ (sub_pos.mpr hy)).mp (hm y ⟨h,le_rfl⟩)
  have hnew : m + (μ y - m*(1-y)) ≤ m := by
    apply le_csInf (show S.Nonempty from ⟨R x,x,⟨le_rfl,h⟩,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    have hz₀ := hx₀.trans_le hz.1
    obtain ⟨hi,he⟩ := hc.diff z y hz₀ hz.2 hy
    have ht : Ioc z y ⊆ Ioo 0 1 := fun t k => ⟨hz₀.trans k.1,k.2.trans_lt hy⟩
    have hd : ∀ᵐ t ∂volume.restrict (Ioc z y), m ≤ ρ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset ht hc.regular] with t h₁ h₂
      have hu := (hx.trans hz.1).trans_lt h₁.1
      have ht' : t ∈ Icc x y := ⟨hz.1.trans h₁.1.le,h₁.2⟩
      obtain ⟨P,H,h₃,_,_,h₄⟩ := h₂ (hpos t ht')
      rw [level,if_neg hu.not_ge,jac,if_neg hu.not_ge,← mul_assoc,← mul_assoc] at h₃
      have hh := mul_right_cancel₀ (exp_pos _).ne' h₃
      apply (hm t ht').trans
      apply (div_le_iff₀ (sub_pos.mpr (ht h₁).2)).mpr
      apply le_of_mul_le_mul_left _ (ht h₁).1
      apply (h₄ hu).trans_eq
      linarith only [congrArg (fun a => a*(1-t)) hh]
    have hi' : IntegrableOn (fun _ => m) (Ioc z y) := integrableOn_const measure_Ioc_lt_top.ne
    have hmono := integral_mono_ae hi' hi hd
    rw [he,setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
      (sub_nonneg.mpr hz.2),smul_eq_mul] at hmono
    apply (le_div_iff₀ (sub_pos.mpr (hz.2.trans_lt hy))).mpr
    linarith only [hmono,mul_nonneg hz₀.le (sub_nonneg.mpr hmy)]
  apply le_trans _ (hm x ⟨le_rfl,h⟩)
  exact (div_le_iff₀ (sub_pos.mpr hy)).mpr (by linarith only [hnew])

theorem Coarea.shape (hc : Coarea μ ρ) : Shape μ :=
  ⟨fun _ _ => hc.low_bound,fun _ _ => hc.high_bound⟩

end Strichartz.Projection.Model
