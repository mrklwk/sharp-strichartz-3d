module

public import Strichartz.SharpGaussLimit
import all Strichartz.SharpGaussLimit
public import Strichartz.SharpGaussNearest
import all Strichartz.SharpGaussNearest
public import Strichartz.SharpGaussPure
import all Strichartz.SharpGaussPure
public import Strichartz.SharpExtract
import all Strichartz.SharpExtract

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Normalizing the closest Gaussian at the critical overlap -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

/-- A nearest Gaussian after choosing its phase. The reciprocal overlap is c. -/
structure Closest (f g : H) (c s : ℝ) : Prop where
  unit : ‖f‖ = 1
  gauss : Gaussian g
  pos : 0 < c
  ip : (c:ℂ) * ⟪f,g⟫_ℂ = 1
  scale : c^2 = 1+s
  max : ∀ h, Gaussian h → c * ‖⟪f,h⟫_ℂ‖ ≤ 1

variable {f g : H} {c s : ℝ}

theorem Closest.real_ip (a : Closest f g c s) : c * ⟪f,g⟫_ℝ = 1 := by
  have eq : ⟪f,g⟫_ℝ = (⟪f,g⟫_ℂ).re := by
    have ht := @norm_sub_sq ℂ H _ _ _ f g
    change ‖f - g‖ ^ 2 = ‖f‖ ^ 2 - 2 * (⟪f,g⟫_ℂ).re + ‖g‖ ^ 2 at ht
    linarith only [ht,norm_sub_sq_real f g]
  rw [eq]
  simpa using congrArg Complex.re a.ip

theorem Closest.norm_ip (a : Closest f g c s) : c * ‖⟪f,g⟫_ℂ‖ = 1 := by
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.pos.le,norm_one]
    using congrArg norm a.ip

theorem Closest.nonneg (a : Closest f g c s) : 0 ≤ s := by
  have he := gauss_dist a.unit a.gauss.unit a.real_ip
  linarith only [sq_nonneg ‖c • g - f‖,he,a.scale]

theorem Closest.eq_zero (a : Closest f g c s) (hs : s = 0) : f = g := by
  have hi := gauss_dist a.unit a.gauss.unit a.real_ip
  have hc : c = 1 := by nlinarith only [a.scale,hs,a.pos]
  rw [hc,one_smul,one_pow,sub_self] at hi
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))).symm

theorem closest_at_level (hf : ‖f‖ = 1) (hl : Large f) :
    ∃ (g : H) (c s : ℝ), Closest f g c s ∧ s ≤ 809/191 := by
  obtain ⟨g₀,hg₀,hh⟩ := hl
  have hp : 0 < ‖⟪f,g₀⟫_ℂ‖ := by nlinarith [norm_nonneg ⟪f,g₀⟫_ℂ]
  obtain ⟨v,hv,hm⟩ := nearest hg₀ hp
  let r := ‖⟪f,v⟫_ℂ‖
  have hr : 0 < r := hp.trans_le (hm _ hg₀)
  obtain ⟨g,hg,he⟩ := align hv hr
  refine ⟨g,r⁻¹,(r⁻¹)^2-1,⟨hf,hg,by positivity,?_,by ring,?_⟩,?_⟩
  · rw [he,← Complex.ofReal_mul,inv_mul_cancel₀ hr.ne',Complex.ofReal_one]
  · intro h hv'
    rw [inv_mul_le_iff₀ hr,mul_one]
    exact hm h hv'
  · have hs : 191/1000 ≤ r^2 := hh.le.trans (pow_le_pow_left₀ hp.le (hm _ hg₀) 2)
    have hc : (r⁻¹)^2 ≤ 1000/191 := by
      rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [hs]
    linarith only [hc]

/-- The two mixed-moment comparisons still needed in the respective ranges. -/
def Mixed (f g : H) (c s : ℝ) : Prop :=
  (s ≤ 3/5 → second f g c ≤ 4656/10000*s*constant) ∧
  (3/5 < s → 9/8*√s*second f g c + 172/1000*|third f g c| ≤
    √s*(4459/10000*s+86/1000*(3/5))*constant)

end Strichartz.Free.Gauss
