module

public import Strichartz.ZonalArc
import all Strichartz.ZonalArc

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Reweighting the signed square

Use j = 2t - 1/4 in the signed square and reapply the marginal estimates to
this new combination of the leading term and its remainder. A quadratic
lower bound in t² for the cube root then gives polynomial comparisons.

The last step is a reduction to `Gauss.RefinedArc`. It still requires a
proof of the estimate in the two restricted ranges. -/
noncomputable section
open MeasureTheory
namespace Strichartz
namespace Schmidt.Reweight
set_option maxHeartbeats 2000000

def j (t : ℝ) := 2*t-1/4
def A (t : ℝ) := 2*t*R t*(1-j t)
def U (t : ℝ) := (j t)^2*(R t)^2
def Q (t : ℝ) := (1-(j t)^2)*(R t)^2 - 17/10*A t + 81/2000*(w t)^2
def last (t u x : ℝ) := 112867/300000 * (2*(U t*u + t^2*x) + U t + t^2/3)

private theorem split_sq (v r : ℂ) (t l k : ℝ) :
    ‖l • v + t • r‖^2 = ((1-k^2)*l^2)*‖v‖^2 +
      (2*t*l*(1-k))*(star v * r).re + ‖(k*l) • v + t • r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem split_point (f v r : ℂ) {t c : ℝ} (hc : c^2 = w t)
    (he : c • f = v + t • r) :
    ‖v‖^(4/3 : ℝ)*‖c • f-(3/20*c^2) • v‖^2 +
        (81/2000*(w t)^2)*‖v‖^(10/3 : ℝ) =
    Q t*‖v‖^(10/3 : ℝ) +
    A t*(17/10*‖v‖^(10/3 : ℝ) + ‖v‖^(4/3 : ℝ)*(star v * r).re) +
    ‖v‖^(4/3 : ℝ)*‖(j t*R t) • v + t • r‖^2 := by
  have hm : ‖v‖ ^ (10/3 : ℝ) = ‖v‖ ^ (4/3 : ℝ) * ‖v‖^2 := by
    rw [← Real.rpow_add_natCast' (norm_nonneg v) (by norm_num : (4/3 : ℝ) + ↑(2 : ℕ) ≠ 0)]
    norm_num
  have hv : c • f-(3/20*c^2) • v = R t • v + t • r := by
    rw [he, hc]
    simp only [R, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hv, split_sq v r t (R t) (j t), hm]
  unfold Q A
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def quad (μ : Measure Ω) (v r : Ω → ℂ) (t : ℝ) :=
  ∫ s, ‖v s‖^(4/3 : ℝ)*‖(j t*R t) • v s + t • r s‖^2 ∂μ

variable {f v r : Ω → ℂ} {c t : ℝ}

theorem integrated
    (hc : c^2 = w t)
    (he : ∀ᵐ s ∂μ, c • f s = v s + t • r s)
    (hv : Integrable (fun s => ‖v s‖^(10/3:ℝ)) μ)
    (hp : ∀ b : ℝ, Integrable (fun s => ‖f s + b • (c • v s)‖^(10/3:ℝ)) μ)
    (hf : ∀ a b : ℝ, Integrable (fun s => ‖a • v s + b • r s‖^(10/3:ℝ)) μ) :
    square μ f v c (3/20) + (81/2000*(w t)^2)*Strichartz.mass μ v =
    Q t*Strichartz.mass μ v + A t*(17/10*Strichartz.mass μ v + cross μ v r) + quad μ v r t := by
  have h₁ := mixed_scaled_integrable (a := 3/20) (f := f) (c := c) hv hp
  have h₂ := hv.const_mul (81/2000*(w t)^2)
  have h₃ := hv.const_mul (Q t)
  have h₄ := hv.const_mul (17/10)
  have h₅ := euler_integrable (μ := μ) (f := v) (g := r)
    (fun b => by simpa only [Complex.real_smul, Complex.ofReal_one, one_mul] using hf 1 b)
  have h₆ := mixed_integrable (w := fun s => (j t*Schmidt.R t) • v s + t • r s)
    hv (hf _ _)
  have h₇ := (h₄.add h₅).const_mul (A t)
  have hi := integral_congr_ae (μ := μ) (he.mono
    (fun s hs => split_point (f s) (v s) (r s) hc hs))
  simp only [Pi.add_apply] at h₇
  have h₈ := h₃.add h₇
  change Integrable (fun s => Q t*‖v s‖^(10/3 : ℝ) +
    A t*(17/10*‖v s‖^(10/3 : ℝ) + ‖v s‖^(4/3 : ℝ)*(star (v s) * r s).re)) μ at h₈
  rw [integral_add h₁ h₂, integral_add h₈ h₆, integral_add h₃ h₇] at hi
  simp only [integral_const_mul, integral_add h₄ h₅] at hi
  exact hi

end Schmidt.Reweight
namespace Free.Decomposition
open Lens Variational SmoothMax
variable {F : H} {ι : Type} (d : Decomposition F ι) [Nonempty ι] {n : ℕ}

theorem reweighted_split :
    square volume (U F) (U d.G) d.first⁻¹ (3/20) +
      (81/2000*(Schmidt.w d.t)^2)*J d.G =
    Schmidt.Reweight.Q d.t*J d.G + Schmidt.Reweight.A d.t*(17/10*J d.G +
      Schmidt.cross volume (U d.G) (U d.R)) + Schmidt.Reweight.quad volume (U d.G) (U d.R) d.t := by
  refine Schmidt.Reweight.integrated d.first_scale d.scaled_evolution (finite d.G) ?_ ?_
  · intro b
    have hl := linear_U 1 (b*d.first⁻¹) F d.G
    rw [one_smul] at hl
    refine (finite (F + (b*d.first⁻¹) • d.G)).congr ?_
    filter_upwards [hl] with z hz
    apply congrArg density
    exact hz.trans (congrArg₂ (· + ·) (one_smul ℝ (U F z))
      (smul_smul b d.first⁻¹ (U d.G z)).symm)
  · intro a b
    refine (finite (a • d.G + b • d.R)).congr ?_
    filter_upwards [linear_U a b d.G d.R] with z hz
    exact congrArg density hz

variable [Countable ι]

theorem reweighted_quadratic :
    Schmidt.Reweight.quad volume (U d.G) (U d.R) d.t ≤
      value J * Schmidt.Reweight.last d.t d.headPlane d.mixedPlane := by
  let k := Schmidt.Reweight.j d.t*Schmidt.R d.t
  let W := k • d.G + d.t • d.R
  obtain ⟨r,hr,hw,hp,hl⟩ := d.weighted_series k
  obtain ⟨ix,hx⟩ := d.plane_weighted hr hw hp
  obtain ⟨iy,hy⟩ := d.line_weighted hr hw hl
  have h := quadratic_from_moments (G := d.G) (W := W)
    (X := fun z => d.planeDensity (z.1,z.2.1)) (Y := fun z => d.lineDensity (z.1,z.2.2))
    d.product_young ix iy hx hy
  unfold Schmidt.Reweight.quad
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.trans (le_of_eq ?_))
  · filter_upwards [linear_U k d.t d.G d.R] with z hz
    dsimp only [W]
    rw [hz]
  · unfold Schmidt.Reweight.last Schmidt.Reweight.U k
    ring

end Free.Decomposition
namespace Schmidt.Reweight

set_option maxHeartbeats 2000000

theorem cube {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) (hy : 0 < y) (he : y^3 = 1+x) :
    1+x/3-x^2/9 ≤ y := by
  have hc : (1+x/3-x^2/9)^3 ≤ y^3 := by
    rw [he]
    have h (i : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg hx i)
    linarith only [h 3,h 4,h 5,pow_nonneg hx 3,pow_nonneg hx 6,pow_nonneg hx 4,pow_nonneg hx 5]
  exact le_of_not_gt fun hn => (pow_lt_pow_left₀ hn hy.le (by decide : 3 ≠ 0)).not_ge hc

def loss (t c u x : ℝ) :=
  Q t*c + A t*middle u x + last t u x -
    999999/1000000*(1+t^2/3-(t^2)^2/9)*T 1

theorem qsmall {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 23/50) :
    0 < Q t := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [Q,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem qhigh {t : ℝ} (hl : 23/50 ≤ t) (hu : t ≤ 281/500) :
    0 < Q t := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [Q,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem large {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 17/50) :
    loss t (947/1000) (171/200) (1/2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem small {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 59/200) :
    loss t (955/1000) (433/500) (1/2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem head {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 447/1000) :
    loss t (922/1000) (41/50) (1/2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem high {t : ℝ} (hl : 447/1000 ≤ t) (hu : t ≤ 281/500) :
    loss t (922/1000) (41/50) (1/2) + 28/100*(9/50+t^4/2-t^2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem coef {t : ℝ} (hl : 447/1000 ≤ t) (hu : t ≤ 281/500) :
    28/100 ≤ 112867/300000*(2*U t+3397/1000*A t) := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem mixed_large {t : ℝ} (hl : 17/50 ≤ t) (hu : t ≤ 281/500) :
    loss t (947/1000) (171/200) (8/25) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem mixed_small {t : ℝ} (hl : 59/200 ≤ t) (hu : t ≤ 281/500) :
    loss t 1 (1-ArcBounds.lo t) (3/20) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,U,A,R,j,w,ArcBounds.lo]
  linarith only [h 0 8,h 1 7,h 2 6,h 3 5,h 4 4,h 5 3,h 6 2,h 7 1,h 8 0]

theorem signs {t : ℝ} (hl : 0 ≤ t) (hu : t < 281/500) : 0 ≤ A t ∧ 0 ≤ Q t := by
  have hj : 0 ≤ 1-j t := by unfold j; linarith only [hu]
  have hr : 0 ≤ R t := by unfold R w; linarith only [pow_le_pow_left₀ hl hu.le 2]
  refine ⟨by unfold A; positivity,?_⟩
  rcases le_total t (23/50) with h|h
  · exact (qsmall hl h).le
  · exact (qhigh h hu.le).le

theorem mono {t c u x v z : ℝ} (ha : 0 ≤ A t) (hh : u ≤ v) (hx : x ≤ z) :
    loss t c u x ≤ loss t c v z := by
  have hu : 0 ≤ U t := by unfold U; positivity
  unfold loss middle last
  linarith only [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hh hu, mul_le_mul_of_nonneg_left hx (sq_nonneg t)]

theorem high_limit {t u x : ℝ} (hl : 447/1000 ≤ t) (ht : t < 281/500)
    (ha : 0 ≤ A t) (hh : u ≤ 41/50) (hx : x ≤ 1/2)
    (hm : x*(2*t^2*(1+t^2)) ≤ 1-u+3/2*t^4) :
    loss t (922/1000) u x < 0 := by
  have ht₀ : 0 ≤ t := by linarith only [hl]
  have h₂ := pow_le_pow_left₀ ht₀ ht.le 2
  have hu := coef hl ht.le
  have hi : 28/100*(2*t^2*(1+t^2)) ≤ 112867/300000*(2*t^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),sq_nonneg t]
  have he := high hl ht.le
  unfold loss middle last at he ⊢
  linarith only [he,hm,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left hx ha]

end Schmidt.Reweight

namespace Free

open Gauss Lens Variational SmoothMax Schmidt.Reweight
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}

def Refined : Prop :=
  41/50 < d.headPlane ∧ d.first^2 < 23/25 ∧
    0 < loss d.t (1/3+5000/6969*d.headPlane) d.headPlane d.mixedPlane ∧
    ((29/200 ≤ 1-d.headPlane ∧ 17/50 < d.t ∧ 8/25 < d.mixedPlane) ∨
    (1-d.headPlane < 29/200 ∧ 59/200 < d.t ∧ 3/20 < d.mixedPlane ∧ d.Separated))

theorem Refined.remaining (h : d.Refined) : d.Remaining := by
  rcases h.2.2.2 with ⟨hd,ht,_⟩|⟨hd,ht,_,hs⟩
  · exact .inl ⟨hd,by linarith only [ht]⟩
  · exact .inr ⟨hd,by linarith only [ht],hs⟩

variable [Countable ι] [Nonempty ι]
set_option maxHeartbeats 1000000

theorem refined_loss_pos (h : LateMaximum n F) {c : ℝ} (hc : J d.G ≤ c * value J) :
    0 < loss d.t c d.headPlane d.mixedPlane := by
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have ht := (d.leader h).2
  obtain ⟨ha,hq⟩ := Schmidt.Reweight.signs ht₀ ht
  let y := (Schmidt.w d.t) ^ ((3:ℝ)⁻¹)
  have hw : 0 < Schmidt.w d.t := by unfold Schmidt.w; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hw _
  have he : y^3 = Schmidt.w d.t := by
    simpa [y] using Real.rpow_inv_natCast_pow (n := 3) hw.le (by decide)
  have hu := d.late_signed h hy he
  rw [d.reweighted_split] at hu
  have hm := d.center_bound
  unfold centerEstimate at hm
  have h₂ := d.reweighted_quadratic
  have hr := mul_le_mul_of_nonneg_left (Schmidt.Reweight.cube (sq_nonneg d.t)
    (by linarith only [pow_le_pow_left₀ ht₀ ht.le 2]) hy he) law.value_pos.le
  apply lt_of_mul_lt_mul_left _ law.value_pos.le
  unfold loss
  rw [Schmidt.constants.1] at hu ⊢
  linarith only [hu,h₂,hr,mul_le_mul_of_nonneg_left hc hq,mul_le_mul_of_nonneg_left hm ha]

theorem head_improved (h : LateMaximum n F) (hm : d.MixedLimit) :
    41/50 < d.headPlane := by
  by_contra! hh
  have hc : J d.G ≤ 922/1000 * value J := by
    linarith only [d.leading_product_upper,Extract.lower_K,hh]
  have hl := d.refined_loss_pos h hc
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have ht := (d.leader h).2
  have ha := (Schmidt.Reweight.signs ht₀ ht).1
  rcases le_or_gt d.t (447/1000) with hu|hu
  · exact (Schmidt.Reweight.head ht₀ hu).not_ge (hl.le.trans (Schmidt.Reweight.mono ha hh d.mixedPlane_half))
  have hx := (le_min_iff.mp (le_min_iff.mp hm).2).1
  have ht' : 0 < d.t := by linarith only [hu]
  exact hl.not_ge (high_limit hu.le ht ha hh d.mixedPlane_half
    ((le_div_iff₀ (by positivity : 0 < 2*d.t^2*(1+d.t^2))).mp hx)).le

theorem refined_curve (h : LateMaximum n F) (hm : d.MixedLimit) :
    0 < loss d.t (1/3+5000/6969*d.headPlane) d.headPlane d.mixedPlane := by
  have hh : 0 ≤ d.headPlane := by linarith only [d.head_improved h hm]
  apply d.refined_loss_pos h
  linarith only [d.leading_product_upper,mul_le_mul_of_nonneg_right Extract.lower_K hh]

theorem refined (h : LateMaximum n F) (hm : d.MixedLimit) (hr : d.Remaining) :
    d.Refined := by
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have ha := (Schmidt.Reweight.signs ht₀ (d.leader h).2).1
  have hmass (ht : 59/200 < d.t) : d.first^2 < 23/25 := by
    have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 59/200) ht.le 2
    linarith only [d.scale_id,mul_le_mul_of_nonneg_left hi (sq_nonneg d.first)]
  refine ⟨d.head_improved h hm,?_⟩
  rcases hr with ⟨hd,_⟩|⟨hd,_,hs⟩
  · have ht : 17/50 < d.t := by
      by_contra! hu
      have hh : d.headPlane ≤ 171/200 := by linarith only [hd]
      have hc : J d.G ≤ 947/1000 * value J := by
        linarith only [d.leading_product_upper,Extract.lower_K,hh]
      exact (Schmidt.Reweight.large ht₀ hu).not_ge ((d.refined_loss_pos h hc).le.trans
        (Schmidt.Reweight.mono ha hh d.mixedPlane_half))
    refine ⟨hmass (by linarith only [ht]),d.refined_curve h hm,.inl ⟨hd,ht,?_⟩⟩
    by_contra! hx
    have hh : d.headPlane ≤ 171/200 := by linarith only [hd]
    have hc : J d.G ≤ 947/1000 * value J := by
      linarith only [d.leading_product_upper,Extract.lower_K,hh]
    exact (mixed_large ht.le (d.leader h).2.le).not_ge ((d.refined_loss_pos h hc).le.trans
      (Schmidt.Reweight.mono ha hh hx))
  · have ht : 59/200 < d.t := by
      by_contra! hu
      obtain ⟨_,_,_,hlo,_⟩ := hs
      unfold ArcBounds.lo at hlo
      have hh : d.headPlane ≤ 433/500 := by
        linarith only [hlo,pow_le_pow_left₀ ht₀ hu 2]
      have hc : J d.G ≤ 955/1000 * value J := by
        linarith only [d.leading_product_upper,Extract.lower_K,hh]
      exact (Schmidt.Reweight.small ht₀ hu).not_ge ((d.refined_loss_pos h hc).le.trans
        (Schmidt.Reweight.mono ha hh d.mixedPlane_half))
    refine ⟨hmass ht,d.refined_curve h hm,.inr ⟨hd,ht,?_,hs⟩⟩
    by_contra! hx
    obtain ⟨_,_,_,hlo,_⟩ := hs
    have hh : d.headPlane ≤ 1-ArcBounds.lo d.t := by linarith only [hlo]
    have hc : J d.G ≤ 1 * value J := by simpa only [one_mul] using law.le_value d.G_unit
    exact (mixed_small ht.le (d.leader h).2.le).not_ge ((d.refined_loss_pos h hc).le.trans
      (Schmidt.Reweight.mono ha hh hx))

end Decomposition

namespace Gauss

def RefinedArc : Prop :=
  ∀ (n : ℕ) (F : H) (ι : Type) [Countable ι] [Nonempty ι] (d : Decomposition F ι),
    LateMaximum n F → 19/25 < d.first^2 → d.t < 281/500 → d.MixedLimit →
    d.Refined → Large F ∨ PlaneLarge F

theorem arc_iff_refined : ArcEstimate ↔ RefinedArc := by
  constructor
  · intro he n F ι hi hn d h ha hb hm hr
    exact he n F ι d h ha hb hm (Decomposition.Refined.remaining d hr)
  · intro he n F ι hi hn d h ha hb hm hr
    exact he n F ι d h ha hb hm (d.refined h hm hr)

theorem compact_from_refined (hl : LineIdentification) (hs : SignedEstimate)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) : CompactOverlap :=
  compact_from_components hl hs hd ht (arc_iff_refined.mpr he)

end Gauss
end Free
end Strichartz
