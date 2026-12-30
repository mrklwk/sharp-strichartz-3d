module

public import Strichartz.SixProbePath
import all Strichartz.SixProbePath

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The six-copy tangent probe at an arbitrary Gaussian

The two linear vectors and the radial vector have the physical-space
formulas in `first_ae`, `second_ae` and `radial_ae`. We choose the
direction of the disk to attain the full squared projection. -/
noncomputable section
open MeasureTheory Real Metric
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe
open Gauss

theorem align (a b c : ℂ) :
    ∃ d : Direction, ‖d.u*a+d.v*b-d.β*c‖^2 = ‖a‖^2+‖b‖^2+‖c‖^2 := by
  let B := ‖a‖^2+‖b‖^2+‖c‖^2
  by_cases h : B = 0
  · have ha : ‖a‖^2 = 0 := by
      unfold B at h
      nlinarith only [h,sq_nonneg ‖a‖,sq_nonneg ‖b‖,sq_nonneg ‖c‖]
    refine ⟨⟨1,0,0,by simp⟩,?_⟩
    change ‖1*a + 0*b - 0*c‖^2 = B
    simp [ha,h]
  have hB : 0 < B := lt_of_le_of_ne (by unfold B; positivity) (Ne.symm h)
  let t := √B
  have ht : 0 < t := Real.sqrt_pos.mpr hB
  have ht' : t^2 = B := Real.sq_sqrt hB.le
  refine ⟨⟨conj a / ↑t,conj b / ↑t,-conj c / ↑t,?_⟩,?_⟩
  · simp only [norm_div,norm_neg,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg ht.le,div_pow,← add_div]
    exact (show B / t^2 = 1 by rw [ht',div_self h])
  · change ‖conj a / ↑t*a + conj b / ↑t*b - -conj c / ↑t*c‖^2 = B
    have he : conj a / ↑t*a + conj b / ↑t*b - -conj c / ↑t*c = ↑t := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,neg_mul,neg_div,
        sub_neg_eq_add,← add_div,← add_div,Complex.conj_mul',Complex.conj_mul',
        Complex.conj_mul',div_eq_iff (Complex.ofReal_ne_zero.mpr ht.ne'),← sq]
      exact_mod_cast ht'.symm
    rw [he,Complex.norm_real,Real.norm_of_nonneg ht.le,ht']

def energy (g p : PlaneH) (r : ℝ) (y : Plane₂) :=
  ‖⟪g,first p r y⟫_ℂ‖^2 + ‖⟪g,second p r y⟫_ℂ‖^2 + ‖⟪g,radial p r y⟫_ℂ‖^2

theorem curve (g : PlaneH) {a : ℂ} {p : PlaneH} {y : Plane₂}
    (hp : Width a p) (h : centered p a.re y) :
    Nonempty (Curve g (‖⟪g,p⟫_ℂ‖^2) (energy g p a.re y)) := by
  obtain ⟨d,hd⟩ := align ⟪g,first p a.re y⟫_ℂ ⟪g,second p a.re y⟫_ℂ ⟪g,radial p a.re y⟫_ℂ
  have hr := hp.2.1
  refine ⟨⟨d.K p a.re y,d.β,d.c,d.bound,d.holomorphic g h hr,?_,?_,?_,?_⟩⟩
  · exact fun z hz => as_packet hp h (d.decay_pos hr hz) (d.B z)
      (line a.re d.u d.v) (d.C z)
  · exact fun _ hz => d.norm h hr hz
  · rw [d.zero_K]
  · rw [d.derivative g h hr]
    exact hd

theorem tangent_bound {g : PlaneH} {a : ℂ} {p : PlaneH} {y : Plane₂} {m : ℝ}
    (hp : Width a p) (h : centered p a.re y) (hm : below g m) :
    energy g p a.re y ≤ 4*(m-‖⟪g,p⟫_ℂ‖^2) := by
  obtain ⟨k⟩ := curve g hp h
  exact k.estimate hm

theorem curve_at (g : PlaneH) {a : ℂ} {p : PlaneH} (hp : Width a p) :
    ∃ y, centered p a.re y ∧ Nonempty (Curve g (‖⟪g,p⟫_ℂ‖^2) (energy g p a.re y)) := by
  obtain ⟨y,h⟩ := exists_center hp
  exact ⟨y,h,curve g hp h⟩

end Strichartz.Free.Stability.SixProbe
