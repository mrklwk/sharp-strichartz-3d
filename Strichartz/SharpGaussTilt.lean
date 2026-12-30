module

public import Strichartz.SharpGaussTangent
import all Strichartz.SharpGaussTangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Complex linear and quadratic directions at a Gaussian

A small positive radial tilt dominates the exponential of the absolute
value of the polynomial. This supplies an L² envelope common to both
signs of the tilt parameter.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace Strichartz.Free.Gauss

def Tilt (g : H) (T : R3 → ℂ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, ∃ v : H, ExponentialGaussian v ∧
    ∀ᵐ x ∂volume, v x = g x * Complex.exp (↑t * T x)

private theorem poly_bound (a b : ℂ) (L : R3 →L[ℝ] ℂ) (x : R3) :
    ‖a * (↑‖x‖:ℂ)^2 + L x + b‖ ≤ (‖a‖ + ‖L‖ + ‖b‖)*(1+‖x‖^2) := by
  refine (norm_add_le _ _).trans (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have ht : ‖x‖ ≤ 1+‖x‖^2 := by linarith only [sq_nonneg (‖x‖-1/2)]
  linarith only [L.le_opNorm x,mul_le_mul_of_nonneg_left ht (norm_nonneg L),
    norm_nonneg a,mul_nonneg (norm_nonneg b) (sq_nonneg ‖x‖)]

variable {g : H}

theorem tilt_exp (hg : Gaussian g) (a b : ℂ) (L : R3 →L[ℝ] ℂ) :
    ∃ r : ℝ, 0 < r ∧ MemLp (fun x => g x *
      (↑(Real.exp (r * ‖a * (↑‖x‖:ℂ)^2 + L x + b‖)) : ℂ)) 2 volume := by
  let d := ‖a‖ + ‖L‖ + ‖b‖
  let T := fun x : R3 => a * (↑‖x‖:ℂ)^2 + L x + b
  have ht : Tiltable g (fun x => ‖x‖^2) := by
    simpa only [one_mul,_root_.zero_apply,add_zero] using tiltable hg 1 0
  have hz : Tendsto (fun r : ℝ => ((r*d:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => ((r*d:ℝ):ℂ)) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r,⟨v,_,hv⟩,hr⟩ := ((hz.eventually ht).and self_mem_nhdsWithin).exists
  change 0 < r at hr
  have hm : Measurable (fun x => (↑(Real.exp (r * ‖T x‖)) : ℂ)) := by unfold T; fun_prop
  refine ⟨r,hr,((Lp.memLp v).const_mul (↑(Real.exp (r*d)) : ℂ)).mono
    (((Lp.stronglyMeasurable g).measurable.mul hm).aestronglyMeasurable) ?_⟩
  filter_upwards [hv] with x hx
  change ‖g x * (↑(Real.exp (r * ‖T x‖)) : ℂ)‖ ≤ ‖(↑(Real.exp (r*d)) : ℂ) * v x‖
  rw [hx,← Complex.ofReal_mul,← Complex.ofReal_exp,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_left_comm (Real.exp (r*d)),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hb : ‖T x‖ ≤ d*(1+‖x‖^2) := poly_bound a b L x
  linarith only [mul_le_mul_of_nonneg_left hb hr.le]

theorem tilt_poly (hg : Gaussian g) (a b : ℂ) (L : R3 →L[ℝ] ℂ) :
    Tilt g (fun x => a * (↑‖x‖:ℂ)^2 + L x + b) := by
  let T := fun x : R3 => a * (↑‖x‖:ℂ)^2 + L x + b
  obtain ⟨r,hr,hrm⟩ := tilt_exp hg a b L
  obtain ⟨C,A,B,hC,hA,he⟩ := hg.exponential
  have hp : Continuous (fun t : ℝ => (A-2*↑t*a).re) := by fun_prop
  filter_upwards [Metric.ball_mem_nhds 0 hr,(hp.tendsto 0).eventually
    (lt_mem_nhds (show 0 < (A-2*↑(0:ℝ)*a).re by simpa using hA))] with t ht hAt
  rw [Metric.mem_ball,dist_zero_right] at ht
  have hm : Measurable (fun x => Complex.exp (↑t*T x)) := by unfold T; fun_prop
  have hi : MemLp (fun x => g x * Complex.exp (↑t*T x)) 2 volume := by
    refine hrm.mono (((Lp.stronglyMeasurable g).measurable.mul hm).aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖g x * Complex.exp (↑t*T x)‖ ≤ ‖g x * (↑(Real.exp (r * ‖T x‖)) : ℂ)‖
    rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  refine ⟨hi.toLp _,⟨C*Complex.exp (↑t*b),A-2*↑t*a,B+(t:ℂ) • L,
    mul_ne_zero hC (Complex.exp_ne_zero _),hAt,?_⟩,hi.coeFn_toLp⟩
  filter_upwards [hi.coeFn_toLp,he] with x hx h
  rw [hx,h,mul_assoc,mul_assoc,← Complex.exp_add,← Complex.exp_add]
  simp only [T,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  congr 2
  ring

end Strichartz.Free.Gauss
