module

public import Strichartz.ZonalTilt
import all Strichartz.ZonalTilt
public import Strichartz.ZonalCross
import all Strichartz.ZonalCross
public import Strichartz.ZonalCos
import all Strichartz.ZonalCos

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A weighted Bessel bound for the crossed Laguerre moments.

Use a pair of opposite exponential factors in a single nonnegative square.
The mixed integral retains the original gamma measure, while the two squares
become a scaled radial moment and an ordinary orthogonal sum. -/
noncomputable section
open Real MeasureTheory Finset
namespace Strichartz.Free.Gauss.Zonal
open Spectrum

private def dilation (c : ℝ) (l : ℕ) := c^l*(c*√c)
private theorem dilation_pos {c : ℝ} (hc : 0 < c) (l : ℕ) : 0 < dilation c l := by
  unfold dilation
  positivity

private theorem change_weight (c : ℝ) (hc : 0 < c) (l : ℕ) (f : ℝ → ℝ)
    (hf : Integrable (fun x => x^l*f x) gammaLaw) :
    Integrable (fun x => exp ((1-c)*x) * (x^l * f (c*x))) gammaLaw ∧
    (∫ x, exp ((1-c)*x) * (x^l * f (c*x)) ∂gammaLaw) =
      (dilation c l)⁻¹ * ∫ x, x^l*f x ∂gammaLaw := by
  have he (x : ℝ) : exp ((1-c)*x) * (x^l * f (c*x)) =
      (c^l)⁻¹ * (exp ((1-c)*x) * ((c*x)^l * f (c*x))) := by
    rw [mul_pow]
    field_simp
  simp_rw [he]
  refine ⟨(tilt_int c hc (fun x => x^l * f x) hf).const_mul _,?_⟩
  rw [integral_const_mul,tilt c hc (fun x => x^l * f x)]
  unfold dilation
  ring

private def trial (n l : ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ range (n+1), a k * lag (order l) (n-k) x

private theorem trial_square (n l : ℕ) (a : ℕ → ℝ) :
    Integrable (fun x => x^l * trial n l a x ^ 2) gammaLaw ∧
    (∫ x, x^l * trial n l a x ^ 2 ∂gammaLaw) =
      ∑ k ∈ range (n+1), (a k)^2 * normSq (n-k) l := by
  let f := fun j k (x : ℝ) => (a j*a k) *
    (x^l * lag (order l) (n-j) x * lag (order l) (n-k) x)
  have hi (j k) : Integrable (f j k) gammaLaw :=
    (gamma_moments.orthogonal l (n-j) (n-k)).1.const_mul _
  have he (x : ℝ) : x^l * trial n l a x ^ 2 =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), f j k x := by
    rw [trial,sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold f
    ring
  simp_rw [he]
  have h (j : ℕ) : Integrable (fun x => ∑ k ∈ range (n+1), f j k x) gammaLaw :=
    integrable_finsetSum _ (fun k _ => hi j k)
  refine ⟨integrable_finsetSum _ (fun j _ => h j),?_⟩
  rw [integral_finsetSum _ (fun j _ => h j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (fun k _ => hi j k),sum_eq_single_of_mem j hj]
  · unfold f
    rw [integral_const_mul,(gamma_moments.orthogonal _ _ _).2,if_pos rfl,← sq]
  · intro k hk hk'
    simp only [mem_range] at hj hk
    unfold f
    rw [integral_const_mul,(gamma_moments.orthogonal _ _ _).2,if_neg (by omega : n-j ≠ n-k),mul_zero]

private theorem trial_cross (n l : ℕ) (a : ℕ → ℝ) :
    Integrable (fun x => x^l * lag (order l) n (3/5*x) * trial n l a (6/5*x)) gammaLaw ∧
    (∫ x, x^l * lag (order l) n (3/5*x) * trial n l a (6/5*x) ∂gammaLaw) =
      ∑ k ∈ range (n+1), a k * cross n l k := by
  let f := fun k (x : ℝ) => a k *
    (x^l * lag (order l) n (3/5*x) * lag (order l) (n-k) (6/5*x))
  have hi (k) : Integrable (f k) gammaLaw :=
    (lag_int n (n-k) l (3/5) (6/5)).const_mul _
  have he (x : ℝ) : x^l * lag (order l) n (3/5*x) * trial n l a (6/5*x) =
      ∑ k ∈ range (n+1), f k x := by
    rw [trial,mul_sum]
    exact sum_congr rfl fun k _ => by unfold f; ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun k _ => hi k),?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  exact sum_congr rfl fun k _ => by unfold f cross; rw [integral_const_mul]

private theorem tilt_square (n l : ℕ) :
    Integrable (fun x => exp ((1-4/5)*x) * (x^l * lag (order l) n (3/5*x)^2)) gammaLaw ∧
    (∫ x, exp ((1-4/5)*x) * (x^l * lag (order l) n (3/5*x)^2) ∂gammaLaw) =
      (dilation (4/5) l)⁻¹ *
        (∑ j ∈ range (n+1), scale (order l) (3/4) n j ^ 2 * normSq (n-j) l) := by
  have h := lag_int n n l (3/4) (3/4)
  simp only [mul_assoc,← sq] at h
  have h' := change_weight (4/5) (by norm_num) l
    (fun x => lag (order l) n (3/4*x)^2) h
  simp only [show ∀ x : ℝ, 3/4 * (4/5*x) = 3/5*x from fun x => by ring,
    gamma_moments.scaled_square] at h'
  exact h'

private theorem exp_square (x t u v : ℝ) (ht : 0 ≤ t) :
    2 * (t*u*v) ≤ exp ((1-4/5)*x)*(t*u^2) + exp ((1-6/5)*x)*(t*v^2) := by
  rw [show (1-6/5)*x = -((1-4/5)*x) by ring, exp_neg]
  have he := exp_pos ((1-4/5)*x)
  apply le_of_mul_le_mul_left _ he
  rw [mul_add (exp _) (exp _ * _) (_⁻¹ * _),mul_inv_cancel_left₀ he.ne']
  linarith only [mul_nonneg ht (sq_nonneg (exp ((1-4/5)*x)*u-v))]

private theorem weighted_bessel (n l : ℕ) (a : ℕ → ℝ) :
    2 * (∑ k ∈ range (n+1), a k * cross n l k) ≤
      (dilation (4/5) l)⁻¹ *
        (∑ j ∈ range (n+1), scale (order l) (3/4) n j ^ 2 * normSq (n-j) l) +
      (dilation (6/5) l)⁻¹ * (∑ k ∈ range (n+1), (a k)^2 * normSq (n-k) l) := by
  obtain ⟨hi,he⟩ := trial_cross n l a
  obtain ⟨ht,hs⟩ := tilt_square n l
  obtain ⟨hg,hf⟩ := trial_square n l a
  obtain ⟨hu,hv⟩ := change_weight (6/5) (by norm_num) l
    (fun x => trial n l a x ^ 2) hg
  rw [hf] at hv
  rw [← he,← hs,← hv,← integral_const_mul,← integral_add ht hu]
  apply integral_mono_ae (hi.const_mul 2) (ht.add hu)
  have hae : ∀ᵐ x ∂gammaLaw, 0 < x := by
    have h : gammaLaw ≪ volume.restrict (Set.Ioi 0) := withDensity_absolutelyContinuous _ _
    exact (ae_restrict_mem measurableSet_Ioi).filter_mono h.ae_le
  filter_upwards [hae] with x hx
  exact exp_square x (x^l) _ _ (by positivity)

private theorem optimized (n l : ℕ) :
    dilation (4/5) l * dilation (6/5) l *
      (∑ k ∈ range (n+1), (cross n l k)^2 / normSq (n-k) l) ≤
      (∑ j ∈ range (n+1), scale (order l) (3/4) n j ^ 2 * normSq (n-j) l) := by
  let d := dilation (6/5) l
  let a := fun k => d * cross n l k / normSq (n-k) l
  let s := ∑ k ∈ range (n+1), (cross n l k)^2 / normSq (n-k) l
  have h₁ : (∑ k ∈ range (n+1), a k * cross n l k) = d*s := by
    unfold s a
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : (∑ k ∈ range (n+1), (a k)^2 * normSq (n-k) l) = d^2*s := by
    unfold s a
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := normSq_pos (n-i) l
    field_simp
  have hd : 0 < d := dilation_pos (by norm_num : (0:ℝ) < 6/5) l
  have hd' := dilation_pos (by norm_num : (0:ℝ) < 4/5) l
  have hh := weighted_bessel n l a
  rw [h₁,h₂,show (dilation (6/5) l)⁻¹ * (d^2*s) = d*s by
    change d⁻¹ * _ = _
    field_simp] at hh
  rw [mul_assoc,← le_inv_mul_iff₀ hd']
  change d*s ≤ _
  linarith only [hh]

private theorem exact_scales (l : ℕ) :
    (18/25:ℝ)^l = ((25/24:ℝ)*√(25/24)) * (3/4:ℝ)^l *
      (dilation (4/5) l * dilation (6/5) l) := by
  have h₁ : (25/24:ℝ)*(4/5)*(6/5) = 1 := by norm_num
  have h₂ : √(25/24)*√(4/5)*√(6/5) = 1 := by
    rw [← sqrt_mul (by norm_num),← sqrt_mul (by norm_num),h₁,sqrt_one]
  have h₃ : (18/25:ℝ)^l = (3/4:ℝ)^l*(4/5:ℝ)^l*(6/5:ℝ)^l := by
    rw [← mul_pow,← mul_pow]
    congr 1
    norm_num
  rw [h₃,dilation,dilation]
  linear_combination -((3/4:ℝ)^l*(4/5:ℝ)^l*(6/5:ℝ)^l) * h₂

theorem bessel (n l : ℕ) :
    (18/25:ℝ)^l * (∑ k ∈ range (n+1), (cross n l k)^2 / normSq (n-k) l) ≤
      normSq n l * ((25/24:ℝ)*√(25/24)*(4/3 * Cost.Radial.J (2*((2*n+l)/2)+1))) := by
  have h₁ := mul_le_mul_of_nonneg_left (optimized n l) (by positivity : 0 ≤ (3/4:ℝ)^l)
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (tilt_bound n l))
    (by positivity : 0 ≤ (25/24:ℝ)*√(25/24))
  rw [exact_scales]
  linarith only [h₂]

end Strichartz.Free.Gauss.Zonal
