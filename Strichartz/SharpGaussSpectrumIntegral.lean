module

public import Strichartz.SharpGaussSpectrumGamma
import all Strichartz.SharpGaussSpectrumGamma

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact radial coefficients and the weighted quadratic estimate

The radial polynomials are normalized in gamma measure of shape 3/2.
The coefficient bound includes all allowed spherical harmonic orders.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Strichartz.Free.Gauss.Spectrum

theorem normSq_eq (n l : ℕ) :
    normSq n l = rise (3/2) (n+l) / n.factorial := by
  rw [Nat.add_comm n l,rise_add,show (3/2:ℝ)+l = order l+1 by unfold order; ring,
    rise_bin,normSq,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]

theorem GammaMoments.scaled_square {μ : Measure ℝ} (h : GammaMoments μ)
    (n l : ℕ) (v : ℝ) :
    (∫ x, x^l * lag (order l) n (v*x)^2 ∂μ) =
      ∑ j ∈ range (n+1), scale (order l) v n j ^ 2 * normSq (n-j) l := by
  let a := scale (order l) v n
  let L := fun j => lag (order l) (n-j)
  let f := fun j k (x : ℝ) => (a j*a k) * (x^l * L j x * L k x)
  have hi (j k) : Integrable (f j k) μ :=
    (h.orthogonal l (n-j) (n-k)).1.const_mul _
  have he (x : ℝ) : x^l * lag (order l) n (v*x)^2 =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), f j k x := by
    rw [lag_scale,sq,Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold f a L
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (fun k _ => hi j k),sum_eq_single_of_mem j hj]
  · unfold f L
    rw [integral_const_mul,(h.orthogonal _ _ _).2,if_pos rfl,← sq]
  · intro k hk hk'
    simp only [mem_range] at hj hk
    unfold f L
    rw [integral_const_mul,(h.orthogonal _ _ _).2,if_neg (by omega : n-j ≠ n-k),mul_zero]

private theorem scaled_term {n j : ℕ} (l : ℕ) (hj : j ≤ n) :
    (3/5:ℝ)^l * (scale (order l) (3/5) n j ^ 2 * normSq (n-j) l) =
      normSq n l * coeffTerm n l j := by
  have h := bin_split (order l) (n := n) (j := j) (k := 0) (by omega)
  rw [Nat.sub_zero,Nat.sub_zero,← bin_nat hj] at h
  unfold normSq scale coeffTerm
  rw [show (n:ℝ)+l+1/2 = n+order l by unfold order;ring,show (1:ℝ)-3/5 = 2/5 by norm_num,
    show 2*n+l-2*j = l+(n-j)*2 by omega,pow_add,pow_mul,
    show 2*j = j*2 by omega,pow_mul]
  linear_combination (3/5:ℝ)^l * ((2/5:ℝ)^j)^2 * ((3/5:ℝ)^(n-j))^2 *
    rise (3/2) l * bin (n+order l) j * h

def radialMode (n l : ℕ) (u : ℝ) : ℝ :=
  √(u^l) * lag (order l) n u / √(normSq n l)

theorem radialMode_sq {u : ℝ} (hu : 0 ≤ u) (n l : ℕ) :
    radialMode n l u ^ 2 = u^l * lag (order l) n u^2 / normSq n l := by
  rw [radialMode,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (normSq_pos n l).le]

theorem scaled_integral (n l : ℕ) :
    (∫ x, radialMode n l (3/5*x)^2 ∂gammaLaw) = coeff n l := by
  have hae : ∀ᵐ x ∂gammaLaw, 0 < x := by
    have hs : gammaLaw ≪ volume.restrict (Set.Ioi 0) := withDensity_absolutelyContinuous _ _
    exact (ae_restrict_mem measurableSet_Ioi).filter_mono hs.ae_le
  have h : (fun x => radialMode n l (3/5*x)^2) =ᵐ[gammaLaw] fun x =>
      (3/5:ℝ)^l * (x^l * lag (order l) n (3/5*x)^2) / normSq n l := by
    filter_upwards [hae] with x hx
    rw [radialMode_sq (by positivity),mul_pow,mul_assoc]
  rw [integral_congr_ae h,integral_div,integral_const_mul,gamma_moments.scaled_square,
    div_eq_iff (normSq_pos n l).ne',mul_comm (coeff n l),coeff,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => scaled_term l (Nat.le_of_lt_succ (mem_range.mp hj))

theorem integral_bound {n l : ℕ} (h : Allowed n l) :
    (∫ x, radialMode n l (3/5*x)^2 ∂gammaLaw) ≤ 4656/10000 := by
  rw [scaled_integral]
  exact coeff_bound h

theorem integral_sum_bound {ι : Type*} {n l : ι → ℕ} {p : ι → ℝ} {M : ℝ}
    (ha : ∀ i, Allowed (n i) (l i)) (hp : ∀ i, 0 ≤ p i) (hm : HasSum p M) :
    (∑' i, (∫ x, radialMode (n i) (l i) (3/5*x)^2 ∂gammaLaw) * p i) ≤ 4656/10000 * M := by
  simp_rw [scaled_integral]
  exact (weighted_tsum ha hp hm).2

end Strichartz.Free.Gauss.Spectrum
