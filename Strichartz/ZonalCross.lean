module

public import Strichartz.SharpGaussSpectrumIntegral
import all Strichartz.SharpGaussSpectrumIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Cross integrals of two scaled radial Laguerre polynomials -/
noncomputable section
open Real MeasureTheory Finset
namespace Strichartz.Free.Gauss.Zonal
open Spectrum

def cross (n l k : ℕ) :=
  ∫ x, x^l * lag (order l) n (3/5*x) * lag (order l) (n-k) (6/5*x) ∂gammaLaw

private def summand (n m l : ℕ) (u v : ℝ) (j i : ℕ) (x : ℝ) :=
  (scale (order l) u n j * scale (order l) v m i) *
    (x^l * lag (order l) (n-j) x * lag (order l) (m-i) x)

private theorem lag_expand_both (n m l : ℕ) (u v x : ℝ) :
    x^l * lag (order l) n (u*x) * lag (order l) m (v*x) =
      ∑ j ∈ range (n+1), ∑ i ∈ range (m+1), summand n m l u v j i x := by
  rw [lag_scale,mul_sum,sum_mul,lag_scale]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold summand
  ring

private theorem summand_int (n m l : ℕ) (u v : ℝ) (j i : ℕ) :
    Integrable (summand n m l u v j i) gammaLaw :=
  (gamma_moments.orthogonal l (n-j) (m-i)).1.const_mul _

theorem lag_int (n m l : ℕ) (u v : ℝ) :
    Integrable (fun x => x^l * lag (order l) n (u*x) * lag (order l) m (v*x)) gammaLaw := by
  simp_rw [lag_expand_both]
  exact integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun i _ => summand_int _ _ _ _ _ _ _

theorem cross_eq (n l k : ℕ) (hk : k ≤ n) :
    cross n l k = ∑ j ∈ Ico k (n+1), scale (order l) (3/5) n j *
      scale (order l) (6/5) (n-k) (j-k) * normSq (n-j) l := by
  unfold cross
  simp_rw [lag_expand_both]
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ fun i _ => summand_int _ _ _ _ _ _ _)]
  have he (j i : ℕ) : (∫ x, summand n (n-k) l (3/5) (6/5) j i x ∂gammaLaw) =
      scale (order l) (3/5) n j * scale (order l) (6/5) (n-k) i *
        (if n-j = n-k-i then normSq (n-j) l else 0) := by
    unfold summand
    rw [integral_const_mul,(gamma_moments.orthogonal l _ _).2]
  rw [← sum_range_add_sum_Ico _ (show k ≤ n+1 by omega)]
  have hz (j : ℕ) (hj : j ∈ range k) :
      (∫ x, ∑ i ∈ range (n-k+1), summand n (n-k) l (3/5) (6/5) j i x ∂gammaLaw) = 0 := by
    rw [integral_finsetSum _ fun i _ => summand_int _ _ _ _ _ _ _]
    refine sum_eq_zero fun i _ => ?_
    rw [mem_range] at hj
    rw [he,if_neg (show n-j ≠ n-k-i by omega),mul_zero]
  rw [sum_eq_zero hz,zero_add]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  rw [integral_finsetSum _ fun i _ => summand_int _ _ _ _ _ _ _,
    sum_eq_single_of_mem (j-k) (mem_range.mpr (by omega))]
  · rw [he,if_pos (show n-j=n-k-(j-k) by omega)]
  · intro i hi h
    rw [mem_range] at hi
    rw [he,if_neg (show n-j ≠ n-k-i by omega),mul_zero]

end Strichartz.Free.Gauss.Zonal
