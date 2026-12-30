module

public import Strichartz.SignPlaneRadial
import all Strichartz.SignPlaneRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Schur kernel really is the planar Laguerre integral. The finite
dilation formula avoids any exchange of generating series and integrals. -/
noncomputable section
open MeasureTheory Finset Real
namespace Strichartz.Projection.Schur.Planar
open Free.Gauss.Spectrum

def coeff (p : ℝ) (l i t : ℕ) :=
  bin (i+shape l) (i-t) * p^(i-t) * (1-p)^t

theorem dilate (p : ℝ) (l i : ℕ) (x : ℝ) :
    lag (shape l) i ((1-p)*x) =
      ∑ t ∈ range (i+1), coeff p l i t * lag (shape l) t x := by
  rw [lag_scale]
  have he := sum_range_reflect (fun t => scale (shape l) (1-p) i t * lag (shape l) (i-t) x)
    (i+1)
  rw [Nat.add_sub_cancel] at he
  rw [← he]
  exact sum_congr rfl (fun t ht => by
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp ht)),scale,
      Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp ht)),sub_sub_cancel,coeff])

theorem coeff_left (p : ℝ) {l i t : ℕ} (ht : t ≤ i) :
    coeff p l i t * modeSq t l = modeSq i l * atom p i t := by
  unfold coeff modeSq atom
  linear_combination p^(i-t) * (1-p)^t * rise 1 l * weight_split (shape l) ht

theorem coeff_right (p : ℝ) {l j t : ℕ} (ht : t ≤ j) :
    (1-p)^l * coeff p l j t = atom p (j+l) (t+l) := by
  rw [coeff,shape,← Nat.cast_add,bin_nat (show j-t ≤ j+l by omega),
    Nat.choose_symm_of_eq_add (show j+l = j-t+(t+l) by omega),atom,
    Nat.add_sub_add_right,pow_add]
  ring

private def term (p : ℝ) (l i j t u : ℕ) (x : ℝ) :=
  (coeff p l i t * coeff p l j u) * (x^l * lag (shape l) t x * lag (shape l) u x)

private theorem term_int (p : ℝ) (l i j t u : ℕ) :
    Integrable (term p l i j t u) law :=
  (moments.orthogonal l t u).1.const_mul _

private theorem expand (p : ℝ) (l i j : ℕ) (x : ℝ) :
    x^l * lag (shape l) i ((1-p)*x) * lag (shape l) j ((1-p)*x) =
      ∑ t ∈ range (i+1), ∑ u ∈ range (j+1), term p l i j t u x := by
  rw [dilate,mul_sum,sum_mul,dilate]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  unfold term
  ring

theorem int_dilate (p : ℝ) (l i j : ℕ) :
    Integrable (fun x => x^l * lag (shape l) i ((1-p)*x) * lag (shape l) j ((1-p)*x))
      law := by
  simp_rw [expand]
  exact integrable_finsetSum _ fun t _ =>
    integrable_finsetSum _ fun u _ => term_int p l i j t u

theorem lag_integral (p : ℝ) (l i j : ℕ) :
    (1-p)^l * (∫ x, x^l * lag (shape l) i ((1-p)*x) * lag (shape l) j ((1-p)*x) ∂law) =
      modeSq i l * entry p l i j := by
  simp_rw [expand]
  rw [integral_finsetSum _ (fun t _ =>
    integrable_finsetSum _ (fun u _ => term_int p l i j t u)),entry,mul_sum,mul_sum]
  have he (t u : ℕ) : (∫ x, term p l i j t u x ∂law) =
      (coeff p l i t * coeff p l j u) * (if t = u then modeSq t l else 0) := by
    unfold term
    rw [integral_const_mul,(moments.orthogonal l t u).2]
  refine sum_congr rfl fun t ht => ?_
  rw [integral_finsetSum _ (fun u _ => term_int p l i j t u)]
  rcases le_or_gt t j with hj|hj
  · rw [sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · rw [he,if_pos rfl,← coeff_right p hj,← mul_assoc (modeSq i l),
        ← coeff_left p (Nat.le_of_lt_succ (mem_range.mp ht))]
      ring
    · intro u _ hu
      rw [he,if_neg (Ne.symm hu),mul_zero]
  · rw [atom_eq_zero (Nat.add_lt_add_right hj l),mul_zero,mul_zero]
    rw [sum_eq_zero,mul_zero]
    intro u hu
    rw [mem_range] at hu
    rw [he,if_neg (show t ≠ u by omega),mul_zero]


def mode (l n : ℕ) (x : ℝ) :=
  √(x^l) * lag (shape l) n x / √(modeSq n l)

theorem mode_product {p : ℝ} (hp : p ≤ 1) (l i j : ℕ) :
    (fun x => mode l i ((1-p)*x) * mode l j ((1-p)*x)) =ᵐ[law]
      fun x => (1-p)^l * (x^l * lag (shape l) i ((1-p)*x) * lag (shape l) j ((1-p)*x)) /
        (√(modeSq i l) * √(modeSq j l)) := by
  have h : law ≪ volume.restrict (Set.Ioi 0) := withDensity_absolutelyContinuous _ _
  filter_upwards [(ae_restrict_mem measurableSet_Ioi).filter_mono h.ae_le] with x hx
  have hx' : 0 < x := hx
  have hy := pow_nonneg (mul_nonneg (sub_nonneg.mpr hp) hx'.le) l
  unfold mode
  rw [div_mul_div_comm,mul_mul_mul_comm,mul_self_sqrt hy,mul_pow]
  ring

theorem integral_mode {p : ℝ} (hp : p ≤ 1) (l i j : ℕ) :
    (∫ x, mode l i ((1-p)*x) * mode l j ((1-p)*x) ∂law) = V p l i j := by
  rw [integral_congr_ae (mode_product hp l i j),integral_div,integral_const_mul,lag_integral,
    modeSq_eq,modeSq_eq,sqrt_mul (by positivity),sqrt_mul (by positivity),
    mul_mul_mul_comm (√(l.factorial:ℝ)),mul_self_sqrt (by positivity),mul_assoc,
    mul_div_mul_left _ _ (by positivity : (l.factorial:ℝ) ≠ 0),V]

end Strichartz.Projection.Schur.Planar
