module

public import Strichartz.CostTail
import all Strichartz.CostTail
public import Strichartz.SharpGaussSpectrumIntegral
import all Strichartz.SharpGaussSpectrumIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The angular comparison for the new variance 3/4. -/
noncomputable section
open Finset MeasureTheory Real
namespace Strichartz.Free.Gauss.Zonal
open Spectrum

def tiltI (k : ℕ) := π⁻¹ * ∫ t in (0:ℝ)..π, ((1/4:ℝ)*cos t+3/4)^k

theorem tiltI_anti : Antitone tiltI := by
  intro m n hmn
  unfold tiltI
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t _
  exact pow_le_pow_of_le_one (by linarith only [neg_one_le_cos t])
    (by linarith only [cos_le_one t]) hmn

def tiltTerm (k i : ℕ) : ℝ :=
  bin k i * cosMoment i * ((1/4:ℝ)^i * (3/4:ℝ)^(k-i))

theorem tiltTerm_nn {k i : ℕ} (hi : i ≤ k) : 0 ≤ tiltTerm k i :=
  mul_nonneg (mul_nonneg (bin_nonneg (by exact_mod_cast hi)) (cosMoment_nonneg _)) (by positivity)

theorem tiltI_sum (k : ℕ) : tiltI k = ∑ i ∈ range (k+1), tiltTerm k i := by
  let f := fun (i : ℕ) (t : ℝ) =>
    ((1/4:ℝ)^i * (3/4:ℝ)^(k-i) * ↑(k.choose i)) * cos t^i
  have hf (i) : IntervalIntegrable (f i) volume 0 π :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have he (t : ℝ) : ((1/4:ℝ)*cos t+3/4)^k = ∑ i ∈ range (k+1), f i t := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    unfold f
    ring
  unfold tiltI
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hf i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold f tiltTerm cosMoment
  rw [intervalIntegral.integral_const_mul,bin_nat (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

def tiltCoeffTerm (n l j : ℕ) :=
  bin n j * bin ((n:ℝ)+l+1/2) j *
    ((3/4:ℝ)^(2*n+l-2*j) * (1/4:ℝ)^(2*j))

def tiltCoeff (n l : ℕ) := ∑ j ∈ range (n+1), tiltCoeffTerm n l j

private theorem factor_term (n l j : ℕ) (hj : j ≤ n) :
    tiltTerm (2*n+l+1) (2*j) = (3/4) *
      (bin ((n:ℝ)+l/2) j * bin ((n:ℝ)+l/2+1/2) j *
        ((3/4:ℝ)^(2*n+l-2*j) * (1/4:ℝ)^(2*j))) := by
  unfold tiltTerm
  rw [bin_pair,show 2*((n:ℝ)+l/2)+1 = ↑(2*n+l+1:ℕ) by push_cast; ring,
    show 2*n+l+1-2*j = (2*n+l-2*j)+1 by omega,pow_succ]
  ring

private theorem even_sum (k m : ℕ) :
    (∑ i ∈ range (2*m), tiltTerm k i) = ∑ j ∈ range m, tiltTerm k (2*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => tiltTerm k (2*j))]
    simp [tiltTerm,cosMoment_odd]

theorem tiltUpper (n l : ℕ) : (3/4) * tiltCoeff n l ≤ tiltI (2*n+l+1) := by
  rw [tiltI_sum,tiltCoeff,Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), tiltTerm (2*n+l+1) (2*j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [factor_term n l j hj',tiltCoeffTerm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pair_upper n l j hj') (by positivity)) (by norm_num)
    _ ≤ _ := by
      rw [← even_sum]
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i hi _ => ?_
      exact tiltTerm_nn (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem scaled_term {n j : ℕ} (l : ℕ) (hj : j ≤ n) :
    (3/4:ℝ)^l * (scale (order l) (3/4) n j ^ 2 * normSq (n-j) l) =
      normSq n l * tiltCoeffTerm n l j := by
  have h := bin_split (order l) (n := n) (j := j) (k := 0) (by omega)
  rw [Nat.sub_zero,Nat.sub_zero,← bin_nat hj] at h
  unfold normSq scale tiltCoeffTerm
  rw [show (n:ℝ)+l+1/2 = n+order l by unfold order;ring,show (1:ℝ)-3/4 = 1/4 by norm_num,
    show 2*n+l-2*j = l+(n-j)*2 by omega,pow_add,pow_mul,
    show 2*j = j*2 by omega,pow_mul]
  linear_combination (3/4:ℝ)^l * ((1/4:ℝ)^j)^2 * ((3/4:ℝ)^(n-j))^2 *
    rise (3/2) l * bin (n+order l) j * h

theorem tilt_bound (n l : ℕ) :
    (3/4:ℝ)^l * (∑ j ∈ range (n+1), scale (order l) (3/4) n j ^ 2 * normSq (n-j) l) ≤
      normSq n l * (4/3 * Cost.Radial.J (2*((2*n+l)/2)+1)) := by
  have hI (j : ℕ) : tiltI j = Cost.Radial.J j := by
    unfold tiltI Cost.Radial.J Cost.Radial.y
    simp only [show ∀ x : ℝ, (1/4:ℝ)*cos x+3/4 = (cos x+3)/4 from fun x => by ring]
  have h := (tiltUpper n l).trans
    (tiltI_anti (show 2*((2*n+l)/2)+1 ≤ 2*n+l+1 by omega))
  rw [hI] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left (show tiltCoeff n l ≤ 4/3 *
    Cost.Radial.J (2*((2*n+l)/2)+1) by linarith only [h]) (normSq_pos n l).le)
  rw [tiltCoeff,mul_sum,mul_sum]
  exact le_of_eq (sum_congr rfl fun j hj => scaled_term l (Nat.le_of_lt_succ (mem_range.mp hj)))

end Strichartz.Free.Gauss.Zonal
