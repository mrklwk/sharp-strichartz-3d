module

public import Strichartz.SignPlaneMatrix
import all Strichartz.SignPlaneMatrix
public import Strichartz.SharpGaussSpectrumIntegral
import all Strichartz.SharpGaussSpectrumIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Planar Laguerre orthogonality, using the proof of SharpGaussSpectrumOrthogonal with shape parameter one. -/
noncomputable section
open MeasureTheory Finset
namespace Strichartz.Projection.Schur.Planar
open Free.Gauss.Spectrum

def RadialMoments (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ ∧ (∫ x : ℝ, x^k ∂μ) = rise (1:ℝ) k

def shape (l : ℕ) : ℝ := l

def modeSq (n l : ℕ) := rise (1:ℝ) l * bin (n+shape l) n

theorem modeSq_pos (n l : ℕ) : 0 < modeSq n l := by
  have hp := rise_pos (x := shape l + 1) (by unfold shape; positivity) n
  rw [rise_bin] at hp
  exact mul_pos (rise_pos (by norm_num) _) (pos_of_mul_pos_left hp (by positivity))

variable {μ : Measure ℝ}

private theorem scaled_entry (l n k i : ℕ) (hi : i ≤ n) :
    bin (n+shape l) (n-i) * ((-1:ℝ)^i / i.factorial) * rise (1:ℝ) (l+(i+k)) =
      modeSq n l * ((n.choose i:ℝ) * ((-1:ℝ)^i * rise (shape l+1+i) k)) := by
  rw [rise_add,show (1:ℝ)+l = shape l+1 by unfold shape;ring,rise_add (shape l+1),
    rise_bin (shape l),modeSq]
  have he : ((-1:ℝ)^i / i.factorial) * i.factorial = (-1:ℝ)^i :=
    div_mul_cancel₀ _ (by positivity)
  calc
    _ = (bin (n+shape l) (n-i) * bin (i+shape l) i) *
        (((-1:ℝ)^i / i.factorial) * i.factorial) * rise (1:ℝ) l * rise (shape l+1+i) k := by ring
    _ = _ := by rw [he,weight_split (shape l) hi]; ring

theorem RadialMoments.lag_moment (h : RadialMoments μ) (l n k : ℕ) :
    Integrable (fun x => x^(l+k) * lag (shape l) n x) μ ∧
      (∫ x, x^(l+k) * lag (shape l) n x ∂μ) = modeSq n l * diff (shape l+1) n k := by
  let f := fun (i : ℕ) (x : ℝ) =>
    bin (n+shape l) (n-i) * ((-1:ℝ)^i / i.factorial) * x^(l+(i+k))
  have hi (i) : Integrable (f i) μ := (h (l+(i+k))).1.const_mul _
  have he : (fun x => x^(l+k) * lag (shape l) n x) =
      fun x => ∑ i ∈ range (n+1), f i x := by
    funext x
    rw [lag,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [show -x = -1*x by ring,mul_pow,pow_add x l k,pow_add x l (i+k),pow_add x i k]
    ring
  rw [he,integral_finsetSum _ (fun i _ => hi i),diff,Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),sum_congr rfl fun i ih => ?_⟩
  unfold f
  rw [integral_const_mul,(h _).2]
  exact scaled_entry l n k i (Nat.le_of_lt_succ (mem_range.mp ih))

private theorem orthogonal_lower (h : RadialMoments μ) (l n m : ℕ) (hm : m ≤ n) :
    Integrable (fun x => x^l * lag (shape l) n x * lag (shape l) m x) μ ∧
      (∫ x, x^l * lag (shape l) n x * lag (shape l) m x ∂μ) =
        if n = m then modeSq n l else 0 := by
  let w := fun (k : ℕ) => bin (m+shape l) (m-k) * ((-1:ℝ)^k / k.factorial)
  let f := fun (k : ℕ) (x : ℝ) => w k * (x^(l+k) * lag (shape l) n x)
  have hi (k) : Integrable (f k) μ := (h.lag_moment l n k).1.const_mul _
  have he : (fun x => x^l * lag (shape l) n x * lag (shape l) m x) =
      fun x => ∑ k ∈ range (m+1), f k x := by
    funext x
    conv_lhs => rhs; unfold lag
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold f w
    rw [show -x = -1*x by ring,mul_pow,pow_add]
    ring
  rw [he,integral_finsetSum _ (fun k _ => hi k)]
  refine ⟨integrable_finsetSum _ (fun k _ => hi k),?_⟩
  have hz (k : ℕ) (hk : k < n) : (∫ x, f k x ∂μ) = 0 := by
    unfold f
    rw [integral_const_mul,(h.lag_moment _ _ _).2,diff_lower _ hk,mul_zero,mul_zero]
  by_cases hn : n = m
  · subst m
    rw [if_pos rfl,sum_range_succ,sum_eq_zero (fun k h => hz k (mem_range.mp h)),zero_add]
    unfold f w
    rw [integral_const_mul,(h.lag_moment _ _ _).2,diff_self,Nat.sub_self,bin,one_mul]
    have hsq : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    field_simp
    linear_combination modeSq n l * hsq
  · rw [if_neg hn]
    refine sum_eq_zero fun k hk => hz k ?_
    rw [mem_range] at hk
    omega

theorem RadialMoments.orthogonal (h : RadialMoments μ) (l n m : ℕ) :
    Integrable (fun x => x^l * lag (shape l) n x * lag (shape l) m x) μ ∧
      (∫ x, x^l * lag (shape l) n x * lag (shape l) m x ∂μ) =
        if n = m then modeSq n l else 0 := by
  rcases le_or_gt m n with hm|hm
  · exact orthogonal_lower h l n m hm
  · have he := orthogonal_lower h l m n hm.le
    rw [if_neg hm.ne'] at he
    rw [if_neg hm.ne]
    simpa only [mul_right_comm _ (lag (shape l) m _) (lag (shape l) n _)] using he



open Real
def law : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun x : ℝ => ENNReal.ofReal (exp (-x))

theorem rise_one (k : ℕ) : rise 1 k = k.factorial := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise,ih,Nat.factorial_succ]
    push_cast
    ring

theorem moments : RadialMoments law := by
  intro k
  have he : (∫ x, x^k ∂law) = rise 1 k := by
    rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ x in Set.Ioi (0:ℝ), exp (-x) * x^((k:ℝ)+1-1) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,add_sub_cancel_right,
          Real.rpow_natCast]
      _ = _ := by rw [← Gamma_eq_integral (by positivity),Gamma_nat_eq_factorial,rise_one]
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (rise_pos (by norm_num) _).ne'),he⟩

theorem modeSq_eq (l i : ℕ) : modeSq i l = l.factorial * C l i := by
  rw [modeSq,rise_one,shape,← Nat.cast_add,bin_nat (Nat.le_add_right _ _),C,
    Nat.choose_symm_of_eq_add (show i+l=i+l from rfl)]

end Strichartz.Projection.Schur.Planar
