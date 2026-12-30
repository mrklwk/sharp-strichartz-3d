module

public import Strichartz.SharpGaussSpectrumRise
import all Strichartz.SharpGaussSpectrumRise

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Orthogonality and normalization from the radial moments -/
noncomputable section
open MeasureTheory Finset
namespace Strichartz.Free.Gauss.Spectrum

def GammaMoments (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ ∧ (∫ x : ℝ, x^k ∂μ) = rise (3/2) k

def order (l : ℕ) : ℝ := l+1/2

def normSq (n l : ℕ) := rise (3/2) l * bin (n+order l) n

theorem normSq_pos (n l : ℕ) : 0 < normSq n l := by
  have hp := rise_pos (x := order l + 1) (by unfold order; positivity) n
  rw [rise_bin] at hp
  exact mul_pos (rise_pos (by norm_num) _) (pos_of_mul_pos_left hp (by positivity))

variable {μ : Measure ℝ}

private theorem scaled_entry (l n k i : ℕ) (hi : i ≤ n) :
    bin (n+order l) (n-i) * ((-1:ℝ)^i / i.factorial) * rise (3/2) (l+(i+k)) =
      normSq n l * ((n.choose i:ℝ) * ((-1:ℝ)^i * rise (order l+1+i) k)) := by
  rw [rise_add,show (3/2:ℝ)+l = order l+1 by unfold order;ring,rise_add (order l+1),
    rise_bin (order l),normSq]
  have he : ((-1:ℝ)^i / i.factorial) * i.factorial = (-1:ℝ)^i :=
    div_mul_cancel₀ _ (by positivity)
  calc
    _ = (bin (n+order l) (n-i) * bin (i+order l) i) *
        (((-1:ℝ)^i / i.factorial) * i.factorial) * rise (3/2) l * rise (order l+1+i) k := by ring
    _ = _ := by rw [he,weight_split (order l) hi]; ring

theorem GammaMoments.lag_moment (h : GammaMoments μ) (l n k : ℕ) :
    Integrable (fun x => x^(l+k) * lag (order l) n x) μ ∧
      (∫ x, x^(l+k) * lag (order l) n x ∂μ) = normSq n l * diff (order l+1) n k := by
  let f := fun (i : ℕ) (x : ℝ) =>
    bin (n+order l) (n-i) * ((-1:ℝ)^i / i.factorial) * x^(l+(i+k))
  have hi (i) : Integrable (f i) μ := (h (l+(i+k))).1.const_mul _
  have he : (fun x => x^(l+k) * lag (order l) n x) =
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

private theorem orthogonal_lower (h : GammaMoments μ) (l n m : ℕ) (hm : m ≤ n) :
    Integrable (fun x => x^l * lag (order l) n x * lag (order l) m x) μ ∧
      (∫ x, x^l * lag (order l) n x * lag (order l) m x ∂μ) =
        if n = m then normSq n l else 0 := by
  let w := fun (k : ℕ) => bin (m+order l) (m-k) * ((-1:ℝ)^k / k.factorial)
  let f := fun (k : ℕ) (x : ℝ) => w k * (x^(l+k) * lag (order l) n x)
  have hi (k) : Integrable (f k) μ := (h.lag_moment l n k).1.const_mul _
  have he : (fun x => x^l * lag (order l) n x * lag (order l) m x) =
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
    linear_combination normSq n l * hsq
  · rw [if_neg hn]
    refine sum_eq_zero fun k hk => hz k ?_
    rw [mem_range] at hk
    omega

theorem GammaMoments.orthogonal (h : GammaMoments μ) (l n m : ℕ) :
    Integrable (fun x => x^l * lag (order l) n x * lag (order l) m x) μ ∧
      (∫ x, x^l * lag (order l) n x * lag (order l) m x ∂μ) =
        if n = m then normSq n l else 0 := by
  rcases le_or_gt m n with hm|hm
  · exact orthogonal_lower h l n m hm
  · have he := orthogonal_lower h l m n hm.le
    rw [if_neg hm.ne'] at he
    rw [if_neg hm.ne]
    simpa only [mul_right_comm _ (lag (order l) m _) (lag (order l) n _)] using he

end Strichartz.Free.Gauss.Spectrum
