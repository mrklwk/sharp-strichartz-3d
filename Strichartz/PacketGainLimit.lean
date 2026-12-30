module

public import Strichartz.PacketGain
import all Strichartz.PacketGain
public import Strichartz.PacketPolynomial
import all Strichartz.PacketPolynomial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The curvature correction for every cutoff and for general residuals

The signed right side of the mixed polynomial comparison has a
strictly positive lower bound once the column constraint holds. -/
noncomputable section
open Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Tensor PacketCancel

theorem quadratic_gain {g v : H} (hg : Gaussian g) (ht : TangentZero g v) (hc : Curvature g v) :
    quad g v ≤ (394304/1000000 * ‖v‖^2 + 61696/1000000 * (3/5)) * Lens.constant := by
  have hh {u : H} (hm : Matched g u) (ht' : TangentZero g u) (hc' : Curvature g u) :
      quad g u ≤ (394304/1000000 * ‖u‖^2 + 61696/1000000 * (3/5)) * Lens.constant := by
    obtain ⟨a,b,p,q,γ,ha,hγ,rfl,hu⟩ := hm
    obtain ⟨S,d,rfl⟩ := exists_packetSum ha b p q hu
    rw [quad, packetSum_second ha b p q hγ S d, packetSum_norm ha b p q hγ S d]
    refine (kernel_gain ha b p q hγ S d ht').trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Frame.packet_column ha b p q hγ S d ht' hc')
        (by norm_num))) Lens.constant_pos.le
  have hclosed : IsClosed {u : H | quad g u ≤
      (394304/1000000 * ‖u‖^2 + 61696/1000000 * (3/5)) * Lens.constant} :=
    isClosed_le (continuous_quad g) (by fun_prop)
  obtain ⟨u,hu,hs⟩ := matched_approx hg ht hc
  exact hclosed.mem_of_tendsto hu (.of_forall fun n => hh (hs n).1 (hs n).2.1 (hs n).2.2)

namespace PolynomialTest
variable (S : Finset R3) (z : R3 → ℂ)

private theorem gain_cut (a : R3 → ℝ) (h : Cancel S a) (N : ℕ) (hn : 4 ≤ N) :
    ∑ n ∈ range (N+1), total S a n ≤
      394304/1000000 * (∑ n ∈ range (N+1), G S a n) +
      61696/1000000 * (M S a 1 1/80 + M S a 0 2/960) := by
  have hh := sum_le_sum (s := range (N+1)) (fun n _ => gain_degree S a h n)
  have h3 : (3:ℕ) ∈ range (N+1) := mem_range.mpr (by omega)
  have h4 : (4:ℕ) ∈ range (N+1) := mem_range.mpr (by omega)
  simpa only [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos h3, if_pos h4] using hh

theorem column_eq :
    column S z =
      (M S (fun x => (z x).re) 1 1/80 + M S (fun x => (z x).re) 0 2/960) +
      (M S (fun x => (z x).im) 1 1/80 + M S (fun x => (z x).im) 0 2/960) := by
  let d := fun x => z x / ↑(exp (-‖x‖^2/4))
  have he : z = weight d := by
    funext x
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))).symm
  rw [he, re_weight, im_weight]
  exact column_arrays S d

theorem second_gain (N : ℕ) (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    second S z N ≤ 394304/1000000 * mass S z N + 61696/1000000 * column S z := by
  rw [column_eq, second, mass, sum_add_distrib, sum_add_distrib]
  linarith only [gain_cut S _ hr N hn, gain_cut S _ hi N hn]

theorem remainder_lower (N : ℕ) (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hp : column S z ≤ 3/5) :
    2308/1000000 * mass S z N + 99552/10000000 ≤ remainder (mass S z N) (second S z N) := by
  unfold remainder
  linarith only [second_gain S z N hn hr hi, hp]

theorem remainder_positive (N : ℕ) (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hp : column S z ≤ 3/5) :
    0 < remainder (mass S z N) (second S z N) := by
  have hm : 0 ≤ mass S z N :=
    sum_nonneg fun n _ => add_nonneg (G_nonneg S _ n) (G_nonneg S _ n)
  exact lt_of_lt_of_le (by positivity) (remainder_lower S z N hn hr hi hp)

end PolynomialTest
end Strichartz.Free.Gauss
