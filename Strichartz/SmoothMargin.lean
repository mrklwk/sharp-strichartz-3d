module

public import Strichartz.SmoothSigned
import all Strichartz.SmoothSigned
public import Strichartz.SmoothSequence
import all Strichartz.SmoothSequence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Using the numerical margin before attainment

The conclusion applies to every sufficiently good unit vector. In particular it
holds eventually along every sequence of exact compact maximizers, simultaneously
for all the valid test directions and coefficients in the three-dimensional proof.
-/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Variational
open Lens SmoothMax

private theorem deficit_root {K d : ℝ} (hk : 0 < K) (hd : d ≤ K / 10^14) :
    Real.sqrt (2*K*d) < 3*K/20000000 := by
  apply (Real.sqrt_lt' (by positivity : 0 < 3*K/20000000)).2
  linarith only [mul_le_mul_of_nonneg_left hd hk.le,
    pow_pos hk 2]

/-- The derivative of the scalar polynomial at one is at most 10/3
    times its height when a ≤ 1. -/
theorem slope_cap {a β C σ : ℝ} (ha : a ≤ 1) (hC : C = (1-a)^2+β)
    (hs : 3*σ = 4-14*a+10*(a^2+β)) : 3*σ ≤ 10*C := by
  linarith only [ha,hC,hs]

/-- A uniform strict lower bound in the normalization of the free integral. -/
theorem signed_margin {f g : H} (hf : ‖f‖ = 1)
    (hd : value J - J f ≤ value J / 10^14) (hg : ‖g‖ = 1)
    {a β C σ c y : ℝ} (h : SupportingLine a β C σ) (hC : 0 < C)
    (hs : 3*σ ≤ 10*C) (hc : 0 ≤ c) (hu : c ≤ 2)
    (hy : 0 < y) (he : y^3 = c^2) (hip : c*⟪f,g⟫_ℝ = 1) :
    (999999/1000000:ℝ) * value J * y * C <
      square volume (U f) (U g) c a + β*(c^2)^2 * J g := by
  have ht := signed_deficit h hf hg hc hy.le he hip
  have hb := deficit_root law.value_pos hd
  have hs' : σ*c ≤ (20/3:ℝ)*C := by
    linarith only [hs, mul_le_mul_of_nonneg_left hu h.slope_nonneg]
  have hp := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg (2*value J*(value J-J f)))
  have hq := mul_lt_mul_of_pos_left hb (by positivity : 0 < (20/3:ℝ)*C)
  have hr := mul_lt_mul_of_pos_left (hp.trans_lt hq) hy
  linarith only [hr,ht]

/-- The margin is valid uniformly in the tests even when the maximizing
    states and the tests themselves are changing with the scale. -/
theorem regularized_margin {f : ℕ → H} (hm : ∀ n, Maximizer J (A n) (f n)) :
    ∀ᶠ n in atTop, ∀ (g : H), ‖g‖ = 1 → ∀ a β C σ c y : ℝ,
    SupportingLine a β C σ → 0 < C → 3*σ ≤ 10*C → 0 ≤ c → c ≤ 2 →
    0 < y → y^3 = c^2 → c*⟪f n,g⟫_ℝ = 1 →
      (999999/1000000:ℝ) * value J * y * C <
        square volume (U (f n)) (U g) c a + β*(c^2)^2 * J g := by
  have hp : (0:ℝ) < value J := law.value_pos
  have hl : Tendsto (fun n => value J - J (f n)) atTop (𝓝 0) := by
    simpa using (limits hm).2.2.2.const_sub (value J)
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : (0:ℝ) < value J / 10^14))]
    with n hn
  intro g hg a β C σ c y h hC hs hc hu hy he hip
  exact signed_margin (hm n).1 (le_of_lt hn) hg h hC hs hc hu hy he hip

end Strichartz.Free.Variational
