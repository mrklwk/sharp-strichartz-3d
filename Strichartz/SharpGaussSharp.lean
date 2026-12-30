module

public import Strichartz.SharpGaussFinite
import all Strichartz.SharpGaussFinite
public import Strichartz.SharpGaussEquality
import all Strichartz.SharpGaussEquality
public import Strichartz.SharpExtractCases
import all Strichartz.SharpExtractCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp constant and equality cases conditional on two estimates

The constant uses just the mixed moments on a fixed dense span and
Gaussian overlap on one sequence of regularized optima. The equality
classification also needs overlap at any true optimum.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

def CompactOverlap : Prop :=
  ∃ u : ℕ → H, (∀ n, Maximizer J (A n) (u n)) ∧ ∃ᶠ n in atTop, Large (u n)

def AttainedOverlap : Prop :=
  ∀ f : H, ‖f‖ = 1 → J f = value J → Large f

theorem compact_of_late (h : ∀ n f, LateMaximum n f → Large f) : CompactOverlap := by
  choose u hm ho using exists_optimal
  exact ⟨u,hm,((late_maxima hm ho).mono fun n hn => h n (u n) hn).frequently⟩

theorem small_overlap_of_gap (hs : FiniteTests) (hk : constant < value J)
    {u : ℕ → H} (hm : ∀ n, Maximizer J (A n) (u n)) :
    ∀ᶠ n in atTop, ¬ Large (u n) := by
  have ht : Tendsto (fun n => value J-J (u n)) atTop (𝓝 0) := by
    simpa using (limits hm).2.2.2.const_sub (value J)
  have hp := law.value_pos
  have h₁ := ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < value J/10^14))
  have h₂ := ht.eventually (gt_mem_nhds
    (div_pos (sub_pos.mpr hk) (by norm_num : (0:ℝ) < 180000)))
  filter_upwards [h₁,h₂] with n hd he hl
  obtain ⟨g,c,s,a,_⟩ := closest_at_level (hm n).1 hl
  have hc (h : H) (hh : Gaussian h) : ‖⟪u n,h⟫_ℂ‖ ≤ ‖⟪u n,g⟫_ℂ‖ :=
    le_of_mul_le_mul_left ((a.max h hh).trans_eq a.norm_ip.symm) a.pos
  have h := (finite_estimate hs (hm n).1 hl hc hd).1
  change value J-J (u n) < (value J-constant)/180000 at he
  linarith only [he,h]

theorem sharp_value (hs : FiniteTests) (ho : CompactOverlap) : value J = constant := by
  obtain ⟨u,hm,h⟩ := ho
  exact le_antisymm (le_of_not_gt fun hk => h (small_overlap_of_gap hs hk hm)) gaussian_le_value

theorem sharp_constant (hs : FiniteTests) (ho : CompactOverlap) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  best_of_exact (sharp_value hs ho)

theorem sharp_bound (hs : FiniteTests) (ho : CompactOverlap) (f : H) :
    (∫ z, ‖U f z‖^(10/3:ℝ)) ≤ (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) :=
  mass_of_exact (sharp_value hs ho) f

theorem optimizer (hs : FiniteTests) {f : H} (hf : ‖f‖ = 1) (he : J f = value J)
    (hl : Large f) : Gaussian f := by
  obtain ⟨g,c,s,a,_⟩ := closest_at_level hf hl
  have hp := law.value_pos
  have hd : value J-J f < value J/10^14 := by rw [he,sub_self]; positivity
  have hc (h : H) (hh : Gaussian h) : ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ :=
    le_of_mul_le_mul_left ((a.max h hh).trans_eq a.norm_ip.symm) a.pos
  have hi := (finite_estimate hs hf hl hc hd).2
  rw [he,sub_self,mul_zero] at hi
  have hr : 1 ≤ ‖⟪f,g⟫_ℂ‖ := sub_nonpos.mp (nonpos_of_mul_nonpos_right hi hp)
  have ht : c ≤ 1 := by linarith only [a.norm_ip,mul_le_mul_of_nonneg_left hr a.pos.le]
  have hz : s = 0 := by nlinarith only [a.pos,ht,a.scale,a.nonneg]
  rw [a.eq_zero hz]
  exact a.gauss

theorem sharp_three (hs : FiniteTests) (ho : CompactOverlap) (ha : AttainedOverlap)
    {f : H} (hf : f ≠ 0) {u : ℝ × R3 → ℂ} (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    (∀ᵐ t ∂volume, Integrable (fun x => ‖u (t,x)‖^(10/3:ℝ))) ∧
    Integrable (fun t => ∫ x, ‖u (t,x)‖^(10/3:ℝ)) ∧
    (∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) ≤
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ∧
    ((∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) =
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f) :=
  iterated_sharp (sharp_value hs ho) (fun v hv he => optimizer hs hv he (ha v hv he)) hf hm hu

end Strichartz.Free.Gauss
