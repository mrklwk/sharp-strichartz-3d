module

public import Strichartz.PacketOneThird
import all Strichartz.PacketOneThird

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp three-dimensional problem
The unconditional local estimates are in PacketNear and PacketOneThird.
The global implication here uses a family of polynomial inequalities on
finite arrays and an overlap assertion about regularized maxima. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Gauss

theorem JointTests.close (h : JointTests) {f : H} (hf : ‖f‖ = 1) (hl : Large f)
    (hd : value J-J f ≤ value J/10^14) :
    J f ≤ constant ∧ (J f = constant → Gaussian f) := by
  obtain ⟨g,c,s,a,hu⟩ := closest_at_level hf hl
  have hb : Mixed f g c s := by
    refine ⟨fun _ => a.second_bound,fun hs => ?_⟩
    have hs' : 2 < s := lt_of_not_ge fun h' => a.no_middle hd hs.le h'
    have hn : 2 < ‖res f g c‖^2 ∧ ‖res f g c‖^2 ≤ 809/191 := by
      rw [a.res_norm]
      exact ⟨hs',hu⟩
    exact (a.mixed (h.extend a.gauss a.orthogonal a.curvature hn)).2 hs
  exact sharp_of_concentration hf a.gauss hd (a.estimate hu hd (fun _ => hb)).2

theorem JointTests.value_eq (h : JointTests) (ho : CompactOverlap) :
    value J = constant := by
  obtain ⟨u,hm,hl⟩ := ho
  have ht := (limits hm).2.2.2
  apply value_of_frequent ht
  intro hlt
  apply hl
  filter_upwards [hlt,near_eventually ht] with n hn hd he
  exact hn (h.close (hm n).1 he hd).1

theorem JointTests.rigid (h : JointTests) (ha : AttainedOverlap) {f : H} (hf : ‖f‖ = 1)
    (he : J f = value J) : Gaussian f := by
  have hp := law.value_pos
  have hd : value J-J f ≤ value J/10^14 := by rw [he,sub_self]; positivity
  obtain ⟨hu,hg⟩ := h.close hf (ha f hf he) hd
  exact hg (le_antisymm hu (gaussian_le_value.trans_eq he.symm))

/-- If the norm is larger, then every sufficiently good normalized input
has squared Gaussian overlap below one third. -/
theorem gap_below_third (h : constant < value J) {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J))) :
    ∀ᶠ n in atTop, ∀ g : H, Gaussian g → ‖⟪u n,g⟫_ℂ‖^2 < 1/3 := by
  filter_upwards [near_eventually ht,ht.eventually (lt_mem_nhds h)] with n hd hn g hg
  exact lt_of_not_ge fun ho => hn.not_ge (third_overlap_sharp (hu n) ⟨g,hg,ho⟩ hd).1

end Gauss

theorem sharp_constant_of_polynomials (ht : PolynomialTest.Tests) (ho : CompactOverlap) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  best_of_exact (JointTests.value_eq ht.joint ho)

theorem sharp_estimate_of_polynomials (ht : PolynomialTest.Tests) (ho : CompactOverlap)
    {f : H} {u : ℝ × R3 → ℂ} (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) := by
  rw [eLpNorm_congr_ae (unique_version hm hu)]
  exact norm_of_exact (JointTests.value_eq ht.joint ho) f

theorem sharp_three_of_polynomials (ht : PolynomialTest.Tests) (ho : CompactOverlap)
    (ha : AttainedOverlap) {f : H} (hf : f ≠ 0) {u : ℝ × R3 → ℂ} (hm : Measurable u)
    (hu : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    (∀ᵐ t ∂volume, Integrable (fun x => ‖u (t,x)‖^(10/3:ℝ))) ∧
    Integrable (fun t => ∫ x, ‖u (t,x)‖^(10/3:ℝ)) ∧
    (∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) ≤
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ∧
    ((∫ t : ℝ, ∫ x : R3, ‖u (t,x)‖^(10/3:ℝ)) =
      (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ)*‖f‖^(10/3:ℝ) ↔ ExponentialGaussian f) :=
  iterated_sharp (JointTests.value_eq ht.joint ho)
    (fun _ hv he => JointTests.rigid ht.joint ha hv he) hf hm hu

end Strichartz.Free
