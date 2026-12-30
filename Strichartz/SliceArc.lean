module

public import Strichartz.SliceVertical
import all Strichartz.SliceVertical
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The sharp constant comes from integrating a semicircle along
the marginal from zero to its maximum and back. -/
noncomputable section
open Real MeasureTheory Set
namespace Strichartz.Slice

def arc (u : ℝ) := ∫ t in (0:ℝ)..u, √(1-t^2)
theorem arc_zero : arc 0 = 0 := by simp [arc]

theorem arc_one : arc 1 = π/4 := by
  have hc : Continuous (fun t : ℝ => √(1-t^2)) := by fun_prop
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun t : ℝ => √(1-t^2))
  simp only [neg_sq,neg_zero] at he
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)
  rw [integral_sqrt_one_sub_sq,← he] at h
  unfold arc
  linarith

theorem arc_deriv (u : ℝ) : HasDerivAt arc (√(1-u^2)) u := by
  have hc : Continuous (fun t : ℝ => √(1-t^2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem arc_smooth : ContDiff ℝ 1 arc := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (arc_deriv u).differentiableAt,?_⟩
  rw [show deriv arc = fun u => √(1-u^2) from funext fun u => (arc_deriv u).deriv]
  fun_prop

def height (G : ℝ) (g : ℝ → ℝ) (x : ℝ) := G^2*arc (g x/G)

theorem height_c1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (G : ℝ) :
    ContDiff ℝ 1 (height G g) :=
  contDiff_const.mul (arc_smooth.comp (hg.div_const G))

theorem height_compact {g : ℝ → ℝ} (hg : HasCompactSupport g) (G : ℝ) :
    HasCompactSupport (height G g) :=
  hg.comp_left (g := fun u => G^2*arc (u/G)) (by simp [arc_zero])

theorem height_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {G : ℝ} (hp : 0 < G) (x : ℝ) :
    |deriv (height G g) x| = G*√(1-(g x/G)^2)*|deriv g x| := by
  have ht := ((arc_deriv (g x/G)).comp x
    (((contDiff_one_iff_deriv.mp hg).1 x).hasDerivAt.div_const G)).const_mul (G^2)
  have hd : HasDerivAt (height G g) _ x := ht
  rw [hd.deriv,show G^2*(√(1-(g x/G)^2)*(deriv g x/G)) =
      G*√(1-(g x/G)^2)*deriv g x by field_simp]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ G*√(1-(g x/G)^2))]

theorem peak {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hn : ∀ x, 0 ≤ g x) : ∃ z, ∀ x, g x ≤ g z := by
  obtain ⟨z,_,h⟩ := (hc.isCompact.insert 0).exists_isMaxOn (insert_nonempty _ _) hg.continuousOn
  refine ⟨z,fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact h (mem_insert_of_mem _ hx)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact hn z

theorem weight_bound {a G : ℝ} (h : 0 ≤ a) (hp : 0 < G) (hu : a ≤ G) (u v : ℝ) :
    G*√(1-(a/G)^2)*|u| + a*|v| ≤ G*√(u^2+v^2) := by
  let c := √(1-(a/G)^2)
  have hs : c^2 = 1-(a/G)^2 :=
    sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one hp).mpr hu)))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  conv_rhs => rw [mul_pow, sq_sqrt (by positivity)]
  have he : (G*c)^2 + a^2 = G^2 := by
    rw [mul_pow,hs]
    field_simp
    ring
  change (G*c*|u| + a*|v|)^2 ≤ _
  have ht := sq_nonneg (G*c*|v| - a*|u|)
  rw [sub_sq,mul_pow _ |v|,mul_pow _ |u|,sq_abs,sq_abs] at ht
  rw [add_sq,mul_pow _ |u|,mul_pow _ |v|,sq_abs,sq_abs]
  linarith only [ht,congrArg (fun z => z*(u^2+v^2)) he]

end Strichartz.Slice
