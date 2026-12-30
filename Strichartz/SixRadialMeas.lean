module

public import Strichartz.SixRadial
import all Strichartz.SixRadial
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import all Mathlib.MeasureTheory.Measure.SeparableMeasure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six.Radial

private theorem countable_basis {ι : Type} (e : HilbertBasis ι ℂ RadialH) : Countable ι := by
  haveI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology RadialH := Lp.SecondCountableTopology
  apply Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (e i) (1/2)) _ (fun _ => Metric.isOpen_ball)
      (fun i => ⟨_,Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  have h := dist_triangle_left (e i) (e j) y
  have hd : dist (e i) (e j) < 1 := by
    linarith only [h,Metric.mem_ball.mp hi,Metric.mem_ball.mp hj]
  have he : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),e.orthonormal.1,e.orthonormal.1,e.orthonormal.2 hij]
    simp
    norm_num
  nlinarith [dist_nonneg (x := e i) (y := e j)]

theorem packet_measurable (n : ℕ) (A B : ℝ) :
    StronglyMeasurable (fun t : ℝ × ℝ => packet n A B t.1 t.2) := by
  obtain ⟨s,e,_⟩ := exists_hilbertBasis ℂ RadialH
  haveI := countable_basis e
  let f (i : s) (q : ℝ × ℝ) := (e.repr (packet n A B q.1 q.2) i) • e i
  have hm (i : s) : StronglyMeasurable (f i) := by
    have he : (fun q : ℝ × ℝ => e.repr (packet n A B q.1 q.2) i) =
        {q : ℝ × ℝ | 0 < q.1}.indicator
          (fun q => conj (Function.uncurry (coefficient n A B (e i)) q)) := by
      ext q
      rw [HilbertBasis.repr_apply_apply]
      by_cases hq : 0 < q.1
      · rw [indicator_of_mem (show q ∈ {p : ℝ × ℝ | 0 < p.1} from hq),
          Function.uncurry_apply_pair,coefficient_inner _ _ _ _ hq,inner_conj_symm]
      · rw [indicator_of_notMem (show q ∉ {p : ℝ × ℝ | 0 < p.1} from hq),packet,dif_neg hq,
          inner_zero_right]
    exact (show StronglyMeasurable (fun q : ℝ × ℝ => e.repr (packet n A B q.1 q.2) i) by
      rw [he]
      exact (Complex.continuous_conj.measurable.comp
        (coefficient_measurable _ _ _ _)).stronglyMeasurable.indicator
        (measurableSet_lt measurable_const measurable_fst)).smul_const _
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun t : Finset s => ∑ i ∈ t, f i)
    (fun t => t.stronglyMeasurable_sum fun i _ => hm i) (tendsto_pi_nhds.mpr fun q => ?_)
  simp only [Finset.sum_apply]
  exact e.hasSum_repr (packet n A B q.1 q.2)

end Strichartz.Free.Six.Radial
