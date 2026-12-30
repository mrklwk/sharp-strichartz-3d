module

public import Strichartz.SharpGaussSharp
import all Strichartz.SharpGaussSharp
public import Strichartz.SharpGaussMatched
import all Strichartz.SharpGaussMatched

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Necessary consequences of failure of the sharp bound

This separates failure of a mixed moment inequality on finite translates
from failure of Gaussian extraction for actual compact maxima.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology InnerProductSpace ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

def PacketFailure : Prop :=
  ∃ g v : H, Matched g v ∧ TangentZero g v ∧ Curvature g v ∧
    (4656/10000*‖v‖^2*constant < quad g v ∨
     ‖v‖*(4459/10000*‖v‖^2+86/1000*(3/5))*constant <
       9/8*‖v‖*quad g v + 172/1000*|tri g v|)

theorem tests_iff : PacketTests ↔ ¬PacketFailure := by
  unfold PacketTests PacketFailure Bounds
  push Not
  simp only

def Unresolved {f : H} {ι : Type} (d : Decomposition f ι) : Prop :=
  ProjectionObstruction f ∨
    (29/200 ≤ 1-d.headPlane ∧ 9/50 < d.t ∧ d.t < 3/5) ∨
    (1-d.headPlane < 29/200 ∧
      (¬d.StablePlane ∨ (109/500 < d.t ∧ d.t < 3/5 ∧ d.Separated)))

theorem gap_alternatives (hk : constant < value J) :
    PacketFailure ∨
    ∀ u : ℕ → H, (∀ n, Maximizer J (A n) (u n)) → (∀ n, OptimalPlane (u n)) →
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬Large (u n) ∧
      ∀ (ι : Type) [Countable ι] (d : Decomposition (u n) ι),
        25/34 < d.first^2 ∧ 29/40 < d.headPlane ∧ Unresolved d := by
  by_cases he : PacketFailure
  · exact .inl he
  right
  intro u hm ho
  have hs := tests_iff.mpr he
  filter_upwards [late_maxima hm ho,small_overlap_of_gap hs.finite hk hm] with n hn hl
  refine ⟨hn,hl,?_⟩
  intro ι hi d
  exact ⟨(d.direct_weight hn).1,(d.late_concentration hn).2.2,
    (d.extraction_cases hn).resolve_left hl⟩

/-- In this disjunction the maximizing sequence exists unconditionally.
The first branch asserts exactly the best norm. -/
theorem sharp_or_obstruction :
    best = candidate ∨ PacketFailure ∨
    ∃ u : ℕ → H, Tendsto (fun n => J (u n)) atTop (𝓝 (value J)) ∧
      ∀ᶠ n in atTop, LateMaximum n (u n) ∧ ¬Large (u n) ∧
        ∃ (ι : Type) (_ : Countable ι) (d : Decomposition (u n) ι),
          25/34 < d.first^2 ∧ 29/40 < d.headPlane ∧ Unresolved d := by
  rcases gaussian_le_value.eq_or_lt with h|h
  · exact .inl (best_of_exact h.symm)
  right
  rcases gap_alternatives h with e|e
  · exact .inl e
  right
  choose u hm ho using exists_optimal
  refine ⟨u,(limits hm).2.2.2,?_⟩
  filter_upwards [e u hm ho] with n hn
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition (hm n).1
  letI : Countable ι := hi
  exact ⟨hn.1,hn.2.1,ι,hi,d,hn.2.2 ι d⟩

theorem optimal_constant (hp : PacketTests) (ho : CompactOverlap) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant hp.finite ho

end Strichartz.Free.Gauss
