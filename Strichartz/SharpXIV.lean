module

public import Strichartz.HermiteExact
import all Strichartz.HermiteExact
public import Strichartz.SliceFinish
import all Strichartz.SliceFinish
public import Strichartz.SignPlaneReduction
import all Strichartz.SignPlaneReduction
public import Strichartz.SignPlaneReflection
import all Strichartz.SignPlaneReflection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The sharp constant after unconditional line concentration

The two-dimensional Sobolev argument and all limiting steps for the
coherent projection have no open inputs. The remaining hypotheses
are displayed explicitly in the final two implications. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Gauss

theorem plane_sequence_constant {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, PlaneOverlap (u n)) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  apply eight_over_twenty_five_constant hu ht
  intro h
  apply ho
  filter_upwards [h,near_eventually ht] with n hn hd hp
  exact hn (hp.square (hu n) hd)

theorem gap_below_plane (hg : constant < value J) {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J))) :
    ∀ᶠ n in atTop, ¬ SquareOverlap (u n) ∧ ¬ PlaneOverlap (u n) := by
  filter_upwards [near_eventually ht,ht.eventually (lt_mem_nhds hg)] with n hd hn
  exact ⟨fun ho => hn.not_ge (square_overlap_sharp (hu n) ho hd).1,
    fun ho => hn.not_ge (plane_overlap_sharp ho (hu n) hd).1⟩

def SignedRange :=
  ∀ (n : ℕ) (F : H) (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), LateMaximum n F →
    PlaneComponent F a p v c → BestPlane F p v → SmallLine a v →
    200/179 < c^2 → SignedPlane F p v c

theorem range_of_radial (h : RadialIdentities) : SignedRange := by
  intro n F a p v c hm hc hb ht _
  exact Line.Fock.concentration.signed_of_identities (signed_identities_of_radial h) n F a p v c hm hc hb ht

theorem compact_of_range (hs : SignedRange)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) : CompactOverlap := by
  apply compact_of_late
  intro n F hm
  by_contra h
  have h' : ¬ PlaneLarge F := by
    intro hp
    obtain ⟨a,p,v,c,hc,hb,hv,ht|ht⟩ := hp.failure hm h
    · exact (ht _ (Line.Fock.unit_width hc.plane.2.1 0)).not_ge
        (Line.Fock.concentration.fourth_lt hc.plane.2.1 hc.line hv).le
    · exact ht (hs n F a p v c hm hc hb hv (hc.short hm.1.1 hm.2.2.2.2 h))
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition hm.1.1
  rcases d.stronger_cases hm h h' with ⟨hu,hv⟩|hr
  · exact hv (Stability.head_from_table hd ht d hu)
  · haveI := d.nonempty_of_remaining hr
    obtain ⟨ha,hb,hc⟩ := d.proposition_six hm
    exact (he n F ι d hm ha hb hc (d.refined hm hc hr)).elim h h'
end Gauss

theorem sharp_constant_after_line
    (hm : PolynomialTest.FiniteTest) (hs : SignedRange)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_polynomials (PolynomialTest.tests_of_finite hm)
    (compact_of_range hs hd ht he)

end Strichartz.Free
