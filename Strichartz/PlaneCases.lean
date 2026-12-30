module

public import Strichartz.SharpGaussSharp
import all Strichartz.SharpGaussSharp
public import Strichartz.PlaneExact
import all Strichartz.PlaneExact
public import Strichartz.LeaderArcTest
import all Strichartz.LeaderArcTest
public import Strichartz.StabilityTable
import all Strichartz.StabilityTable

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The unresolved alternatives for a regularized maximum. The projection
alternative uses an exact maximizer. The other two alternatives have
nonzero Schmidt remainder and satisfy all of Proposition 6. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax
namespace Gauss

def LineIdentification :=
  ∀ (a : ℂ) (v : LineH), 0 < a.re → ‖v‖ = 1 → SmallLine a v →
    ∃ (q : LineH) (σ : Measure ℂ) (A : ℂ → ℂ) (D : ℕ → ℝ) (ρ : ℝ → ℝ),
      Width a q ∧ Line.Representation a v q σ A D ∧ Projection.Model.Geometry σ A ρ

def SignedEstimate :=
  ∀ (n : ℕ) (F : H) (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), LateMaximum n F →
    PlaneComponent F a p v c → BestPlane F p v → SmallLine a v → SignedPlane F p v c

theorem exact_excluded (hl : LineIdentification) (hs : SignedEstimate)
    {F : H} {n : ℕ} (h : LateMaximum n F) : ¬ ExactFailure F := by
  rintro ⟨a,p,v,c,hc,hb,hv,ht|ht⟩
  · obtain ⟨q,σ,A,D,ρ,hq,hr,hg⟩ := hl a v hc.plane.2.1 hc.line hv
    have hd := (Line.from_representation hc.plane hq hc.line hv hr hg).1
    have hf := Line.spectral_bound hr.positive hr.total hr.restriction
    linarith only [ht q hq,hd,hf]
  · exact ht (hs n F a p v c h hc hb hv)

end Gauss
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}

def Remaining :=
  (29/200 ≤ 1-d.headPlane ∧ 9/50 < d.t) ∨
  (1-d.headPlane < 29/200 ∧ 109/500 < d.t ∧ d.Separated)

def MixedLimit :=
  d.mixedPlane ≤ min (1/2) (min ((1-d.headPlane + 3/2*d.t^4)/(2*d.t^2*(1+d.t^2)))
    (7*(1-d.headPlane)/(9*d.t^2)))

variable [Countable ι]

theorem stronger_cases (hm : LateMaximum n F) (h : ¬ Large F) (h' : ¬ PlaneLarge F) :
    (1-d.headPlane < 29/200 ∧ ¬ d.StablePlane) ∨ d.Remaining := by
  rcases le_or_gt (29/200) (1-d.headPlane) with hd|hd
  · exact .inr (.inl ⟨hd,lt_of_not_ge fun he => hd.not_gt (d.small_tail_plane hm he)⟩)
  by_cases ht : d.StablePlane
  · obtain ⟨a,p,hp,hs⟩ := ht
    obtain ⟨ht,h₁,h₂⟩ := d.near_plane_radius h' hp hd hs
    have h₃ := (d.leader hm).2
    refine .inr (.inr ⟨hd,ht,a,p,hp,?_,h₁,h₂,fun q hq => ⟨?_,?_⟩⟩)
    · unfold ArcBounds.lo
      have ht₀ : 0 ≤ d.t := by linarith only [ht]
      linarith only [h₁,hs,pow_le_pow_left₀ ht₀ h₃.le 2]
    · exact d.overlap_sum_constraint h hp hq le_rfl (by linarith only [h₃])
    · intro u hu hy
      exact lt_of_not_ge fun hge => h (d.extract_near hm hp hq hu
        (by linarith only [hd,hs]) hy hge)
  · exact .inl ⟨hd,ht⟩

omit [Countable ι] in
theorem nonempty_of_remaining (hr : d.Remaining) : Nonempty ι := by
  by_contra hi
  haveI : IsEmpty ι := not_nonempty_iff.mp hi
  have hh := d.tail_mass.unique hasSum_empty
  have ht : d.t = 0 := by
    unfold t
    simp [tail,hh]
  rcases hr with h|h
  · linarith only [h.2,ht]
  · linarith only [h.2.1,ht]

end Decomposition

namespace Gauss
def ArcEstimate :=
  ∀ (n : ℕ) (F : H) (ι : Type) [Countable ι] [Nonempty ι] (d : Decomposition F ι),
    LateMaximum n F → 19/25 < d.first^2 → d.t < 281/500 → d.MixedLimit →
    d.Remaining → Large F ∨ PlaneLarge F

theorem compact_from_components (hl : LineIdentification) (hs : SignedEstimate)
    (hd : Stability.Data) (ht : Stability.Table) (he : ArcEstimate) : CompactOverlap := by
  apply compact_of_late
  intro n F hm
  by_contra h
  have h' : ¬ PlaneLarge F := fun hp => exact_excluded hl hs hm (hp.failure hm h)
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition hm.1.1
  rcases d.stronger_cases hm h h' with ⟨hu,hv⟩|hr
  · exact hv (Stability.head_from_table hd ht d hu)
  · haveI := d.nonempty_of_remaining hr
    obtain ⟨ha,hb,hc⟩ := d.proposition_six hm
    exact (he n F ι d hm ha hb hc hr).elim h h'

end Gauss
end Strichartz.Free
