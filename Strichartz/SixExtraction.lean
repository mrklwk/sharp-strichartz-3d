module

public import Strichartz.SharpXVII
import all Strichartz.SharpXVII
public import Strichartz.SixFinish
import all Strichartz.SixFinish

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! From the six-copy theorem to the two remaining planar estimates. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax

namespace Stability

theorem stable_of_two (h : TwoCopy) {g : PlaneH} (hg : ‖g‖ = 1) (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ 67/100 < overlap g G ∧
      29/66*(1-overlap g G) ≤ D g :=
  stable attained six_copy h hg hd

theorem stable_of_tests (h : Hermite.ExactInput) {g : PlaneH} (hg : ‖g‖ = 1)
    (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ 67/100 < overlap g G ∧
      29/66*(1-overlap g G) ≤ D g :=
  stable_of_two (Hermite.table_of_exact_input Hermite.full_frames h).two hg hd

/-- A concrete possible obstruction to planar stability, expressed
only in the original one-particle space. -/
def Exception : Prop :=
  ∃ (g : PlaneH) (a : ℂ) (G : PlaneH), ‖g‖ = 1 ∧ Width a G ∧ below g (overlap g G) ∧
    D g < 29/200 ∧ 75/128*(1-960/209*D g) ≤ overlap g G ∧
    5235/26752 < overlap g G ∧ D g < 29/66*(1-overlap g G)

theorem no_exception (h : TwoCopy) : ¬Exception := by
  rintro ⟨g,a,G,hg,_,hm,hd,_,_,hbad⟩
  obtain ⟨b,H,hH,_,hbest⟩ := stable_of_two h hg hd
  linarith only [hbest,hbad,hm hH]

theorem head_or_exception {F : H} {ι : Type} (d : Decomposition F ι)
    (hd : 1-d.headPlane < 29/200) : d.StablePlane ∨ Exception := by
  rw [← deficit_head d] at hd
  have hu := d.plane.norm_eq_one (.inl ())
  obtain ⟨a,G,hG,hm,hq,hl⟩ := six_overlap hu hd
  rcases le_or_gt (29/66*(1-overlap (d.g (.inl ())) G)) (D (d.g (.inl ()))) with he|he
  · rw [deficit_head d] at he
    exact .inl ⟨a,G,hG,he⟩
  · exact .inr ⟨_,a,G,hu,hG,hm,hd,hq,hl,he⟩

end Stability

namespace Gauss

theorem compact_after_six (ht : ¬Stability.Exception) (he : RefinedArc) : CompactOverlap := by
  apply compact_of_late
  intro n F hm
  by_contra h
  obtain ⟨hp,ι,hi,d,ha,hb,_,hbad⟩ := plane_failure hm h
  rcases hbad with ⟨hd,hs⟩|⟨hn,hc,hr⟩
  · exact (Stability.head_or_exception d hd).elim hs ht
  · exact (he n F ι d hm ha hb hc hr).elim h hp

theorem compact_of_two (ht : Stability.Hermite.ExactInput) (he : RefinedArc) :
    CompactOverlap :=
  compact_after_six (Stability.no_exception
    (Stability.Hermite.table_of_exact_input Stability.Hermite.full_frames ht).two) he

end Gauss
end Strichartz.Free
