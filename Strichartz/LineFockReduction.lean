module

public import Strichartz.LineFockReflect
import all Strichartz.LineFockReflect
public import Strichartz.PlaneCases
import all Strichartz.PlaneCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The continuum line projection estimate reduces solely to the geometric
regular-level argument. Reflection replaces the Hermite series. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Lens Variational SmoothMax Projection Projection.Model

/-- The outstanding geometric input for the physical coherent overlap. -/
def Regularity :=
  ∀ (a : ℂ) (v : LineH), 0 < a.re → ‖v‖ = 1 → SmallLine a v →
    ∃ ρ : ℝ → ℝ, Geometry area (transform a v) ρ

variable {a : ℂ} {v : LineH} (ha : 0 < a.re)

include ha in
theorem small (hh : SmallLine a v) (z : ℂ) : overlap (transform a v) z < 1 := by
  have h : b * overlap (transform a v) z < b :=
    (coherent ha v z).trans_lt (hh _ (unit_width ha z))
  exact lt_of_mul_lt_mul_left (by simpa using h) (show 0 ≤ b by norm_num [b])

include ha in
theorem unit_mass (hv : ‖v‖ = 1) : (∫ z, overlap (transform a v) z ∂area) = 1/b := by
  rw [resolution ha,hv,one_pow]

theorem moment_formula (v : LineH) :
    tested v (unitPacket ha 0) ≤
      (‖v‖^4 + 2*b^2*(∫ z, (overlap (transform a v) z)^2 ∂area))/2 := by
  rw [← ground ha]
  exact diagonal ha v

theorem fourth_lt (hv : ‖v‖ = 1) (hh : SmallLine a v) {ρ : ℝ → ℝ}
    (hg : Geometry area (transform a v) ρ) : tested v (unitPacket ha 0) < 734/1000 := by
  have hd := fock_bound (entire ha v) (fun z => (small ha hh z).le) (unit_mass ha hv) hg
  apply (moment_formula ha v).trans_lt
  rw [hv,one_pow]
  linarith only [hd]

theorem product {p : PlaneH} (hp : Width a p) (hv : ‖v‖ = 1)
    (hh : SmallLine a v) {ρ : ℝ → ℝ} (hg : Geometry area (transform a v) ρ) :
    J (separatedInput p v) ≤ (834/1000)*value J :=
  product_bound hp (unit_width hp.2.1 0) hv (fourth_lt hp.2.1 hv hh hg).le

theorem exact_excluded (hl : Regularity) (hs : SignedEstimate)
    {F : H} {n : ℕ} (h : LateMaximum n F) : ¬ ExactFailure F := by
  rintro ⟨a,p,v,c,hc,hb,hv,ht|ht⟩
  · obtain ⟨ρ,hg⟩ := hl a v hc.plane.2.1 hc.line hv
    exact (ht _ (unit_width hc.plane.2.1 0)).not_ge (fourth_lt hc.plane.2.1 hc.line hv hg).le
  · exact ht (hs n F a p v c h hc hb hv)

theorem compact_from_components (hl : Regularity) (hs : SignedEstimate)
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

end Strichartz.Free.Gauss.Line.Fock
