module

public import Strichartz.LineFockLimits
import all Strichartz.LineFockLimits
public import Strichartz.SignPlaneBridge
import all Strichartz.SignPlaneBridge
public import Strichartz.SharpXIII
import all Strichartz.SharpXIII

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Direct integration of the continuum concentration estimate into the
exact three-dimensional argument. The Hermite diagonal series and the
perimeter identities do not enter this route. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Lens Variational SmoothMax Projection Projection.Model

def Concentration :=
  ∀ A : ℂ → ℂ, Admissible A → 2*b^2*(∫ z, (overlap A z)^2 ∂area) < 468/1000

theorem concentration_of_flux
    (hf : ∀ A : ℂ → ℂ, Admissible A →
      ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), let m := tail A (level x)
        0 < m → 1 ≤ level x * raw A (level x) ∧
          (u < x → x*m ≤ (1-x)^2 * (level x * raw A (level x)))) :
    Concentration := by
  intro A h
  apply overlap_bound (ρ := rate A) (overlap_pos A) h.bounded h.normalized
  refine ⟨?_,diff h,?_⟩
  · intro x hx y hy hxy
    have hl := level_mono (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hy) hxy
    exact measureReal_mono (fun z hz => hl.trans hz)
      (h.integrable.measure_ge_lt_top (level_pos hx.1)).ne
  filter_upwards [hf A h] with x hx
  intro hm
  obtain ⟨hl,hh⟩ := hx hm
  let m := levels area (overlap A) x
  let H := level x * raw A (level x)
  have hz : 0 ≤ 4*m := mul_nonneg (by norm_num) hm.le
  refine ⟨√(4*m),H,?_,(sq_sqrt hz).ge,?_,hh⟩
  · unfold rate H
    ring
  · rw [sq_sqrt hz]
    exact le_mul_of_one_le_right hz hl

namespace Concentration
variable (hc : Concentration)
include hc

theorem vacuum_lt {a : ℂ} {v : LineH} (ha : 0 < a.re) (hv : ‖v‖ = 1)
    (hh : SmallLine a v) : ‖vacuum ha v‖^2 < 468/1000 := by
  rw [ground ha]
  exact hc _ (admissible ha hv hh)

theorem fourth_lt {a : ℂ} {v : LineH} (ha : 0 < a.re) (hv : ‖v‖ = 1)
    (hh : SmallLine a v) : tested v (unitPacket ha 0) < 734/1000 := by
  apply (diagonal ha v).trans_lt
  rw [hv,one_pow]
  linarith only [hc.vacuum_lt ha hv hh]

theorem product {a : ℂ} {p : PlaneH} {v : LineH} (hp : Width a p) (hv : ‖v‖ = 1)
    (hh : SmallLine a v) : J (separatedInput p v) ≤ (834/1000)*value J :=
  product_bound hp (unit_width hp.2.1 0) hv (hc.fourth_lt hp.2.1 hv hh).le

theorem signed_of_identities (ho : SignedIdentities) : SignedEstimate := by
  intro n F a p v c h h₀ hb hv
  exact Signed.of_oscillator h₀.line h₀.lower (hc.vacuum_lt h₀.plane.2.1 h₀.line hv).le
    (ho n F a p v c h h₀ hb hv)

theorem exact_excluded (ho : SignedIdentities) {F : H} {n : ℕ} (h : LateMaximum n F) :
    ¬ ExactFailure F := by
  rintro ⟨a,p,v,c,h₀,hb,hv,ht|ht⟩
  · exact (ht _ (unit_width h₀.plane.2.1 0)).not_ge (hc.fourth_lt h₀.plane.2.1 h₀.line hv).le
  · exact ht (hc.signed_of_identities ho n F a p v c h h₀ hb hv)

theorem compact_from_components (ho : SignedIdentities)
    (hd : Stability.Data) (ht : Stability.Table) (he : ArcEstimate) : CompactOverlap := by
  apply compact_of_late
  intro n F hm
  by_contra h
  have h' : ¬ PlaneLarge F := fun hp => hc.exact_excluded ho hm (hp.failure hm h)
  obtain ⟨ι,hi,⟨d⟩⟩ := decomposition hm.1.1
  rcases d.stronger_cases hm h h' with ⟨hu,hv⟩|hr
  · exact hv (Stability.head_from_table hd ht d hu)
  · haveI := d.nonempty_of_remaining hr
    obtain ⟨ha,hb,hc'⟩ := d.proposition_six hm
    exact (he n F ι d hm ha hb hc' hr).elim h h'

theorem compact_from_refined (ho : SignedIdentities)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) : CompactOverlap :=
  hc.compact_from_components ho hd ht (arc_iff_refined.mpr he)

theorem sharp_constant_of_grid (hm : PolynomialTest.FiniteTest) (ho : SignedIdentities)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_polynomials (PolynomialTest.tests_of_finite hm)
    (hc.compact_from_refined ho hd ht he)

end Concentration
end Strichartz.Free.Gauss.Line.Fock
