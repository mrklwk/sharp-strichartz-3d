module

public import Strichartz.SixAnnihilate
import all Strichartz.SixAnnihilate
public import Strichartz.SixRatio
import all Strichartz.SixRatio

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Conditioning on a distinguished slot and the tail momentum.
No disintegration theorem is needed. -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six
open ProductL2

namespace Pack
variable (p : Pack)

def info (z : Plane₂ × p.α) := (z.1,p.moment z.2)

theorem info_measurable : Measurable p.info :=
  measurable_fst.prodMk (p.measurable.comp measurable_snd)

theorem slot_form {x : p.more.Space} (hx : x ∈ hull p.slots) :
    ∃ f : Plane₂ × Phase → ℂ, Measurable f ∧ ∀ᵐ z ∂p.more.μ, x z = f (p.info z) := by
  let ν := p.more.μ.map p.info
  have hj : MeasurePreserving p.info p.more.μ ν := ⟨p.info_measurable,rfl⟩
  let T : Lp ℂ 2 ν →ₗᵢ[ℂ] p.more.Space := Lp.compMeasurePreservingₗᵢ ℂ p.info hj
  have hr : IsClosed (LinearMap.range T.toLinearMap : Set p.more.Space) :=
    T.isometry.isUniformInducing.isComplete_range.isClosed
  have h : hull p.slots ≤ LinearMap.range T.toLinearMap := by
    refine hull_le hr ?_
    rintro _ ⟨g,c,rfl⟩
    let f := fun z : Plane₂ × Phase => g z.1 * gaussianChar c z.2
    have hf : Measurable f := ((Lp.stronglyMeasurable g).measurable.comp measurable_fst).mul
      ((continuous_gaussianChar c).measurable.comp measurable_snd)
    have he : ⇑(tensor g (p.pure (probe c))) =ᵐ[p.more.μ] f ∘ p.info := by
      filter_upwards [tensor_ae g (p.pure (probe c)),
        Measure.quasiMeasurePreserving_snd.ae (p.factored c)] with z hz h₁
      rw [hz,h₁]
      rfl
    have hi : MemLp f 2 ν :=
      (memLp_map_measure_iff hf.aestronglyMeasurable hj.measurable.aemeasurable).mpr
        ((Lp.memLp _).ae_eq he)
    refine ⟨hi.toLp _,Lp.ext ?_⟩
    refine (Lp.coeFn_compMeasurePreserving _ hj).trans ?_
    filter_upwards [hj.quasiMeasurePreserving.ae hi.coeFn_toLp,he] with z h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨g,hg⟩ := h hx
  rw [← hg]
  exact ⟨g,(Lp.stronglyMeasurable g).measurable,Lp.coeFn_compMeasurePreserving _ hj⟩

theorem exchanged_ae (c : Phase) (a b : ℕ) :
    ∀ᵐ z ∂p.more.more.μ, p.exchange (tensor (mon c a b) (p.more.pure (probe c))) z =
      (zeta z.2.1 ^ a * conj (zeta z.2.1)^b) * gaussianChar c (p.more.more.moment z) := by
  filter_upwards [p.exchange_ae (tensor (mon c a b) (p.more.pure (probe c))),
    p.preserving.quasiMeasurePreserving.ae (mon_tensor_ae p.more a b c)] with z h h'
  rw [h,h']
  change _ * gaussianChar c (momentum z.2.1 + (momentum z.1 + p.moment z.2.2)) =
    _ * gaussianChar c (momentum z.1 + (momentum z.2.1 + p.moment z.2.2))
  rw [add_left_comm (momentum z.2.1)]
  rfl

end Pack
end Strichartz.Free.Stability.Six
