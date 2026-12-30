module

public import Strichartz.SixCondition
import all Strichartz.SixCondition

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integrability on arbitrary measurable subsets of the invariants. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six
open ProductL2

def power (a b : ℕ) (x : Plane₂) := zeta x^a * conj (zeta x)^b

namespace Pack
variable (p : Pack) (x : p.more.Space) (c : Phase)

def weight (z : Plane₂ × p.α) := conj (x z) * gaussianChar c (p.more.moment z)

theorem power_weight (a b : ℕ) :
    (fun z => power a b z.1 * p.weight x c z) =ᵐ[p.more.μ]
      fun z => ⟪x z,tensor (mon c a b) (p.pure (probe c)) z⟫_ℂ := by
  filter_upwards [mon_tensor_ae p a b c] with z h
  rw [h,weight,power,RCLike.inner_apply']
  ring

theorem weight_power_integrable (a b : ℕ) :
    Integrable (fun z => power a b z.1 * p.weight x c z) p.more.μ :=
  (L2.integrable_inner (𝕜 := ℂ) x _).congr (p.power_weight x c a b).symm

theorem weight_integrable : Integrable (p.weight x c) p.more.μ := by
  simpa [power] using p.weight_power_integrable x c 0 0

variable {S : Set Phase}
def cut (c : Phase) (S : Set Phase) (z : Plane₂ × p.α) :=
  (p.more.moment ⁻¹' S).indicator (p.weight x c) z

theorem weight_cut (hs : MeasurableSet S) : Integrable (p.cut x c S) p.more.μ :=
  (p.weight_integrable x c).indicator (hs.preimage p.more.measurable)

theorem bounded_weight (hs : MeasurableSet S) {f : Plane₂ × p.α → ℂ}
    (hf : Measurable f) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ z, p.more.moment z ∈ S → ‖f z‖ ≤ D) :
    Integrable (fun z => f z * p.cut x c S z) p.more.μ := by
  let A := p.more.moment ⁻¹' S
  have ha : MeasurableSet A := hs.preimage p.more.measurable
  have hh (z) : ‖A.indicator f z‖ ≤ D := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      exact hb z hz
    · rw [indicator_of_notMem hz,norm_zero]
      exact hd
  refine ((p.weight_integrable x c).bdd_mul
    (hf.indicator ha).aestronglyMeasurable (.of_forall hh)).congr ?_
  exact .of_forall fun z => by
    change A.indicator f z * _ = _ * A.indicator _ z
    by_cases hz : z ∈ A <;> simp [hz]

theorem weight_cut_zero (hs : MeasurableSet S) (a b : ℕ)
    (h : ∀ d : Phase, ⟪x,tensor (mon d a b) (p.pure (probe d))⟫_ℂ = 0)
    {f : Phase → ℂ} (hf : Measurable f) {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ M ∈ S, ‖f M‖ ≤ R) :
    Integrable (fun z => power a b z.1 * f (p.more.moment z) * p.cut x c S z) p.more.μ ∧
    (∫ z, power a b z.1 * f (p.more.moment z) * p.cut x c S z ∂p.more.μ) = 0 := by
  let H := S.indicator f
  have hm : Measurable H := hf.indicator hs
  have hH (M) : ‖H M‖ ≤ R := by
    by_cases hM : M ∈ S <;> simp [H,hM,hb,hr]
  have he (z : Plane₂ × p.α) :
      power a b z.1 * f (p.more.moment z) * p.cut x c S z =
        power a b z.1*p.weight x c z * H (p.more.moment z) := by
    unfold cut H
    by_cases hz : p.more.moment z ∈ S <;> simp [hz] ; ring
  simp_rw [he]
  refine ⟨(p.weight_power_integrable x c a b).mul_bdd
    (hm.comp p.more.measurable).aestronglyMeasurable (.of_forall fun z => hH _),?_⟩
  let F := fun M => collisionChar c M * H M
  have hF : Measurable F := (show Continuous (collisionChar c) by unfold collisionChar; fun_prop).measurable.mul hm
  rw [← annihilate p x a b h F hF]
  apply integral_congr_ae
  filter_upwards with z
  unfold F collisionChar weight gaussianChar power
  ring

end Pack
end Strichartz.Free.Stability.Six
