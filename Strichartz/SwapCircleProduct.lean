module

public import Strichartz.PuritySwapMap
import all Strichartz.PuritySwapMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exchanging a coordinate after a measure preserving change of variables -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
namespace Regroup

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

def align (A : α × β → α × β) (z : (α × β) × (α × β)) : (α × α) × (β × β) :=
  (((A z.1).1,(A z.2).1), ((A z.1).2,(A z.2).2))

variable {A : α × β → α × β} {B : α × α → α × α}

theorem preserving (ha : MeasurePreserving A (μ.prod ν) (μ.prod ν)) :
    MeasurePreserving (align A) ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h₂ := measurePreserving_prodAssoc ν μ ν
  have h₃ : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have h₄ := measurePreserving_prodAssoc μ ν ν
  have h₅ := measurePreserving_prodAssoc μ μ (ν.prod ν)
  have h₆ := h₄.comp ((h₃.prod (MeasurePreserving.id ν)).comp (MeasurePreserving.symm _ h₂))
  exact (MeasurePreserving.symm _ h₅).comp
    (((MeasurePreserving.id μ).prod h₆).comp (h₁.comp (ha.prod ha)))

def pull (ha : MeasurePreserving A (μ.prod ν) (μ.prod ν)) :
    Lp ℂ 2 ((μ.prod μ).prod (ν.prod ν)) →ₗᵢ[ℂ] Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (align A) (preserving ha)

theorem pull_ae (ha : MeasurePreserving A (μ.prod ν) (μ.prod ν))
    (f : Lp ℂ 2 ((μ.prod μ).prod (ν.prod ν))) :
    ∀ᵐ x ∂((μ.prod ν).prod (μ.prod ν)), pull ha f x = f (align A x) :=
  Lp.coeFn_compMeasurePreserving f (preserving ha)

theorem pull_tensor (ha : MeasurePreserving A (μ.prod ν) (μ.prod ν))
    (p q : Lp ℂ 2 μ) (a b : Lp ℂ 2 ν) :
    pull ha (tensor (tensor p q) (tensor a b)) =
      tensor (Lp.compMeasurePreserving A ha (tensor p a))
        (Lp.compMeasurePreserving A ha (tensor q b)) := by
  have he (s : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
      ∀ᵐ x ∂(μ.prod ν), Lp.compMeasurePreserving A ha (tensor s v) x =
        s (A x).1 * v (A x).2 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (tensor s v) ha,
      ha.quasiMeasurePreserving.ae (tensor_ae s v)] with x hx hy
    exact hx.trans hy
  have hpq := (preserving ha).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [pull_ae ha (tensor (tensor p q) (tensor a b)),
    hpq.ae (tensor_ae (tensor p q) (tensor a b)), hpq.ae (Measure.quasiMeasurePreserving_fst.ae (tensor_ae p q)),
    hpq.ae (Measure.quasiMeasurePreserving_snd.ae (tensor_ae a b)),tensor_ae (Lp.compMeasurePreserving A ha (tensor p a))
      (Lp.compMeasurePreserving A ha (tensor q b)),
    Measure.quasiMeasurePreserving_fst.ae (he p a),
    Measure.quasiMeasurePreserving_snd.ae (he q b)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₂,h₅,h₆,h₇]
  rw [h₃,h₄]
  unfold align
  ring

theorem swap_pull (ha : MeasurePreserving A (μ.prod ν) (μ.prod ν))
    (hb : MeasurePreserving B (μ.prod μ) (μ.prod μ))
    (hc : ∀ x, align A (exchange x) = (B (align A x).1,(align A x).2))
    (f : Lp ℂ 2 (μ.prod μ)) (g : Lp ℂ 2 (ν.prod ν)) :
    swap (pull ha (tensor f g)) = pull ha (tensor (Lp.compMeasurePreserving B hb f) g) := by
  have he := exchange_preserving μ ν
  have hp := (preserving ha).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [swap_ae (pull ha (tensor f g)),
    he.quasiMeasurePreserving.ae (pull_ae ha (tensor f g)),
    he.quasiMeasurePreserving.ae (hp.ae (tensor_ae f g)),
    pull_ae ha (tensor (Lp.compMeasurePreserving B hb f) g),
    hp.ae (tensor_ae (Lp.compMeasurePreserving B hb f) g),
    hp.ae (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_compMeasurePreserving f hb))] with x h₁ h₂ h₃ h₄ h₅ h₆
  change swap _ x = pull ha (tensor f g) (exchange x) at h₁
  change Lp.compMeasurePreserving B hb f (align A x).1 = f (B (align A x).1) at h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆,hc]

theorem exchange_inner (ha : MeasurePreserving A (μ.prod ν) (μ.prod ν))
    (hb : MeasurePreserving B (μ.prod μ) (μ.prod μ))
    (hc : ∀ x, align A (exchange x) = (B (align A x).1,(align A x).2))
    (p q r s : Lp ℂ 2 μ) (a b c d : Lp ℂ 2 ν) :
    ⟪tensor (Lp.compMeasurePreserving A ha (tensor p a))
        (Lp.compMeasurePreserving A ha (tensor q b)),
      swap (tensor (Lp.compMeasurePreserving A ha (tensor r c))
        (Lp.compMeasurePreserving A ha (tensor s d)))⟫_ℂ =
    ⟪a,c⟫_ℂ * ⟪b,d⟫_ℂ * ⟪tensor p q,Lp.compMeasurePreserving B hb (tensor r s)⟫_ℂ := by
  rw [← pull_tensor,← pull_tensor,swap_pull ha hb hc,(pull ha).inner_map_map,inner_tensor,
    inner_tensor,mul_comm]

end Regroup
end Strichartz.ProductL2
