module

public import Strichartz.ProductContinuity
import all Strichartz.ProductContinuity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Interchanging the two copies of the second coordinate

On the product of two copies of the underlying space, exchange the
two line coordinates. The resulting isometry defines the purity
directly on initial data without any choice of singular vectors.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

def exchange (p : (α × β) × (α × β)) :=
  ((p.1.1,p.2.2),(p.2.1,p.1.2))

theorem exchange_preserving (μ : Measure α) (ν : Measure β)
    [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving exchange ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h₂ := measurePreserving_prodAssoc ν μ ν
  have h₃ : MeasurePreserving Prod.swap ((ν.prod μ).prod ν) (ν.prod (ν.prod μ)) :=
    Measure.measurePreserving_swap
  have h₄ : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have h₅ := ((MeasurePreserving.id ν).prod h₄).comp
    (h₃.comp (MeasurePreserving.symm _ h₂))
  exact (MeasurePreserving.symm _ h₁).comp (((MeasurePreserving.id μ).prod h₅).comp h₁)

def swapMap (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν)) →ₗᵢ[ℂ] Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν)) :=
  Lp.compMeasurePreservingₗᵢ ℂ exchange (exchange_preserving μ ν)

def swap (F : Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν))) : Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν)) :=
  swapMap μ ν F

theorem swap_ae (F : Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν))) :
    ∀ᵐ p ∂((μ.prod ν).prod (μ.prod ν)), swap F p = F ((p.1.1,p.2.2),(p.2.1,p.1.2)) :=
  Lp.coeFn_compMeasurePreserving F (exchange_preserving μ ν)

def purity (f : Lp ℂ 2 (μ.prod ν)) : ℝ := (⟪tensor f f, swap (tensor f f)⟫_ℂ).re

theorem continuous_purity (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    Continuous (fun f : Lp ℂ 2 (μ.prod ν) => purity f) := by
  have hc : Continuous (fun f : Lp ℂ 2 (μ.prod ν) => tensor f f) :=
    (continuous_tensor (μ.prod ν) (μ.prod ν)).comp (continuous_id.prodMk continuous_id)
  exact Complex.continuous_re.comp (hc.inner ((swapMap μ ν).continuous.comp hc))

omit [SigmaFinite μ] [SigmaFinite ν] in
private theorem four_ae (a c : Lp ℂ 2 μ) (b d : Lp ℂ 2 ν) :
    ∀ᵐ p ∂((μ.prod ν).prod (μ.prod ν)),
      tensor (tensor a b) (tensor c d) p = (a p.1.1 * b p.1.2) * (c p.2.1 * d p.2.2) := by
  filter_upwards [tensor_ae (tensor a b) (tensor c d),
    Measure.quasiMeasurePreserving_fst.ae (tensor_ae a b),
    Measure.quasiMeasurePreserving_snd.ae (tensor_ae c d)] with p hp h₁ h₂
  rw [hp,h₁,h₂]

theorem swap_tensor (a c : Lp ℂ 2 μ) (b d : Lp ℂ 2 ν) :
    swap (tensor (tensor a b) (tensor c d)) = tensor (tensor a d) (tensor c b) := by
  apply Lp.ext
  filter_upwards [swap_ae (tensor (tensor a b) (tensor c d)),
    (exchange_preserving μ ν).quasiMeasurePreserving.ae (four_ae a c b d),
    four_ae a c d b] with p hp hq hr
  rw [hp,hr]
  dsimp [exchange] at hq
  rw [hq]
  ring

end Strichartz.ProductL2
