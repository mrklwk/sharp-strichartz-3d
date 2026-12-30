module

public import Strichartz.ProductTotal
import all Strichartz.ProductTotal
public import Strichartz.KernelOpCompact
import all Strichartz.KernelOpCompact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Compact integral operators on product spaces -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

theorem system (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    KernelOp.System (fun (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) => tensor (bar u) v) := by
  constructor
  · intro u x v y
    rw [inner_tensor,inner_bar]
  · intro u v
    rw [norm_tensor,norm_bar]
  · have he : Set.range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor (bar p.1) p.2) =
        Set.range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor p.1 p.2) := by
      ext z
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨(bar p.1,p.2),rfl⟩
      · rintro ⟨p,rfl⟩
        exact ⟨(bar p.1,p.2),by simp [bar_bar]⟩
    rw [he,total]

theorem compact_of_integral_kernel (T : Lp ℂ 2 μ → Lp ℂ 2 ν) {k : α × β → ℂ}
    (hk : MemLp k 2 (μ.prod ν))
    (ht : ∀ u, ⇑(T u) =ᵐ[ν] fun y => ∫ x, k (x,y) * u x ∂μ) :
    IsCompactOperator T := by
  let h := system μ ν
  let F := hk.toLp k
  have he : T = ⇑(h.transform F) := by
    funext u
    apply ext_inner_left ℂ
    intro v
    have hp : ⟪v,h.transform F u⟫_ℂ = ⟪tensor (bar u) v,F⟫_ℂ := by
      rw [← inner_conj_symm,h.pairing,inner_conj_symm]
    let K := fun z : α × β => k z * u z.1 * conj (v z.2)
    have ha : (fun z => ⟪tensor (bar u) v z,F z⟫_ℂ) =ᵐ[μ.prod ν] K := by
      filter_upwards [tensor_ae (bar u) v,Measure.quasiMeasurePreserving_fst.ae (bar_ae u),
        hk.coeFn_toLp] with z hz hu hf
      change F z = k z at hf
      simp only [RCLike.inner_apply,K,hz,hu,hf,map_mul,starRingEnd_self_apply]
      ring
    have hi : Integrable K (μ.prod ν) :=
      (L2.integrable_inner (𝕜 := ℂ) (tensor (bar u) v) F).congr ha
    rw [hp,L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((integral_congr_ae ha).trans (integral_prod_symm K hi)).symm
    apply integral_congr_ae
    filter_upwards [ht u] with y hy
    rw [RCLike.inner_apply,hy]
    exact (integral_mul_const (μ := μ) (conj (v y)) (fun x => k (x,y) * u x)).symm
  rw [he]
  exact h.compact F

end Strichartz.ProductL2
