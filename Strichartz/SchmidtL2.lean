module

public import Strichartz.SmoothCompactKernel
import all Strichartz.SmoothCompactKernel
public import Strichartz.ProductTotal
import all Strichartz.ProductTotal
public import Strichartz.KernelOpReconstruct
import all Strichartz.KernelOpReconstruct
public import Strichartz.Svd
import all Strichartz.Svd
public import Strichartz.SvdLeading
import all Strichartz.SvdLeading

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The Schmidt decomposition for L² of a product -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem orth_bar {ι : Type} {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) :
    Orthonormal ℂ (fun i => bar (e i)) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [inner_bar,he,eq_comm (a := j)]

theorem schmidt [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (f : Lp ℂ 2 (μ.prod ν)) :
    ∃ (ι : Type) (_ : Countable ι) (e : ι → Lp ℂ 2 μ) (v : ι → Lp ℂ 2 ν)
      (a : ι → ℝ), Orthonormal ℂ e ∧ Orthonormal ℂ v ∧ (∀ i, 0 < a i) ∧
      HasSum (fun i => a i ^ 2) (‖f‖^2) ∧
      HasSum (fun i => (a i:ℂ) • tensor (e i) (v i)) f := by
  have h := system μ ν
  obtain ⟨ι,hi,e,v,a,he,hv,ha,hs,hz⟩ :=
    Svd.schmidt (h.transform f) (h.compact f)
  obtain ⟨hx,hn⟩ := h.reconstruct f he hv ha hs hz
  exact ⟨ι,hi,_,v,a,orth_bar he,hv,ha,hn,hx⟩

theorem top_schmidt [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    {f : Lp ℂ 2 (μ.prod ν)} (hf : ‖f‖ = 1) :
    ∃ (ι : Type) (_ : Countable ι) (e : Unit ⊕ ι → Lp ℂ 2 μ)
      (v : Unit ⊕ ι → Lp ℂ 2 ν) (a : Unit ⊕ ι → ℝ),
      Orthonormal ℂ e ∧ Orthonormal ℂ v ∧ (∀ i, 0 < a i) ∧
      (∀ i, a i ≤ a (.inl ())) ∧ HasSum (fun i => a i ^ 2) 1 ∧
      HasSum (fun i => (a i:ℂ) • tensor (e i) (v i)) f := by
  obtain ⟨ι,hi,e,v,a,he,hv,ha,hn,hx⟩ := schmidt f
  rw [hf,one_pow] at hn
  exact Svd.leading_series (P := fun u w b => (b:ℂ) • tensor u w) he hv ha hn hx

end Strichartz.ProductL2
