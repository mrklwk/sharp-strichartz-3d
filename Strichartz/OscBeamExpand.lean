module

public import Strichartz.OscBeamFlow
import all Strichartz.OscBeamFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Finite reconstruction before and after evolution. The Hermite energy
cutoff bounds both output indices by twice the input cutoff. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock

private theorem finite_reconstruct {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [DecidableEq ι]
    {e : ι → E} (ho : Orthonormal ℂ e) (ht : Tight e)
    (q : E) (s : Finset ι) (hz : ∀ i, i ∉ s → ⟪q,e i⟫_ℂ = 0) :
    q = ∑ i ∈ s, ⟪e i,q⟫_ℂ • e i := by
  apply sub_eq_zero.mp
  apply ht.ext_zero
  intro j
  rw [inner_eq_zero_symm,inner_sub_right,inner_sum]
  simp_rw [inner_smul_right,orthonormal_iff_ite.mp ho]
  by_cases hj : j ∈ s
  · simp [hj]
  · simp [hj,inner_eq_zero_symm.mp (hz j hj)]

variable {a : ℂ} (ha : 0 < a.re) {N : ℕ} {u v : LineH}

def beamCoeff (ha : 0 < a.re) (u v : LineH) (k l : ℕ) :=
  ⟪tensor (Basis.h ha k) (Basis.h ha l),beam (tensor u v)⟫_ℂ

theorem beam_reconstruct (hu : u ∈ lineSpan ha N) (hv : v ∈ lineSpan ha N) :
    beam (tensor u v) =
      ∑ k ∈ range (2*N+1), ∑ l ∈ range (2*N+1),
        beamCoeff ha u v k l • tensor (Basis.h ha k) (Basis.h ha l) := by
  have ht := basis_tight (Basis.h ha)
  have ho := (Basis.h ha).orthonormal
  have hs := finite_reconstruct (tensor_orthonormal ho ho) (ht.tensor_product ht)
    (beam (tensor u v)) (range (2*N+1) ×ˢ range (2*N+1)) (fun i hi =>
      Basis.beam_cutoff ha hu hv i.1 i.2 (by
        simp only [mem_product,mem_range] at hi
        omega))
  rw [sum_product] at hs
  exact hs

theorem beam_evolution (t : ℝ) (hu : u ∈ lineSpan ha N) (hv : v ∈ lineSpan ha N) :
    beam (tensor (lineFlow t u) (lineFlow t v)) =
      ∑ k ∈ range (2*N+1), ∑ l ∈ range (2*N+1),
        beamCoeff ha u v k l •
          tensor (lineFlow t (Basis.h ha k)) (lineFlow t (Basis.h ha l)) := by
  have he := congrArg (beamFlow t) (beam_reconstruct ha hu hv)
  simp only [beamFlow_turn,beamFlow_tensor,map_sum,map_smul] at he
  exact he

theorem flow_representative (t : ℝ) {F : ℕ → ℝ → ℂ}
    (hF : ∀ n, Continuous (F n) ∧ (⇑(lineFlow t (Basis.h ha n)) =ᵐ[volume] F n))
    (hu : u ∈ lineSpan ha N) :
    ∃ f : ℝ → ℂ, Continuous f ∧ ⇑(lineFlow t u) =ᵐ[volume] f := by
  unfold lineSpan at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,_,rfl⟩ := hx
    exact ⟨F n,hF n⟩
  | zero =>
    have hz : lineFlow t 0 = 0 := norm_eq_zero.mp ((lineFlow_norm t 0).trans norm_zero)
    exact ⟨0,continuous_const,by rw [hz]; exact Lp.coeFn_zero ℂ 2 volume⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,he⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    refine ⟨fun s => f s + g s,hf.add hg,?_⟩
    have hh : lineFlow t (x+y) = lineFlow t x + lineFlow t y := by
      simpa only [lineFlow,one_smul] using DimFlow.flow_linear t 1 1 x y
    rw [hh]
    filter_upwards [Lp.coeFn_add (lineFlow t x) (lineFlow t y),he,hg'] with s h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃]
  | smul c x _ hx =>
    obtain ⟨f,hf,he⟩ := hx
    refine ⟨fun s => c * f s,continuous_const.mul hf,?_⟩
    have hh : lineFlow t (c • x) = c • lineFlow t x := by
      simpa only [lineFlow,zero_smul,add_zero] using DimFlow.flow_linear t c 0 x x
    rw [hh]
    filter_upwards [Lp.coeFn_smul c (lineFlow t x),he] with s h₁ h₂
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂]

end Strichartz.Free.Gauss.Signed.Coordinates
