module

public import Strichartz.SharpGaussTest
import all Strichartz.SharpGaussTest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # It suffices to test finite linear combinations of real translates

Only the data are restricted to a dense span. The closest Gaussian may
have any width and phase. The density argument passes the variational
conclusion to the limit and never assumes continuity of a choice of maximizer.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

def translates : Submodule ℂ H :=
  Submodule.span ℂ (Set.range (fun q : R3 => wave one_pos 0 0 q 1))

theorem unit_approx {f : H} (hf : ‖f‖ = 1) :
    ∃ u : ℕ → H, Tendsto u atTop (𝓝 f) ∧ ∀ᶠ n in atTop, u n ∈ translates ∧ ‖u n‖ = 1 := by
  have h : f ∈ closure (translates : Set H) := by
    change f ∈ translates.topologicalClosure
    rw [translates,wave_dense one_pos 0 0 norm_one]
    exact Submodule.mem_top
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp h
  have hn := ht.norm
  rw [hf] at hn
  refine ⟨fun n => (↑‖v n‖ : ℂ)⁻¹ • v n,?_,?_⟩
  · simpa only [Complex.ofReal_one,inv_one,one_smul] using
      ((hn.ofReal.inv₀ (by simp)).smul ht)
  · filter_upwards [hn.eventually (lt_mem_nhds zero_lt_one)] with n hn'
    refine ⟨translates.smul_mem _ (hv n),?_⟩
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (ne_of_gt hn')]

theorem large_open {f : H} (hl : Large f) : ∀ᶠ u in 𝓝 f, Large u := by
  obtain ⟨g,hg,h⟩ := hl
  have hc : Continuous (fun u : H => ‖⟪u,g⟫_ℂ‖^2) := by fun_prop
  filter_upwards [(hc.tendsto f).eventually (lt_mem_nhds h)] with u hu
  exact ⟨g,hg,hu⟩

def FiniteTests : Prop := ∀ u ∈ translates, Test u

theorem finite_estimate (hs : FiniteTests) {f g : H} (hf : ‖f‖ = 1) (hl : Large f)
    (hm : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖)
    (hd : value J-J f < value J/10^14) :
    value J - constant ≤ 180000*(value J-J f) ∧
    value J*(1-‖⟪f,g⟫_ℂ‖) ≤ 676*(value J-J f) := by
  obtain ⟨u,ht,ha⟩ := unit_approx hf
  have hj : Tendsto (fun n => value J-J (u n)) atTop (𝓝 (value J-J f)) :=
    ((continuous_J.tendsto f).comp ht).const_sub _
  have hb : ∀ᶠ n in atTop,
      value J - constant ≤ 180000*(value J-J (u n)) ∧
      value J*(1-(‖u n-f‖+‖⟪f,g⟫_ℂ‖)) ≤ 676*(value J-J (u n)) := by
    filter_upwards [ha,ht.eventually (large_open hl),hj.eventually (gt_mem_nhds hd)]
      with n hn hu hx
    obtain ⟨h₁,w,hw,h₂⟩ := estimate hn.2 hu (le_of_lt hx) (hs _ hn.1)
    have hw' : ‖⟪u n,w⟫_ℂ‖ ≤ ‖u n-f‖+‖⟪f,g⟫_ℂ‖ := by
      have hp := norm_inner_le_norm (𝕜 := ℂ) (u n-f) w
      rw [inner_sub_left,hw.unit,mul_one] at hp
      linarith only [hp,hm w hw,norm_sub_norm_le ⟪u n,w⟫_ℂ ⟪f,w⟫_ℂ]
    exact ⟨h₁,(mul_le_mul_of_nonneg_left (sub_le_sub_left hw' 1) law.value_pos.le).trans h₂⟩
  refine ⟨ge_of_tendsto (hj.const_mul 180000) (hb.mono fun _ h => h.1),?_⟩
  have hz : Tendsto (fun n => value J*(1-(‖u n-f‖+‖⟪f,g⟫_ℂ‖))) atTop
      (𝓝 (value J*(1-‖⟪f,g⟫_ℂ‖))) := by
    simpa only [zero_add] using
      (((tendsto_iff_norm_sub_tendsto_zero.mp ht).add_const ‖⟪f,g⟫_ℂ‖).const_sub 1).const_mul (value J)
  exact le_of_tendsto_of_tendsto hz (hj.const_mul 676) (hb.mono fun _ h => h.2)

end Strichartz.Free.Gauss
