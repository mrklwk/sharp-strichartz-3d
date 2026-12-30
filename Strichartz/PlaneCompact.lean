module

public import Strichartz.StabilityNearest
import all Strichartz.StabilityNearest
public import Strichartz.ProjectFactor
import all Strichartz.ProjectFactor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Compactness for a maximizing sequence of plane factors with free line tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Stability
open Gauss ProductL2

private theorem weak_product {u : ℕ → PlaneH} {v : ℕ → LineH} (hv : ∀ n, ‖v n‖ = 1)
    (hw : ∀ q : PlaneH, Tendsto (fun n => ‖⟪q,u n⟫_ℂ‖) atTop (𝓝 0))
    {y : SplitH} (hy : y ∈ Submodule.span ℂ
      (Set.range (fun p : PlaneH × LineH => tensor p.1 p.2))) :
    Tendsto (fun n => ‖⟪y,tensor (u n) (v n)⟫_ℂ‖) atTop (𝓝 0) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨q,r⟩,rfl⟩ := hy
    have h := (hw q).mul_const ‖r‖
    rw [zero_mul] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    rw [inner_tensor,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [hv,mul_one] using norm_inner_le_norm (𝕜 := ℂ) r (v n)
  | zero => simp
  | add x y _ _ hx hy =>
    have h := hx.add hy
    rw [add_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    rw [inner_add_left]
    exact norm_add_le _ _
  | smul c x _ hx =>
    have h := hx.const_mul ‖c‖
    rw [mul_zero] at h
    simpa only [inner_smul_left,norm_mul,Complex.norm_conj] using h

/-- A sequence of products keeping nonzero overlap with a fixed test vector
must keep nonzero overlap in the first coordinate with some fixed test. -/
theorem plane_test {u : ℕ → PlaneH} {v : ℕ → LineH} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1)
    {f : H} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᶠ n in atTop, δ ≤ ‖⟪f,separatedInput (u n) (v n)⟫_ℂ‖) :
    ∃ q : PlaneH, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ ‖⟪q,u n⟫_ℂ‖ := by
  by_contra! hn
  have hw (q : PlaneH) : Tendsto (fun n => ‖⟪q,u n⟫_ℂ‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hn q ε hε] with n hn'
    simpa only [dist_zero_right,norm_norm] using hn'
  have hd : Dense ((Submodule.span ℂ
      (Set.range (fun p : PlaneH × LineH => tensor p.1 p.2))) : Set SplitH) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,ProductL2.total]
    rfl
  obtain ⟨y,hy,hdy⟩ := hd.exists_dist_lt (joinL2.symm f) (half_pos hδ)
  have ht := weak_product hv hw hy
  obtain ⟨n,hn,hn'⟩ := (hf.and (ht.eventually (gt_mem_nhds (half_pos hδ)))).exists
  rw [dist_eq_norm] at hdy
  have hsub := norm_inner_le_norm (𝕜 := ℂ) (joinL2.symm f - y) (tensor (u n) (v n))
  rw [norm_tensor,hu,hv,one_mul,mul_one,inner_sub_left] at hsub
  have he : ⟪f,separatedInput (u n) (v n)⟫_ℂ =
      ⟪joinL2.symm f,tensor (u n) (v n)⟫_ℂ := by
    rw [← joinL2.inner_map_map,joinL2.apply_symm_apply]
    rfl
  rw [he] at hn
  linarith only [hn,hn',hdy,hsub,norm_sub_norm_le
    ⟪joinL2.symm f,tensor (u n) (v n)⟫_ℂ ⟪y,tensor (u n) (v n)⟫_ℂ]

end Strichartz.Free.Stability

namespace Strichartz.Free.Gauss
open Stability
set_option maxHeartbeats 800000 in
theorem lift_diff {F : H} {p G : PlaneH} {u v w : LineH}
    (hf : ‖F‖ = 1) (hg : ‖G‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪F,separatedInput p v⟫_ℂ‖ ≤ ‖⟪F,separatedInput G v⟫_ℂ‖ +
      ‖separatedInput p u - separatedInput G w‖ := by
  let c := ⟪u,w⟫_ℂ
  have hc : ‖c‖ ≤ 1 := by simpa [hu,hw,c] using norm_inner_le_norm (𝕜 := ℂ) u w
  have h : ‖separatedInput p v - c • separatedInput G v‖ ≤
      ‖separatedInput p u - separatedInput G w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,
      factor_inner,factor_inner,inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow,
      mul_one,mul_comm c,factor_norm,factor_norm,factor_norm,factor_norm,hg,hv,hw,hu,
      mul_one,mul_one,mul_one,one_pow]
    exact add_le_add le_rfl (pow_le_one₀ (norm_nonneg _) hc)
  have h₁ := norm_sub_norm_le ⟪F,separatedInput p v⟫_ℂ ⟪F,c • separatedInput G v⟫_ℂ
  rw [← inner_sub_right] at h₁
  have h₂ := h₁.trans (norm_inner_le_norm _ _)
  rw [hf,one_mul,inner_smul_right,norm_mul] at h₂
  exact sub_le_iff_le_add'.mp ((h₂.trans h).trans_eq rfl) |>.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc) le_rfl)

end Strichartz.Free.Gauss
