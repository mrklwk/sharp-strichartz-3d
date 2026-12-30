module

public import Strichartz.StabilityRows
import all Strichartz.StabilityRows
public import Strichartz.CubeFourier
import all Strichartz.CubeFourier
public import Strichartz.ProductTotal
import all Strichartz.ProductTotal
public import Strichartz.SharpGaussNearest
import all Strichartz.SharpGaussNearest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Compactness of positive overlap levels for lifted Gaussian packets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Stability
open Gauss ProductL2

theorem level_compact (f : H) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set H, IsCompact K ∧ (∀ g ∈ K, Gaussian g) ∧
      ∀ g : H, Gaussian g → η ≤ ‖⟪f,g⟫_ℂ‖ → g ∈ K := by
  obtain ⟨M,P,R,hM,hb⟩ := boxes f hη
  let S : Set Params := Icc (1/M) M ×ˢ Icc (-M) M ×ˢ Metric.closedBall 0 P ×ˢ
    Metric.closedBall 0 R ×ˢ Metric.sphere 0 1
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))))
  have hs : S ⊆ {z : Params | 0 < z.1 ∧ ‖z.2.2.2.2‖ = 1} := by
    intro z hz
    exact ⟨lt_of_lt_of_le (by positivity : 0 < 1/M) hz.1.1,
      by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2.2.2.2⟩
  refine ⟨build '' S,hc.image_of_continuousOn (continuous_build.mono hs),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hp,hu⟩ := hs hz
    rw [build,dif_pos hp]
    exact wave_gaussian hp _ _ _ hu
  intro g hg hi
  obtain ⟨a,b,p,q,c,ha,hu,he⟩ := hg
  have eq : wave ha b p q c = g := Lp.ext ((wave_ae ha b p q c).trans he.symm)
  rw [← eq] at hi
  obtain ⟨hl,hr,ht,hp,hq⟩ := hb a b p q c ha hu hi
  refine ⟨(a,b,p,q,c),⟨⟨hl,hr⟩,abs_le.mp ht,?_,?_,?_⟩,?_⟩
  · simpa using hp
  · simpa using hq
  · simpa using hu
  · simpa only [build,dif_pos ha] using eq

private theorem weak_product {u v : ℕ → LineH} (hv : ∀ n, ‖v n‖ = 1)
    (hw : ∀ q : LineH, Tendsto (fun n => ‖⟪q,u n⟫_ℂ‖) atTop (𝓝 0))
    {y : Cube.SplitH} (hy : y ∈ Submodule.span ℂ
      (Set.range (fun p : LineH × LineH => tensor p.1 p.2))) :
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
theorem line_test {u v : ℕ → LineH} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1)
    {f : PlaneH} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ᶠ n in atTop, δ ≤ ‖⟪f,Cube.separatedInput (u n) (v n)⟫_ℂ‖) :
    ∃ q : LineH, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ ‖⟪q,u n⟫_ℂ‖ := by
  by_contra! hn
  have hw (q : LineH) : Tendsto (fun n => ‖⟪q,u n⟫_ℂ‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hn q ε hε] with n hn'
    simpa only [dist_zero_right,norm_norm] using hn'
  have hd : Dense ((Submodule.span ℂ
      (Set.range (fun p : LineH × LineH => tensor p.1 p.2))) : Set Cube.SplitH) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,ProductL2.total]
    rfl
  obtain ⟨y,hy,hdy⟩ := hd.exists_dist_lt (Cube.joinL2.symm f) (half_pos hδ)
  have ht := weak_product hv hw hy
  obtain ⟨n,hn,hn'⟩ := (hf.and (ht.eventually (gt_mem_nhds (half_pos hδ)))).exists
  rw [dist_eq_norm] at hdy
  have hsub := norm_inner_le_norm (𝕜 := ℂ) (Cube.joinL2.symm f - y) (tensor (u n) (v n))
  rw [norm_tensor,hu,hv,one_mul,mul_one,inner_sub_left] at hsub
  have he : ⟪f,Cube.separatedInput (u n) (v n)⟫_ℂ =
      ⟪Cube.joinL2.symm f,tensor (u n) (v n)⟫_ℂ := by
    rw [← Cube.joinL2.inner_map_map,Cube.joinL2.apply_symm_apply]
    rfl
  rw [he] at hn
  linarith only [hn,hn',hdy,hsub,norm_sub_norm_le
    ⟪Cube.joinL2.symm f,tensor (u n) (v n)⟫_ℂ ⟪y,tensor (u n) (v n)⟫_ℂ]

end Strichartz.Free.Stability
