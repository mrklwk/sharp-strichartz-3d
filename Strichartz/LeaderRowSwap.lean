module

public import Strichartz.LeaderRowTop
import all Strichartz.LeaderRowTop

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Swap estimate for two orthogonal planar vectors -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology ENNReal
namespace Strichartz.Free.Row
open ProductL2

variable {ι : Type} {e v : ι → E} {p q : K} {a : ι → ℝ}

theorem L_one (p : K) (e v : E) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    L p (tensor e v) (tensor e v) p = W p e v := by
  rw [L_tensor,sqE,sqE,he,hv,← B_inner,← A_inner,sqE,sqE,W]
  push_cast
  ring

theorem L_finite (p : K) (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v) (a : ι → ℝ)
    (s : Finset ι) :
    L p (∑ i ∈ s, (a i:ℂ) • tensor (e i) (v i))
      (∑ i ∈ s, (a i:ℂ) • tensor (e i) (v i)) p =
      ↑(∑ i ∈ s, a i^2 * W p (e i) (v i)) := by
  classical
  have h : ∀ q : K, L p q (∑ i ∈ s, (a i:ℂ) • tensor (e i) (v i)) p =
      ∑ i ∈ s, (a i:ℂ)*L p q (tensor (e i) (v i)) p := by
    intro q
    simp only [L,swap,← tensorMap_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,inner_sum,inner_smul_right,mul_add,Finset.sum_add_distrib]
  have h' : ∀ q : K, L p (∑ i ∈ s, (a i:ℂ) • tensor (e i) (v i)) q p =
      ∑ i ∈ s, (a i:ℂ)*L p (tensor (e i) (v i)) q p := by
    intro q
    simp only [L,swap,← tensorMap_apply,map_sum,map_smul,sum_inner,inner_smul_left,
      Complex.conj_ofReal,mul_add,Finset.sum_add_distrib]
  rw [h,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h',Finset.sum_eq_single_of_mem i hi]
  · rw [L_one _ _ _ (he.norm_eq_one _) (hv.norm_eq_one _)]
    push_cast
    ring
  · intro j _ hj
    rw [L_tensor,he.2 hj,hv.2 hj]
    ring

theorem L_sum (p : K) (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v)
    (hs : HasSum (fun i => (a i:ℂ) • tensor (e i) (v i)) q) :
    HasSum (fun i => a i^2 * W p (e i) (v i)) (L p q q p).re := by
  have ht := continuous_tensor (volume.prod volume : Measure (ℝ × ℝ)) (volume.prod volume : Measure (ℝ × ℝ))
  have h₁ : Continuous (fun z : K => tensor p z) := ht.comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (fun z : K => tensor z p) := ht.comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun z => (L p z z p).re) :=
    Complex.continuous_re.comp ((h₁.inner ((swapMap volume volume).continuous.comp h₁)).add
      (h₁.inner ((swapMap volume volume).continuous.comp h₂)))
  unfold HasSum at hs ⊢
  simpa only [Function.comp_def,L_finite _ he hv,Complex.ofReal_re] using
    ((hc.tendsto q).comp hs)

theorem top_coeff (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v)
    (hs : HasSum (fun i => (a i:ℂ) • tensor (e i) (v i)) q) (j : ι) (x y : E) :
    ⟪q,tensor (e j) y⟫_ℂ = a j * ⟪v j,y⟫_ℂ ∧
    ⟪q,tensor x (v j)⟫_ℂ = a j * ⟪e j,x⟫_ℂ := by
  classical
  unfold HasSum at hs
  constructor
  · refine tendsto_nhds_unique (hs.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=tensor (e j) y)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with s hj
    have hj : j ∈ s := hj (Finset.mem_singleton_self j)
    rw [sum_inner,Finset.sum_eq_single_of_mem j hj]
    · rw [inner_smul_left,inner_tensor,orthonormal_iff_ite.mp he,if_pos rfl,one_mul,Complex.conj_ofReal]
    · intro i _ hi
      rw [inner_smul_left,inner_tensor,he.2 hi,zero_mul,mul_zero]
  · refine tendsto_nhds_unique (hs.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=tensor x (v j))))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with s hj
    have hj : j ∈ s := hj (Finset.mem_singleton_self j)
    rw [sum_inner,Finset.sum_eq_single_of_mem j hj]
    · rw [inner_smul_left,inner_tensor,orthonormal_iff_ite.mp hv,if_pos rfl,mul_one,Complex.conj_ofReal]
    · intro i _ hi
      rw [inner_smul_left,inner_tensor,hv.2 hi,mul_zero,mul_zero]

set_option maxHeartbeats 650000 in
theorem swap_bound (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪q,p⟫_ℂ = 0) :
    (L p q q p).re ≤ ProductL2.purity q + 1/2 := by
  classical
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨ι,hi,e,v,a,he,hv,ha,hm,hs⟩ := ProductL2.schmidt q
  rw [hq,one_pow] at hm
  obtain ⟨j,hj⟩ := Svd.largest ha hm
  have hq₄ := purity_sum he hv hs
  have h₀ := le_hasSum hq₄ j (fun i _ => by positivity)
  let b := min (a j^2) (√(ProductL2.purity q - a j^4))
  have hb : b ≤ a j^2 := min_le_left _ _
  have hb₀ : 0 ≤ b := le_min (sq_nonneg _) (sqrt_nonneg _)
  have hb₂ := pow_le_pow_left₀ hb₀ (min_le_right (a j^2) (√(ProductL2.purity q - a j^4))) 2
  rw [Real.sq_sqrt (sub_nonneg.mpr h₀)] at hb₂
  have htop := weight_top hp hq (he.norm_eq_one j) (hv.norm_eq_one j) ho
    (fun y => (top_coeff he hv hs j (e j) y).1)
    (fun x => (top_coeff he hv hs j x (v j)).2) hb
  have htail (i : ι) (hij : i ≠ j) : a i^2 ≤ b := by
    refine le_min (pow_le_pow_left₀ (ha i).le (hj i) 2) ?_
    apply (Real.le_sqrt (sq_nonneg _) (sub_nonneg.mpr h₀)).mpr
    have hu := sum_le_hasSum ({i,j} : Finset ι) (fun k _ => by positivity) hq₄
    rw [Finset.sum_pair hij] at hu
    linarith only [hu]
  refine le_of_tendsto (L_sum p he hv hs) ?_
  filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with s hs
  have hs : j ∈ s := hs (Finset.mem_singleton_self j)
  have hw : (∑ i ∈ s, a i^2 * W p (e i) (v i)) ≤
      (∑ i ∈ s, b * W p (e i) (v i)) + (a j^2-b)*W p (e j) (v j) := by
    rw [← Finset.sum_ite_eq_of_mem s j (fun _ => (a j^2-b)*W p (e j) (v j)) hs,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg (Ne.symm hij),add_zero]
      exact mul_le_mul_of_nonneg_right (htail i hij) (by unfold W; positivity)
  rw [← Finset.mul_sum] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left (weight_sum s hp he hv) hb₀,htop,hb₂]

end Strichartz.Free.Row
