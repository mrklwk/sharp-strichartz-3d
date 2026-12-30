module

public import Strichartz.Sharp3D
import all Strichartz.Sharp3D
public import Strichartz.PacketDirectScale
import all Strichartz.PacketDirectScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The remaining joint inequality on a restricted range of finite packets

Only the range 2 < m < 809/191 is needed. Norm continuity handles
approximation inside the open interval. Contraction of the residual
preserves the tangent and curvature conditions and recovers the upper
endpoint by a second limit.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens

def JointTests : Prop :=
  ∀ {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) (γ : ℂ), ‖γ‖ = 1 →
    ∀ (S : Finset R3) (d : R3 → ℂ),
      let g := wave ha b p q γ
      let v := packetSum ha b p q γ S d
      let m := kernelGram S d
      TangentZero g v → Curvature g v → 2 < m ∧ m < 809/191 →
        9/8*√m*kernelSecond S d + 172/1000*|kernelThird S d| ≤
          √m*(4459/10000*m + 86/1000*(3/5))*constant

theorem JointTests.matched (h : JointTests) {g v : H} (hm : Matched g v)
    (ht : TangentZero g v) (hc : Curvature g v)
    (hs : 2 < ‖v‖^2 ∧ ‖v‖^2 < 809/191) : Bounds g v := by
  obtain ⟨a,b,p,q,γ,ha,hγ,rfl,hv⟩ := hm
  obtain ⟨S,d,rfl⟩ := exists_packetSum ha b p q hv
  have hq := quadratic (wave_gaussian ha b p q hγ) ht
  rw [quad, packetSum_second ha b p q hγ S d, packetSum_norm ha b p q hγ S d] at hq
  rw [packetSum_norm ha b p q hγ S d] at hs
  exact (kernel_equiv ha b p q hγ S d).mpr ⟨hq,h ha b p q γ hγ S d ht hc hs⟩

theorem JointTests.interior (h : JointTests) {g v : H} (hg : Gaussian g)
    (ht : TangentZero g v) (hc : Curvature g v)
    (hs : 2 < ‖v‖^2 ∧ ‖v‖^2 < 809/191) : Bounds g v := by
  obtain ⟨u,hu,hh⟩ := matched_approx hg ht hc
  refine (closed_bounds g).mem_of_tendsto hu ?_
  have hn := hu.norm.pow 2
  filter_upwards [hn.eventually (lt_mem_nhds hs.1), hn.eventually (gt_mem_nhds hs.2)]
    with n hlo hhi
  exact h.matched (hh n).1 (hh n).2.1 (hh n).2.2 ⟨hlo,hhi⟩

private theorem stat_contract (g v : H) (t : ℝ)
    (A B : ℂ) (L : R3 →L[ℝ] ℂ) (k : ℕ) :
    stat g ((t:ℂ) • v) A B L k = (t:ℂ) * stat g v A B L k := by
  unfold stat
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (t:ℂ) v] with x hx
  rw [hx, Pi.smul_apply, inner_smul_left, Complex.conj_ofReal, mul_assoc]

private theorem contract_residual {g v : H} (ht : TangentZero g v) (hc : Curvature g v)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    TangentZero g ((t:ℂ) • v) ∧ Curvature g ((t:ℂ) • v) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [stat_contract, ht.1, mul_zero]
  · intro a L
    rw [stat_contract, ht.2, mul_zero]
  · intro A B L
    rw [stat_contract, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hc A B L)

theorem JointTests.extend (h : JointTests) {g v : H} (hg : Gaussian g)
    (ht : TangentZero g v) (hc : Curvature g v)
    (hs : 2 < ‖v‖^2 ∧ ‖v‖^2 ≤ 809/191) : Bounds g v := by
  have hu : Tendsto (fun t : ℝ => (t:ℂ) • v) (𝓝[<] 1) (𝓝 v) := by
    have hu : Continuous (fun t : ℝ => (t:ℂ) • v) := by fun_prop
    simpa using (hu.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  refine (closed_bounds g).mem_of_tendsto hu ?_
  have hp : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp, self_mem_nhdsWithin, (hu.norm.pow 2).eventually (lt_mem_nhds hs.1)]
    with t ht₀ ht₁ hlo
  change t < 1 at ht₁
  obtain ⟨ht',hc'⟩ := contract_residual ht hc ht₀.le ht₁.le
  refine h.interior hg ht' hc' ⟨hlo,?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht₀.le, mul_pow]
  have hpos : 0 < ‖v‖^2 := lt_trans (by norm_num) hs.1
  exact (mul_lt_of_lt_one_left hpos (by nlinarith only [ht₀,ht₁])).trans_le hs.2

end Strichartz.Free.Gauss
