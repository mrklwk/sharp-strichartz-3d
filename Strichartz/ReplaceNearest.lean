module

public import Strichartz.ArcJointMoments
import all Strichartz.ArcJointMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A nearest one-dimensional Gaussian, obtained by squaring the input. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss

theorem Width.pair {a : ℂ} {p : LineH} {q : LineH}
    (hp : Width a p) (hq : Width a q) : Width a (Cube.separatedInput p q) := by
  obtain ⟨hp₁,ha,C,b,hC,hp⟩ := hp
  obtain ⟨hq₁,_,D,c,hD,hq⟩ := hq

  let B : Plane₂ →L[ℝ] ℂ :=
    b.comp (WithLp.fstL 2 ℝ ℝ ℝ) + c.comp (WithLp.sndL 2 ℝ ℝ ℝ)
  refine ⟨by rw [Cube.factor_norm,hp₁,hq₁,one_mul],ha,C*D,B,mul_ne_zero hC hD,?_⟩
  have h₁ : ⇑p =ᵐ[volume] (fun x => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) := hp
  have h₂ : ⇑q =ᵐ[volume] (fun y => D * Complex.exp (-a*(↑‖y‖:ℂ)^2/2 + c y)) := hq
  filter_upwards [Cube.factor_ae p q,Cube.prodFn_congr h₁ h₂] with x hx he
  change p x.ofLp.1 * q x.ofLp.2 =
    C * Complex.exp (-a*(↑‖x.ofLp.1‖:ℂ)^2/2 + b x.ofLp.1) *
    (D * Complex.exp (-a*(↑‖x.ofLp.2‖:ℂ)^2/2 + c x.ofLp.2)) at he
  have hB : B x = b x.ofLp.1 + c x.ofLp.2 := rfl
  have hnorm : (↑‖x‖:ℂ)^2 = (↑‖x.ofLp.1‖:ℂ)^2 + (↑‖x.ofLp.2‖:ℂ)^2 := by
    exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx,he,hB,hnorm,mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  ring

end Strichartz.Free.Gauss

namespace Strichartz.Free
open Gauss Stability
theorem Cube.inner_pair (v w p q : LineH) :
    ⟪Cube.separatedInput v w, Cube.separatedInput p q⟫_ℂ =
      ⟪v,p⟫_ℂ * ⟪w,q⟫_ℂ := by
  unfold Cube.separatedInput
  rw [Cube.joinL2.inner_map_map,ProductL2.inner_tensor]

private theorem nearest_line_raw (v : LineH) (hv : ‖v‖ = 1) :
    ∃ (a : ℂ) (q : LineH), Width a q ∧ ∀ {b : ℂ} {r : LineH}, Width b r →
      ‖⟪v,r⟫_ℂ‖ ≤ ‖⟪v,q⟫_ℂ‖ := by
  obtain ⟨a,G,hG,hm⟩ := attained (lineSquare v) (by rw [lineSquare_norm,hv,one_mul])
  obtain ⟨u,w,hu,hw,rfl⟩ := plane_lift hG
  have ht {b : ℂ} {r : LineH} (hr : Width b r) :
      ‖⟪v,r⟫_ℂ‖^2 ≤ ‖⟪v,u⟫_ℂ‖*‖⟪v,w⟫_ℂ‖ := by
    have h := hm (hr.pair hr)
    simp only [overlap,lineSquare,Cube.inner_pair,norm_mul,←sq,norm_pow] at h
    exact le_of_sq_le_sq h (by positivity)
  rcases le_total ‖⟪v,u⟫_ℂ‖ ‖⟪v,w⟫_ℂ‖ with h|h
  · refine ⟨a,w,hw,fun hr => le_of_sq_le_sq ((ht hr).trans ?_) (norm_nonneg _)⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · refine ⟨a,u,hu,fun hr => le_of_sq_le_sq ((ht hr).trans ?_) (norm_nonneg _)⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem Gauss.Width.unit_phase {a z : ℂ} {q : LineH} (hq : Width a q)
    (hz : ‖z‖ = 1) : Width a (z • q) := by
  obtain ⟨hn,ha,C,b,hC,he⟩ := hq
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨by rw [norm_smul,hz,hn,one_mul],ha,z*C,b,mul_ne_zero hz' hC,?_⟩
  filter_upwards [Lp.coeFn_smul z q,he] with x hx hx'
  rw [hx,Pi.smul_apply,smul_eq_mul,hx',mul_assoc]

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def BestLine (a : ℂ) (q : LineH) :=
  Width a q ∧ ⟪d.v o₁,q⟫_ℂ = (d.lineHit q : ℂ) ∧
    ∀ {b : ℂ} {r : LineH}, Width b r → d.lineHit r ≤ d.lineHit q

theorem best_line : ∃ (a : ℂ) (q : LineH), d.BestLine a q := by
  obtain ⟨a,q,hq,hm⟩ := nearest_line_raw _ (d.line.norm_eq_one o₁)
  let z := ⟪d.v o₁,q⟫_ℂ
  obtain ⟨w,hw,he⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w*z = ↑‖z‖ := by
    by_cases h : z = 0
    · exact ⟨1, norm_one,by simp [h]⟩
    refine ⟨↑‖z‖/z,?_,div_mul_cancel₀ _ h⟩
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  have h : d.lineHit (w • q) = d.lineHit q := by
    rw [lineHit,inner_smul_right,norm_mul,hw,one_mul]; rfl
  refine ⟨a,w • q,hq.unit_phase hw,?_,?_⟩
  · rw [h,inner_smul_right]
    exact he
  intro b r hr
  rw [h]
  exact hm hr

def miss (q : LineH) := 1-d.lineHit q^2

theorem miss_nonneg {a : ℂ} {q : LineH} (hq : Width a q) : 0 ≤ d.miss q := by
  unfold miss
  have h : d.lineHit q ≤ 1 := by
    simpa only [lineHit,d.line.norm_eq_one,hq.1,one_mul] using
      (@norm_inner_le_norm ℂ LineH _ _ _ (d.v o₁) q)
  have hnonneg : 0 ≤ d.lineHit q := by unfold lineHit; exact norm_nonneg _
  exact sub_nonneg.mpr (by simpa only [one_pow] using pow_le_pow_left₀ hnonneg h 2)

end Decomposition
end Strichartz.Free
