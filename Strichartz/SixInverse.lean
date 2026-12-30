module

public import Strichartz.SixFinish
import all Strichartz.SixFinish
public import Strichartz.PolarSharp
import all Strichartz.PolarSharp

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Three inverse estimates for the planar fourth moment, valid at all deficits. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss Lens

namespace Six
open Strichartz.Free.Six

/-- Integrate the pointwise tangent estimate directly against the three
integrable excited terms of the continuous frame. -/
theorem frame_inequality {g : PlaneH} {m : ℝ} (hm : below g m) (n : ℕ) :
    (4*((n:ℝ)+4)+3) * (C g (n+4) / (((n:ℝ)+4)^2*(n+2))) ≤
    4*((n:ℝ)+4)*m * (C g (n+3) / (((n:ℝ)+3)^2*(n+1))) := by
  have h₁ := continuous_frame g (n+1) 1
  have h₂ := continuous_frame g (n+1) 2
  have h₃ := continuous_frame g (n+1) 3
  have h₀ := continuous_frame g (n+1) 0
  have h := continuous_frame g n 0
  have hi := integral_mono_ae
    ((h₁.1.add h₂.1).add h₃.1)
    (((h.1.const_mul m).sub h₀.1).const_mul (4*((n:ℝ)+4))) (by
      filter_upwards [probes g] with q hq
      obtain ⟨P⟩ := hq
      have hu : 0 ≤ U g q := (sq_nonneg _).trans_eq P.value
      have hp := mul_le_mul_of_nonneg_left (P.estimate hm)
        (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+4) (pow_nonneg hu (n+3)))
      simp only [momentTerm,Pi.add_apply,Pi.sub_apply,
        if_neg (by decide : (1:Fin 4) ≠ 0),if_neg (by decide : (2:Fin 4) ≠ 0),
        if_neg (by decide : (3:Fin 4) ≠ 0),Nat.cast_add,Nat.cast_one]
      rw [show n+1+3 = (n+3)+1 by omega, pow_succ _ (n+3)]
      unfold B at hp
      change _ ≤ 4 * ((n:ℝ)+4) * (m * U g q ^ (n+3) - U g q ^ (n+3) * U g q)
      linarith only [hp])
  simp only [Pi.sub_apply] at hi
  rw [integral_add' (h₁.1.add h₂.1) h₃.1, integral_add' h₁.1 h₂.1,
    integral_const_mul,integral_sub (h.1.const_mul m) h₀.1,integral_const_mul,
    h₁.2,h₂.2,h₃.2,h₀.2,h.2] at hi
  rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+3 = n+4 by ring,
    show (n:ℝ)+1+1 = n+2 by ring] at hi
  linarith only [hi]

end Six

private theorem propagate {b c d D r s u : ℝ} (hb : 0 < b) (hc : 0 < c) (hu : u < 1)
    (hs : r = (1-u)*s) (hr : b*(1-r*D) ≤ c)
    (h : c^2 ≤ b * (d + u*(c-d))) : c*(1-s*D) ≤ d := by
  apply le_of_mul_le_mul_left _ (mul_pos hb (sub_pos.mpr hu))
  rw [hs] at hr
  linarith only [h,mul_le_mul_of_nonneg_right hr hc.le]

private theorem inverse_bounds {C : ℕ → ℝ} {D m : ℝ} (hc : Compression D C)
    (hm : 0 ≤ m) (f₄ : 171/512*C 4 ≤ m*C 3) (f₅ : 184/375*C 5 ≤ m*C 4)
    (f₆ : 75/128*C 6 ≤ m*C 5) :
    75/128*(1-960/209*D) ≤ m ∧ 184/375*(1-1152/275*D) ≤ m ∧
    171/512*(1-18/5*D) ≤ m := by
  by_cases hd : D < 5/18
  case neg => exact ⟨by linarith only [hm,hd],by linarith only [hm,hd],by linarith only [hm,hd]⟩
  have h1 : 0 < C 1 := by rw [hc.one]; norm_num
  have h2 : 0 < C 2 := by rw [hc.two]; linarith only [hd]
  have r2 : C 1*(1-1*D) ≤ C 2 := by rw [hc.one,hc.two]; simp
  have r3 : C 2*(1-8/3*D) ≤ C 3 :=
    propagate h1 h2 (by norm_num) (by norm_num) r2 (hc.step 2 le_rfl (by decide))
  have h3 : 0 < C 3 := lt_of_lt_of_le (mul_pos h2 (by linarith only [hd])) r3
  have r4 : C 3*(1-18/5*D) ≤ C 4 :=
    propagate h2 h3 (by norm_num) (by norm_num) r3 (hc.step 3 (by decide) (by decide))
  have h4 : 0 < C 4 := lt_of_lt_of_le (mul_pos h3 (by linarith only [hd])) r4
  have r5 : C 4*(1-1152/275*D) ≤ C 5 :=
    propagate h3 h4 (by norm_num) (by norm_num) r4 (hc.step 4 (by decide) (by decide))
  refine ⟨?_,le_of_mul_le_mul_right (by linarith only [r5,f₅]) h4,
    le_of_mul_le_mul_right (by linarith only [r4,f₄]) h3⟩
  by_cases he : D < 275/1152
  case neg => linarith only [hm,he]
  have h5 : 0 < C 5 := lt_of_lt_of_le (mul_pos h4 (by linarith only [he])) r5
  have r6 : C 5*(1-960/209*D) ≤ C 6 :=
    propagate h4 h5 (by norm_num) (by norm_num) r5 (hc.step 5 (by decide) le_rfl)
  exact le_of_mul_le_mul_right (by linarith only [r6,f₆]) h5

/-- Bounds at four, five and six copies hold for the same maximizing Gaussian.
They require no a priori lower bound on the planar fourth moment. -/
theorem planar_inverse {g : PlaneH} (hg : ‖g‖ = 1) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ below g (overlap g G) ∧
      75/128*(1-960/209*(1-4*(∫ z, ‖planeRep g z‖^4))) ≤ ‖⟪g,G⟫_ℂ‖^2 ∧
      184/375*(1-1152/275*(1-4*(∫ z, ‖planeRep g z‖^4))) ≤ ‖⟪g,G⟫_ℂ‖^2 ∧
      171/512*(1-18/5*(1-4*(∫ z, ‖planeRep g z‖^4))) ≤ ‖⟪g,G⟫_ℂ‖^2 := by
  obtain ⟨a,G,hG,hm⟩ := attained g hg
  refine ⟨a,G,hG,hm,?_⟩
  have he : 1 - 4*(∫ z, ‖planeRep g z‖^4) = D g := by
    rw [deficit hg,(plane_projection.free_moment g).2]
    ring
  rw [he]
  apply inverse_bounds (m := overlap g G) (Six.compression Six.limits hg) (sq_nonneg _)
  · have h := Six.frame_inequality hm 0
    norm_num at h
    linarith only [h]
  · have h := Six.frame_inequality hm 1
    norm_num at h
    linarith only [h]
  · have h := Six.frame_inequality hm 2
    norm_num at h
    linarith only [h]

end Strichartz.Free.Stability
