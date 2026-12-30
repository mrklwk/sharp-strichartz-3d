module

public import Strichartz.SharpGaussDetect
import all Strichartz.SharpGaussDetect
public import Strichartz.SharpGaussHeights
import all Strichartz.SharpGaussHeights

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Bounds on Gaussian parameters from the two heights -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss

private theorem control {δ D M x y z : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) (hD : D ≤ δ*M)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z)
    (h : δ ≤ D * (x/y)^3 * exp (-(z/y))) :
    y ≤ M*x ∧ (x/y ≤ M → z ≤ M*M^3*y) := by
  have hp : 0 < M := by linarith
  have ht := mul_le_mul_of_nonneg_right h (Real.exp_pos (z/y)).le
  rw [mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one] at ht
  have he : exp (z/y) ≤ M*(x/y)^3 := by
    apply le_of_mul_le_mul_left _ hδ
    rw [← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have hh := (Real.add_one_le_exp (z/y)).trans he
  constructor
  · by_cases hu : x/y ≤ 1
    · have hk : (x/y)^3 ≤ x/y := by
        simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ x/y) hu (by decide : 1 ≤ 3)
      have hs : 1 ≤ M*(x/y) := by
        linarith only [hh,div_nonneg hz hy.le,mul_le_mul_of_nonneg_left hk hp.le]
      rw [← mul_div_assoc,le_div_iff₀ hy,one_mul] at hs
      exact hs
    have hh' := (lt_div_iff₀ hy).mp (lt_of_not_ge hu)
    nlinarith only [hh',hM,hx]
  · intro hr
    apply (div_le_iff₀ hy).mp
    exact (le_trans (by linarith only [hh] : z/y ≤ M*(x/y)^3)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3) hp.le))

private theorem sizes {M a b : ℝ} (hM : 1 ≤ M) (ha : 0 < a)
    (h : 1+4*b^2 ≤ M*a^2) (h' : a^2 ≤ M) :
    1/M ≤ a ∧ a ≤ M ∧ |b| ≤ M ∧ 1+4*b^2 ≤ M^2 ∧
    a^2/(1+4*b^2) ≤ M ∧ 1/a^2 ≤ M := by
  have hm : 0 < M := by linarith
  have hu : 1+4*b^2 ≤ M^2 := h.trans (by nlinarith only [mul_le_mul_of_nonneg_left h' hm.le])
  refine ⟨?_,by nlinarith,by rw [abs_le]; constructor <;> nlinarith,hu,?_,?_⟩
  · apply (div_le_iff₀ hm).mpr
    by_cases he : 1 ≤ a
    · nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) hm.le]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hm.le (sq_nonneg b)]
  · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem boxes (f : H) {η : ℝ} (hη : 0 < η) :
    ∃ M P Q : ℝ, 0 < M ∧ ∀ (a b : ℝ) (p q : R3) (c : ℂ) (ha : 0 < a), ‖c‖ = 1 →
      η ≤ ‖⟪f,wave ha b p q c⟫_ℂ‖ →
      1/M ≤ a ∧ a ≤ M ∧ |b| ≤ M ∧ ‖p‖ ≤ P ∧ ‖q‖ ≤ Q := by
  obtain ⟨R,δ,hR,hδ,hr⟩ := detect f hη
  obtain ⟨S,ε,hS,hε,hs⟩ := detect (fourier f) hη
  let D := (π^(-3/4:ℝ))^4
  let E := ‖factor‖^4
  let M := max 1 (max (D/δ) (E/ε))
  have hM : 1 ≤ M := le_max_left _ _
  have hm : 0 < M := one_pos.trans_le hM
  have hD : D ≤ δ*M := by
    rw [mul_comm,← div_le_iff₀ hδ]
    exact le_max_of_le_right (le_max_left _ _)
  have hE : E ≤ ε*M := by
    rw [mul_comm,← div_le_iff₀ hε]
    exact le_max_of_le_right (le_max_right _ _)
  refine ⟨M,√(M*M^3*M/(8*π^2))+S,√(M*M^3*M^2/2)+M*R,hm,?_⟩
  intro a b p q c ha hc hi
  have hunit := (wave_gaussian ha b p q hc).unit
  obtain ⟨x,hx,hx'⟩ := hr _ hunit hi _ (height ha b p q hc)
  obtain ⟨y,hy,hy'⟩ := hs (fourier (wave ha b p q c))
    ((fourier.norm_map _).trans hunit) (by rw [fourier.inner_map_map]; exact hi)
    _ (freq_height ha b p q hc)
  have hu := control hδ hM hD (by positivity) (by positivity) (by positivity) hx'
  have hv := control hε hM hE (by positivity) (by positivity) (by positivity) hy'
  have haa : a^2 ≤ M := by simpa using hv.1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := sizes hM ha hu.1 haa
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · have he := (hv.2 h₆).trans (mul_le_mul_of_nonneg_left haa (by positivity))
    have hl : ‖y-p‖ ≤ √(M*M^3*M/(8*π^2)) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact he
    calc
      ‖p‖ = ‖y-(y-p)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hy hl).trans_eq (add_comm _ _))
  · have he := (hu.2 h₅).trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    have hl : ‖a • x+q‖ ≤ √(M*M^3*M^2/2) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact he
    have hn : ‖a • x‖ ≤ M*R := by
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      exact mul_le_mul h₂ hx (norm_nonneg _) hm.le
    calc
      ‖q‖ = ‖(a • x+q)-a • x‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hl hn)

end Strichartz.Free.Gauss
