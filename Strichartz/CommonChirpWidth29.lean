module

public import Strichartz.OscFlowDefs
import all Strichartz.OscFlowDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A common real chirp and a common real free time make two complex
Gaussian widths positive real. This is only width algebra: no covariance
statement for arbitrary L² functions is asserted here. -/
noncomputable section
open Real
namespace Strichartz.Free.Gauss.CommonChirp
open Line.Fock.Basis

def shiftedWidth (a : ℂ) (κ : ℝ) : ℂ := a-Complex.I*(κ:ℂ)
def evolvedWidth (a : ℂ) (κ τ : ℝ) : ℂ := shiftedWidth a κ/denom (shiftedWidth a κ) τ

@[simp] theorem shifted_re (a : ℂ) (κ : ℝ) : (shiftedWidth a κ).re=a.re := by
  simp [shiftedWidth]

@[simp] theorem shifted_im (a : ℂ) (κ : ℝ) : (shiftedWidth a κ).im=a.im-κ := by
  simp [shiftedWidth]

theorem evolved_formula (a : ℂ) (κ τ : ℝ) :
    evolvedWidth a κ τ=(a-Complex.I*(κ:ℂ))/(1+2*Complex.I*(τ:ℂ)*(a-Complex.I*(κ:ℂ))) := rfl

theorem evolved_re_pos {a : ℂ} (ha : 0<a.re) (κ τ : ℝ) : 0<(evolvedWidth a κ τ).re :=
  Line.Fock.Basis.width_pos (a:=shiftedWidth a κ) (by simpa only [shifted_re] using ha) τ

theorem evolved_denominator_ne {a : ℂ} (ha : 0<a.re) (κ τ : ℝ) :
    1+2*Complex.I*(τ:ℂ)*(a-Complex.I*(κ:ℂ))≠0 := by
  change denom (shiftedWidth a κ) τ≠0
  exact Line.Fock.Basis.denom_ne (a := shiftedWidth a κ)
    (by simpa only [shifted_re] using ha) τ

theorem imaginary_zero_of_scalar (w : ℂ) (τ : ℝ)
    (h : w.im-2*τ*(w.re^2+w.im^2)=0) : (w/denom w τ).im=0 := by
  rw [Complex.div_im,denom_re,denom_im,←sub_div]
  have he : w.im*(1-2*τ*w.im)-w.re*(2*τ*w.re)=0 := by nlinarith only [h]
  rw [he,zero_div]

/-- The discriminant is nonnegative for every real width pair. -/
theorem common_quadratic_root (x u δ : ℝ) :
    ∃ A : ℝ,δ*A^2+(u^2-x^2+δ^2)*A-δ*x^2=0 := by
  by_cases hδ : δ=0
  · exact ⟨0,by simp [hδ]⟩
  · let Q := u^2-x^2+δ^2
    let D := Q^2+4*δ^2*x^2
    have hD : 0≤D := by dsimp only [D]; positivity
    have hs : (√D)^2=D := sq_sqrt hD
    refine ⟨(-Q+√D)/(2*δ),?_⟩
    change δ*((-Q+√D)/(2*δ))^2+Q*((-Q+√D)/(2*δ))-δ*x^2=0
    field_simp [hδ]
    dsimp only [D] at hs
    nlinarith only [hs]

/-- The same chirp and time work for both positive-real-part widths. -/
theorem common_real_widths {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    ∃ κ τ : ℝ,(evolvedWidth a κ τ).im=0 ∧ (evolvedWidth b κ τ).im=0 ∧
      0<(evolvedWidth a κ τ).re ∧ 0<(evolvedWidth b κ τ).re := by
  let δ := b.im-a.im
  obtain ⟨A,hA⟩ := common_quadratic_root a.re b.re δ
  let κ := a.im-A
  let τ := A/(2*(a.re^2+A^2))
  have hD : a.re^2+A^2≠0 := by nlinarith only [sq_pos_of_pos ha,sq_nonneg A]
  have hfirst : A-2*τ*(a.re^2+A^2)=0 := by
    dsimp only [τ]
    field_simp
    ring
  have hsecond : (A+δ)-2*τ*(b.re^2+(A+δ)^2)=0 := by
    dsimp only [τ]
    field_simp
    nlinarith only [hA]
  have hia : (shiftedWidth a κ).im=A := by rw [shifted_im]; dsimp only [κ]; ring
  have hib : (shiftedWidth b κ).im=A+δ := by
    rw [shifted_im]
    dsimp only [κ,δ]
    ring
  refine ⟨κ,τ,?_,?_,evolved_re_pos ha κ τ,evolved_re_pos hb κ τ⟩
  · exact imaginary_zero_of_scalar (shiftedWidth a κ) τ
      (by simpa only [shifted_re,hia] using hfirst)
  · exact imaginary_zero_of_scalar (shiftedWidth b κ) τ
      (by simpa only [shifted_re,hib] using hsecond)

/-- Explicitly positive real outputs, with both denominator conditions. -/
theorem common_positive_real_widths {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    ∃ κ τ r s : ℝ,0<r ∧ 0<s ∧
      (a-Complex.I*(κ:ℂ))/(1+2*Complex.I*(τ:ℂ)*(a-Complex.I*(κ:ℂ)))=(r:ℂ) ∧
      (b-Complex.I*(κ:ℂ))/(1+2*Complex.I*(τ:ℂ)*(b-Complex.I*(κ:ℂ)))=(s:ℂ) ∧
      1+2*Complex.I*(τ:ℂ)*(a-Complex.I*(κ:ℂ))≠0 ∧
      1+2*Complex.I*(τ:ℂ)*(b-Complex.I*(κ:ℂ))≠0 := by
  obtain ⟨κ,τ,hia,hib,hra,hrb⟩ := common_real_widths ha hb
  refine ⟨κ,τ,(evolvedWidth a κ τ).re,(evolvedWidth b κ τ).re,hra,hrb,?_,?_,
    evolved_denominator_ne ha κ τ,evolved_denominator_ne hb κ τ⟩
  · change evolvedWidth a κ τ=↑(evolvedWidth a κ τ).re
    exact Complex.ext (by simp) (by simpa using hia)
  · change evolvedWidth b κ τ=↑(evolvedWidth b κ τ).re
    exact Complex.ext (by simp) (by simpa using hib)

end Strichartz.Free.Gauss.CommonChirp
