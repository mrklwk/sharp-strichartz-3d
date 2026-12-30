module

public import Strichartz.TripleTest
import all Strichartz.TripleTest
public import Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import all Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Euler moments from the normalized spacetime pairing

The same intermediate integral is a squared norm in the first test and
a pairing in the second. Integrability of that pairing follows from the
mass and the quadratic moment of the line density.
-/
open MeasureTheory Real
namespace Strichartz
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem pair_product {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ia : Integrable (fun x => a x ^ 2) μ) (ib : Integrable (fun x => b x ^ 2) μ) :
    Integrable (fun x => a x * b x) μ :=
  ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ia).integrable_mul
    ((memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr ib)

private theorem pair_point {f g : ℂ} {G W : ℝ} (h : ‖g‖ ≤ √G*√W) :
    ‖f‖^(4/3:ℝ)*(star f*g).re ≤ (‖f‖*√G)*(‖f‖^(4/3:ℝ)*√W) := by
  have he := Complex.re_le_norm (star f*g)
  rw [norm_mul,norm_star] at he
  calc
    _ ≤ ‖f‖^(4/3:ℝ)*(‖f‖*(√G*√W)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left h (norm_nonneg f)))
        (by positivity)
    _ = _ := by ring

private theorem pairing_nonnegative {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < C)
    (h : PairingBounds μ A B C) : C^2 ≤ A*B := by
  rcases ha.eq_or_lt with he|hp
  · subst A
    obtain ⟨f,g,hf,hg,hi,h₁,h₂,h₃⟩ := h
    have h' : PairingBounds μ (C^2/(B+1)) B C :=
      ⟨f,g,hf,hg,hi,h₁.trans (by positivity),h₂,h₃⟩
    have hl := h'.sq_le (by positivity) hc.le
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < B + 1)] at hl
    linarith only [hl, sq_pos_of_pos hc]
  · exact h.sq_le hp hc.le

/-- The two input masses are kept independent. -/
theorem smooth_pairing_le {f g : Ω → ℂ} {G W : Ω → ℝ} {C S T L : ℝ}
    (hc : 0 < C) (hs : 0 < S) (ht : 0 ≤ T)
    (hf : Measurable f) (hG : Measurable G) (hW : Measurable W)
    (hG₀ : ∀ x, 0 ≤ G x) (hW₀ : ∀ x, 0 ≤ W x)
    (hpoint : ∀ᵐ x ∂μ, ‖g x‖ ≤ √(G x)*√(W x))
    (iC : Integrable (fun x => ‖f x‖^(10/3:ℝ)) μ)
    (eC : (∫ x, ‖f x‖^(10/3:ℝ) ∂μ) = C)
    (iG : Integrable (fun x => ‖f x‖^2 * G x) μ)
    (eG : (∫ x, ‖f x‖^2 * G x ∂μ) ≤ T/(2*π))
    (iW : Integrable (fun x => ‖f x‖^2 * W x^2) μ)
    (eW : (∫ x, ‖f x‖^2 * W x^2 ∂μ) ≤ L/(π*√3))
    (iE : Integrable (fun x => ‖f x‖^(4/3:ℝ) * (star (f x) * g x).re) μ)
    (eE : (∫ x, ‖f x‖^(4/3:ℝ) * (star (f x) * g x).re ∂μ) = C*S) :
    4*√3*(π*C)^3*S^4 ≤ L*T^2
    := by
  let a := fun x => ‖f x‖ * √(G x)
  let b := fun x => ‖f x‖^(4/3:ℝ) * √(W x)
  let p := fun x => ‖f x‖^(5/3:ℝ)
  let q := fun x => ‖f x‖ * W x
  have ea : (fun x => a x ^ 2) = fun x => ‖f x‖^2 * G x := by
    funext x
    unfold a
    rw [mul_pow,sq_sqrt (hG₀ x)]
  have ep : (fun x => p x ^ 2) = fun x => ‖f x‖^(10/3:ℝ) := by
    funext x
    unfold p
    rw [← Real.rpow_mul_natCast (norm_nonneg (f x))]
    norm_num
  have eq : (fun x => q x ^ 2) = fun x => ‖f x‖^2 * W x^2 := by
    funext x
    unfold q
    rw [mul_pow]
  have eb : (fun x => b x ^ 2) = fun x => p x * q x := by
    funext x
    unfold b p q
    rw [mul_pow,sq_sqrt (hW₀ x),← Real.rpow_mul_natCast (norm_nonneg (f x)),← mul_assoc,
      ← Real.rpow_add_one' (norm_nonneg (f x)) (by norm_num : (5/3:ℝ)+1 ≠ 0)]
    norm_num
  rw [← ea] at iG eG
  rw [← ep] at iC eC
  rw [← eq] at iW eW
  have ipq := pair_product (a := p) (b := q) (hf.norm.pow_const _) (hf.norm.mul hW) iC iW
  have ib : Integrable (fun x => b x^2) μ := eb.symm ▸ ipq
  have iab := pair_product (a := a) (b := b) (hf.norm.mul hG.sqrt)
    ((hf.norm.pow_const _).mul hW.sqrt) iG ib
  have h := integral_mono_ae iE iab (hpoint.mono fun _ hx => pair_point hx)
  rw [eE] at h
  let B := ∫ x, b x^2 ∂μ
  have hb : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
  have h₁ : PairingBounds μ (T/(2*π)) B (C*S) := ⟨a,b,iG,ib,iab,eG,le_rfl,h⟩
  have h₂ : PairingBounds μ C (L/(π*√3)) B := ⟨p,q,iC,iW,ipq,eC.le,eW,by unfold B; rw [eb]⟩
  have h₃ := pairing_nonnegative (by positivity) hb (mul_pos hc hs) h₁
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*π)] at h₃
  have h₄ := h₂.sq_le hc hb
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < π*√3)] at h₄
  have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ π*√3 by positivity),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg T)]

end Strichartz
