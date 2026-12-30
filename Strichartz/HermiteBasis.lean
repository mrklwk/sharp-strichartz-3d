module

public import Strichartz.BasisShiftLow
import all Strichartz.BasisShiftLow
public import Strichartz.OscTraceSeries
import all Strichartz.OscTraceSeries
public import Strichartz.HermiteWave
import all Strichartz.HermiteWave

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Identification of every mode in the actual line Hilbert basis.
The argument applies at arbitrary complex width and complex center. -/
noncomputable section
open MeasureTheory Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem shifted_hermite (n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    shifted ha c n x = unitPacket ha c x *
      aeval ((↑(scale a):ℂ)*↑x-(c+conj c)) (hermite n) /
        (↑(Real.sqrt (n.factorial:ℝ)):ℂ) := by
  let u : ℝ → ℂ := fun x => (↑(scale a):ℂ)*↑x-(c+conj c)
  have he := coefficient_ae (analytic (shift ha c) (shift_gram ha c) (shift_total ha c))
    (fun x => (wave_analytic (u x)).const_smul (c:=shift ha c 0 x))
    (fun t => shift_ae ha c t) n
  rw [series_coeff] at he
  have hs : (↑(Real.sqrt (n.factorial:ℝ)):ℂ)^2 = (n.factorial:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n.factorial)
  have hn : (↑(Real.sqrt (n.factorial:ℝ)):ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))))
  filter_upwards [he,Lp.coeFn_smul (↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ (shifted ha c n)]
    with x hx hy
  change ((↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ • shifted ha c n) x = _ at hx
  rw [hy,Pi.smul_apply,smul_eq_mul] at hx
  change (↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ * shifted ha c n x =
    shift ha c 0 x * (waveSeries (u x)).coeff n at hx
  rw [wave_coefficient,shift_zero] at hx
  change (↑(Real.sqrt (n.factorial:ℝ)):ℂ)⁻¹ * shifted ha c n x =
    unitPacket ha c x * (aeval (u x) (hermite n)/(n.factorial:ℂ)) at hx
  change shifted ha c n x = unitPacket ha c x * aeval (u x) (hermite n) /
    (↑(Real.sqrt (n.factorial:ℝ)):ℂ)
  rw [← hs] at hx
  field_simp at hx ⊢
  linear_combination hx

theorem shift_origin (z : ℂ) : shift ha 0 z = gen ha z := by
  simp [shift,gen,div_eq_mul_inv,smul_smul]

theorem shifted_origin : shifted ha 0 = h ha := by
  unfold shifted h
  congr 1
  exact funext (shift_origin ha)

theorem hermite_basis (n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    h ha n x = unitPacket ha 0 x * aeval ((↑(scale a):ℂ)*↑x) (hermite n) /
      (↑(Real.sqrt (n.factorial:ℝ)):ℂ) := by
  simpa only [shifted_origin,map_zero,add_zero,sub_zero] using shifted_hermite ha 0 n

end Strichartz.Free.Gauss.Line.Fock.Basis
