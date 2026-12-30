module

public import Strichartz.RadialLineSeries
import all Strichartz.RadialLineSeries
public import Strichartz.LineTangent
import all Strichartz.LineTangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual even Hermite coefficients at a closest, pure line Gaussian.
The first nonconstant radial mode vanishes by width stationarity. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis

theorem shifted_at_zero {a : ℂ} (ha : 0<a.re) : shifted ha 0=h ha := by
  have he : shift ha 0=gen ha := by
    funext z
    simp [shift,gen,smul_smul,div_eq_mul_inv]
  unfold shifted h
  congr 1

theorem mode_zero {a : ℂ} (ha : 0<a.re) : mode ha 0=unitPacket ha 0 := by
  simp [mode,head]

end Strichartz.Free.Stability.SixProbe.RadialLine
namespace Strichartz.Free.Decomposition
open Gauss Stability Gauss.Line.Fock Gauss.Line.Fock.Basis Stability.SixProbe.RadialLine
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} (ha : 0<a.re)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem best_pure_line_two (hp : d.BestLine a (unitPacket ha 0)) :
    ⟪d.v o₁,Basis.h ha 2⟫_ℂ=0 := by
  have hl := Basis.shifted_low ha 0
  rw [shifted_at_zero] at hl
  apply (two_modes (Basis.h ha) hl (by rw [head]; exact unit_width ha 0) (d.v o₁)
    (by rw [head]; exact d.best_line_pos hp) ?_).2
  intro b P hP
  obtain ⟨u,v,hu,hv,rfl⟩ := plane_lift hP
  simp only [overlap,lineSquare,Cube.inner_pair,norm_mul,head]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (hp.2.2 hu) (hp.2.2 hv) (norm_nonneg _) (norm_nonneg _)) 2

def lineRadialCoeff (n : ℕ) : ℂ := ⟪d.v o₁,mode ha n⟫_ℂ

theorem lineRadialCoeff_zero (hp : d.BestLine a (unitPacket ha 0)) :
    d.lineRadialCoeff ha 0=(d.lineHit (unitPacket ha 0):ℂ) := by
  rw [lineRadialCoeff,mode_zero,hp.2.1]

theorem lineRadialCoeff_one (hp : d.BestLine a (unitPacket ha 0)) :
    d.lineRadialCoeff ha 1=0 := by
  simp only [lineRadialCoeff,mode,pow_one,Nat.mul_one,inner_smul_right,d.best_pure_line_two ha hp,mul_zero]

theorem lineRadialCoeff_summable :
    Summable (fun n : ℕ => ‖d.lineRadialCoeff ha n‖^2) := by
  have hh := (mode_orthonormal ha).inner_products_summable (d.v o₁)
  simpa only [lineRadialCoeff,norm_inner_symm] using hh

theorem lineRadialCoeff_tail (hp : d.BestLine a (unitPacket ha 0)) :
    ∃ W : ℝ,HasSum (fun n : ℕ => ‖d.lineRadialCoeff ha (n+2)‖^2) W ∧
      0≤W ∧ W≤d.miss (unitPacket ha 0) := by
  have hs := d.lineRadialCoeff_summable ha
  have ht := (summable_nat_add_iff 2).mpr hs
  refine ⟨_,ht.hasSum,tsum_nonneg (fun _ => sq_nonneg _),?_⟩
  have hb := (mode_orthonormal ha).tsum_inner_products_le (d.v o₁)
  have hb' : (∑' n,‖d.lineRadialCoeff ha n‖^2)≤1 := by
    simpa only [lineRadialCoeff,norm_inner_symm,d.line.norm_eq_one,one_pow] using hb
  have he := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    d.lineRadialCoeff_zero ha hp,d.lineRadialCoeff_one ha hp,norm_zero,
    zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Complex.norm_real,
    Real.norm_of_nonneg (d.best_line_pos hp).le] at he
  unfold miss
  linarith only [he,hb']

theorem lineRadialCoeff_real_tail (hp : d.BestLine a (unitPacket ha 0)) :
    ∃ W : ℝ,HasSum (fun n : ℕ => (d.lineRadialCoeff ha (n+2)).re^2) W ∧
      0≤W ∧ W≤d.miss (unitPacket ha 0) := by
  obtain ⟨W,hW,hW0,hW1⟩ := d.lineRadialCoeff_tail ha hp
  have hb (n : ℕ) : (d.lineRadialCoeff ha (n+2)).re^2≤‖d.lineRadialCoeff ha (n+2)‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (d.lineRadialCoeff ha (n+2)).im]
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg (d.lineRadialCoeff ha (n+2)).re) hb hW.summable
  refine ⟨_,hs.hasSum,tsum_nonneg (fun _ => sq_nonneg _),?_⟩
  exact (hasSum_le hb hs.hasSum hW).trans hW1

end Strichartz.Free.Decomposition
