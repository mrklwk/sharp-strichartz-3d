module

public import Strichartz.RadialLineCoefficients
import all Strichartz.RadialLineCoefficients
public import Strichartz.RadialLineNorm
import all Strichartz.RadialLineNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual line Gaussian is the convergent series of signed even
Hermite modes, with the exact central-binomial coefficients. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis

/-- Radial sign convention, agreeing with the planar Cayley disk. -/
def mode {a : ℂ} (ha : 0<a.re) (n : ℕ) : LineH := (-1:ℂ)^n • h ha (2*n)

theorem mode_orthonormal {a : ℂ} (ha : 0<a.re) : Orthonormal ℂ (mode ha) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [mode,mode,inner_smul_left,inner_smul_right]
  rw [orthonormal_iff_ite.mp (h ha).orthonormal]
  by_cases he : n=m
  · subst m
    simp only [ite_true,map_pow,map_neg,map_one]
    rw [←mul_assoc,mul_one,←mul_pow]
    norm_num
  · have hne : 2*n≠2*m := by omega
    simp [he,hne]

theorem disk_mode_coeff {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (n : ℕ) :
    ⟪mode ha n,disk ha hz⟫_ℂ=(factor n:ℂ)*z^n := by
  rw [mode,inner_smul_left,disk_coeff_even,map_pow,map_neg,map_one,neg_pow]
  have hs : (-1:ℂ)^n*(-1:ℂ)^n=1 := by rw [←mul_pow]; norm_num
  calc
    _ = (factor n:ℂ)*((-1:ℂ)^n*(-1:ℂ)^n)*z^n := by ring
    _ = _ := by rw [hs,mul_one]

/-- The convergent Hilbert-space expansion of the physical squeezed Gaussian. -/
theorem disk_hasSum {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => ((factor n:ℂ)*z^n) • mode ha n) (disk ha hz) := by
  let f : ℕ → LineH := fun i => ⟪h ha i,disk ha hz⟫_ℂ • h ha i
  have hf : HasSum f (disk ha hz) := by
    simpa only [f,HilbertBasis.repr_apply_apply] using (h ha).hasSum_repr (disk ha hz)
  have hinj : Function.Injective (fun n : ℕ => 2*n) := by intro n m he; dsimp at he; omega
  have ho : ∀ k ∉ range (fun n : ℕ => 2*n), f k=0 := by
    intro k hk
    obtain he | he := Nat.even_or_odd k
    · obtain ⟨n,hn⟩ := he
      exact (hk ⟨n,by dsimp; omega⟩).elim
    · obtain ⟨n,rfl⟩ := he.exists_bit1
      simp only [f,disk_coeff_odd,zero_smul]
  have hs := (hinj.hasSum_iff ho).mpr hf
  refine hs.congr_fun fun n => ?_
  symm
  change ⟪h ha (2*n),disk ha hz⟫_ℂ • h ha (2*n) = _
  rw [disk_coeff_even,mode,smul_smul]
  congr 1
  rw [neg_pow]
  ring

/-- Every physical line overlap is the convergent scalar generating series. -/
theorem disk_overlap_hasSum (g : LineH) {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => ⟪g,mode ha n⟫_ℂ*(factor n:ℂ)*z^n)
      ⟪g,disk ha hz⟫_ℂ := by
  have hs := (disk_hasSum ha hz).mapL (innerSL ℂ g)
  simp only [innerSL_apply_apply,inner_smul_right] at hs
  convert hs using 1
  ext n
  ring

/-- The exact central-binomial series follows from the physical Gaussian norm. -/
theorem factor_sq_hasSum {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => (factor n)^2*‖z‖^(2*n)) (√(1-‖z‖^2))⁻¹ := by
  have ha : 0<(1:ℂ).re := by norm_num
  have hs := Strichartz.Space.orthogonal_energy (mode_orthonormal ha) (disk_hasSum ha hz)
  rw [disk_norm_sq] at hs
  convert hs using 1
  ext n
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (factor_nonneg n),norm_pow]
  rw [←pow_mul,mul_comm n 2]

end Strichartz.Free.Stability.SixProbe.RadialLine
