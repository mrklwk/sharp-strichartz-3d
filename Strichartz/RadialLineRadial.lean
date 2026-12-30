module

public import Strichartz.RadialLineProfile
import all Strichartz.RadialLineProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual physical line arc and Gaussian test construct the existing
pre-Cauchy `Radial` predicate in explicit pure-Gaussian coordinates. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe Stability.SixProbe.RadialLine ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

set_option maxHeartbeats 850000 in
/-- Exact line radial witness; its error norm is the convergent, physical
Hermite coefficient norm, not an assumed or numerically checked bound. -/
theorem physical_line_radial {r φ z k β : ℝ} {c : TwoArcs.Data}
    (hr : 0<r) (hp : d.BestLine (r:ℂ) (Gauss.Line.Fock.unitPacket (a:=(r:ℂ)) hr 0))
    (hφ : 0≤φ) (hφ1 : φ<π) (hz : |z|<1) (hk : 0≤k) (hβ : 0<β)
    (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) :
    let A := TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)
    let hA : 0≤A := by
      have hi : c.q₁⁻¹≤c.q₀⁻¹ := inv_anti₀ hq₀ hq
      have hh : c.q₁⁻¹^2≤c.q₀⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr (hq₀.trans_le hq).le) hi 2
      exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hh)
    Radial (lineProfile A c.c₃ c.c₄ φ k z β hA hc₃ hc₄ hφ1.le hk hβ)
      (d.miss (Gauss.Line.Fock.unitPacket (a:=(r:ℂ)) hr 0))
      (-A*(5*c.c₃+9*c.c₄)*(1-φ/π)) (d.arcLine c (RadialWitness.physicalArc r φ))
      (d.lineHit (normalized (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1))) k := by
  intro A hA
  let p := Gauss.Line.Fock.unitPacket (a:=(r:ℂ)) hr 0
  let B := A*(6*c.c₃+10*c.c₄)*(1-φ/π)+k*√(√(1-z^2))
  let T := A*(6*c.c₃*(⟪d.v o₁,p⟫_ℂ-arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/3) φ).re+
    10*c.c₄*(⟪d.v o₁,p⟫_ℂ-arcDisk (a:=(r:ℂ)) (d.v o₁) hr (2/5) φ).re)+
    k*√(√(1-z^2))*(⟪d.v o₁,disk (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1)⟫_ℂ).re
  let U := ∑' n : ℕ,lineTailCoeff A c.c₃ c.c₄ φ k z n^2
  obtain ⟨W,hW,hW0,hW1⟩ := d.lineRadialCoeff_real_tail (a:=(r:ℂ)) hr hp
  have hs : HasSum (fun n : ℕ => lineTestCoeff A c.c₃ c.c₄ φ k z n*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr n).re) T :=
    lineTestCoeff_hasSum (a:=(r:ℂ)) (d.v o₁) hr hφ hz A c.c₃ c.c₄ k
  have hzero : (d.lineRadialCoeff (a:=(r:ℂ)) hr 0).re=d.lineHit p := by
    rw [d.lineRadialCoeff_zero (a:=(r:ℂ)) hr hp,Complex.ofReal_re]
  have hone : (d.lineRadialCoeff (a:=(r:ℂ)) hr 1).re=0 := by
    rw [d.lineRadialCoeff_one (a:=(r:ℂ)) hr hp,Complex.zero_re]
  have ht : HasSum (fun n : ℕ => lineTailCoeff A c.c₃ c.c₄ φ k z n*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr (n+2)).re) (T-B*d.lineHit p) := by
    change HasSum (fun n : ℕ => lineTestCoeff A c.c₃ c.c₄ φ k z (n+2)*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr (n+2)).re) (T-B*d.lineHit p)
    rw [hasSum_nat_add_iff (f:=fun n => lineTestCoeff A c.c₃ c.c₄ φ k z n*
      (d.lineRadialCoeff (a:=(r:ℂ)) hr n).re) 2]
    convert hs using 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hzero,hone,mul_zero,add_zero,
      lineTestCoeff_zero]
    dsimp only [B]
    ring
  have hf := RadialWitness.real_square_summable (lineTailCoeff_summable A c.c₃ c.c₄ φ k hz)
  refine ⟨lineTailCoeff A c.c₃ c.c₄ φ k z,fun n => (d.lineRadialCoeff (a:=(r:ℂ)) hr (n+2)).re,
    U,W,T-B*d.lineHit p,B,hf.hasSum,hW,ht,?_,hW1,le_rfl,?_⟩
  · exact le_of_eq (Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg (lineTailCoeff A c.c₃ c.c₄ φ k z n))).symm
  have hpnonneg : 0≤d.lineHit p := norm_nonneg _
  rw [miss,show 1-(1-d.lineHit p^2)=d.lineHit p^2 by ring,Real.sqrt_sq hpnonneg]
  have harc := d.arcLine_radial hr hφ hφ1 hc₃ hc₄ hq₀ hq
  have htest : √(√(1-z^2))*(⟪d.v o₁,disk (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1)⟫_ℂ).re≤
      d.lineHit (normalized (a:=(r:ℂ)) hr (by simpa using hz : ‖(z:ℂ)‖<1)) := by
    have hh := overlap_real_lower (a:=(r:ℂ)) (d.v o₁) hr (by simpa using hz : ‖(z:ℂ)‖<1)
    simpa only [lineHit,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh
  have hk' := mul_le_mul_of_nonneg_left htest hk
  dsimp only [T,B,p]
  dsimp only [A] at harc ⊢
  convert add_le_add harc hk' using 1 <;> ring

end Strichartz.Free.Decomposition
