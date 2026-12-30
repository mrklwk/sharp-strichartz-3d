module

public import Strichartz.RadialEndpoint30ArcCert
import all Strichartz.RadialEndpoint30ArcCert
public import Strichartz.RadialAssembly30Complement
import all Strichartz.RadialAssembly30Complement

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Signed finite formulas and monotone endpoint bounds used to certify
the radial norms uniformly across each width interval. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
open RadialScalar30 RadialWitness RadialLine

def correction (v k W z : ℝ) (n : ℕ) : ℝ :=
  v^2+2*k*(-1)^n*v*W*z^n
def binomialQ (n : ℕ) : ℚ := (Nat.choose (2*n) n:ℚ)/4^n

theorem factor_sq (n : ℕ) : RadialLine.factor n^2=(binomialQ n:ℝ) := by
  rw [factor_binomial,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  simp only [binomialQ,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  rw [←pow_mul,mul_comm n 2,pow_mul]
  norm_num

theorem plane_correction (A φ k z : ℝ) (n : ℕ) :
    planeCorrection A φ k (-z) n=
      correction (4*A*(1/2)^(n+2)*(ArcBounds.arcCoefficient φ (n+2)).re)
        k (√(1-z^2)) z (n+2) := by
  simp only [planeCorrection,planeTailCoeff,planeTestCoeff,neg_sq,correction]
  rw [show (-z)^(n+2)=(-1:ℝ)^(n+2)*z^(n+2) by rw [neg_pow]]
  ring

theorem line_correction (A c₃ c₄ φ k z : ℝ) (n : ℕ) :
    lineCorrection A c₃ c₄ (π-φ) k z n=
      (binomialQ (n+2):ℝ)*correction
        (A*(6*c₃*(2/3)^(n+2)+10*c₄*(2/5)^(n+2))*(ArcBounds.arcCoefficient φ (n+2)).re)
        k (√(√(1-z^2))) z (n+2) := by
  rw [lineCorrection,lineTailCoeff_complement_sq,factor_sq]
  have hsign : ((-1:ℝ)^(n+2))^2=1 := by rw [←pow_mul,mul_comm (n+2) 2,pow_mul]; norm_num
  dsimp only [correction]
  linear_combination (binomialQ (n+2):ℝ)*(k*√(√(1-z^2))*z^(n+2))^2*hsign

theorem pure_line_mono {z h : ℝ} (hz : 0≤z) (hzh : z≤h) (hh : h≤1) :
    1-√(1-z^2)*(1+z^2/2)≤1-√(1-h^2)*(1+h^2/2) := by
  have hh0 := hz.trans hzh
  have hz1 := hzh.trans hh
  have hzsq : 0≤1-z^2 := by nlinarith
  have hhsq : 0≤1-h^2 := by nlinarith
  have hzroot := sq_sqrt hzsq
  have hhroot := sq_sqrt hhsq
  have hp4 := pow_le_pow_left₀ hz hzh 4
  have hp6 := pow_le_pow_left₀ hz hzh 6
  have hez : (√(1-z^2)*(1+z^2/2))^2=1-3/4*z^4-1/4*z^6 := by
    rw [mul_pow,hzroot]; ring
  have heh : (√(1-h^2)*(1+h^2/2))^2=1-3/4*h^4-1/4*h^6 := by
    rw [mul_pow,hhroot]; ring
  have hs : √(1-h^2)*(1+h^2/2)≤√(1-z^2)*(1+z^2/2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [hez,heh]
    linarith
  linarith

theorem remainder_mono {r z h k U : ℝ} (hr : 0≤r) (hr1 : r<1)
    (hz : 0≤z) (hzh : z≤h) (hh : h≤1) (hk : 0≤k) (hU : 0≤U) :
    remainder r z k U≤remainder r h k U := by
  have hh0 := hz.trans hzh
  have hrh : r*h<1 := (mul_le_of_le_one_right hr hh).trans_lt hr1
  have hrz : r*z≤r*h := mul_le_mul_of_nonneg_left hzh hr
  have hpos : 0<1-r*h := sub_pos.mpr hrh
  have hden : 0<19*π*(1-r*h) := by positivity
  have hd : 19*π*(1-r*h)≤19*π*(1-r*z) := by nlinarith [pi_pos]
  have hn : 2*k*U*(r*z)^19≤2*k*U*(r*h)^19 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr hz) hrz 19) (by positivity)
  unfold remainder
  exact add_le_add le_rfl (div_le_div₀ (by positivity) hn hden hd)

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
