module

public import Strichartz.RadialEndpoint30NormInterval
import all Strichartz.RadialEndpoint30NormInterval
public import Strichartz.RadialEndpoint30Roots
import all Strichartz.RadialEndpoint30Roots

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
open Interval RadialScalar30

def planeBound (a : ArcCertificate) (A k : ℚ) (b : RootBox) : Interval :=
  ((Interval.point (k^2*b.z.hi^4)).add (planeFiniteI a A k b.root b.z)).add
    (remainderI (1/2) b.z.hi k (4*A))

def linePureI (k : ℚ) (b : RootBox) : Interval :=
  (Interval.point (k^2)).mul ((Interval.point 1).sub
    (b.edge.mul (Interval.point (1+b.z.hi^2/2))))

def lineBound (a : ArcCertificate) (A c₃ c₄ k : ℚ) (b : RootBox) : Interval :=
  ((linePureI k b).add (lineFiniteI a A c₃ c₄ k b.fourth b.z)).add
    (remainderI (2/3) b.z.hi k (A*(6*c₃+10*c₄)))

theorem linePureI_mem (k : ℚ) (b : RootBox) (hb : b.Valid) :
    (linePureI k b).Contains
      ((k:ℝ)^2*(1-Real.sqrt (1-(b.z.hi:ℝ)^2)*(1+(b.z.hi:ℝ)^2/2))) := by
  have hh := (point_mem (k^2)).mul ((point_mem 1).sub
    ((b.edge_mem hb).mul (point_mem (1+b.z.hi^2/2))))
  simpa only [linePureI,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hh

theorem planeBound_upper (a : ArcCertificate) (ha : a.Valid) (A k : ℚ) (b : RootBox)
    (hb : b.Valid) (hA : 0≤A) (hk : 0≤k) {z : ℝ} (hz : b.z.Contains z) :
    planeUpper (A:ℝ) (RadialScalar30.angle a.x) k (-z)≤(planeBound a A k b).hi := by
  have hz0 := (b.range hb hz).1
  have hz1 : (b.z.hi:ℝ)≤1 := by exact_mod_cast hb.2.2.1
  have hk' : (0:ℝ)≤k := by exact_mod_cast hk
  have hA' : (0:ℝ)≤A := by exact_mod_cast hA
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz.2 4) (sq_nonneg (k:ℝ))
  have hr := remainder_mono (r:=1/2) (k:=(k:ℝ)) (U:=4*(A:ℝ))
    (by norm_num) (by norm_num) hz0 hz.2 hz1 hk' (by positivity)
  have hh := ((point_mem (k^2*b.z.hi^4)).add
    (planeFiniteI_mem a ha A k (b.root_mem hb hz) hz hb.1)).add (remainderI_mem (1/2) b.z.hi k (4*A))
  have hh' := hh.2
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hh'
  change _≤((planeBound a A k b).hi:ℝ) at hh'
  unfold planeUpper
  rw [neg_pow,show (-1:ℝ)^4=1 by norm_num,one_mul,abs_neg,abs_of_nonneg hz0]
  linarith only [hp,hr,hh']

theorem lineBound_upper (a : ArcCertificate) (ha : a.Valid) (A c₃ c₄ k : ℚ) (b : RootBox)
    (hb : b.Valid) (hA : 0≤A) (hc₃ : 0≤c₃) (hc₄ : 0≤c₄) (hk : 0≤k)
    {z : ℝ} (hz : b.z.Contains z) :
    lineUpper (A:ℝ) c₃ c₄ (Real.pi-RadialScalar30.angle a.x) k z≤(lineBound a A c₃ c₄ k b).hi := by
  have hz0 := (b.range hb hz).1
  have hz1 : (b.z.hi:ℝ)≤1 := by exact_mod_cast hb.2.2.1
  have hk' : (0:ℝ)≤k := by exact_mod_cast hk
  have hA' : (0:ℝ)≤A := by exact_mod_cast hA
  have h₃ : (0:ℝ)≤c₃ := by exact_mod_cast hc₃
  have h₄ : (0:ℝ)≤c₄ := by exact_mod_cast hc₄
  have hp := mul_le_mul_of_nonneg_left (pure_line_mono hz0 hz.2 hz1) (sq_nonneg (k:ℝ))
  have hr := remainder_mono (r:=2/3) (k:=(k:ℝ)) (U:=(A:ℝ)*(6*c₃+10*c₄))
    (by norm_num) (by norm_num) hz0 hz.2 hz1 hk' (by positivity)
  have hh := ((linePureI_mem k b hb).add
    (lineFiniteI_mem a ha A c₃ c₄ k (b.fourth_mem hb hz) hz hb.1)).add
      (remainderI_mem (2/3) b.z.hi k (A*(6*c₃+10*c₄)))
  have hh' := hh.2
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at hh'
  change _≤((lineBound a A c₃ c₄ k b).hi:ℝ) at hh'
  unfold lineUpper
  rw [abs_of_nonneg hz0]
  linarith only [hp,hr,hh']

def massI (a : ArcCertificate) (U : ℚ) : Interval := (Interval.point U).mul a.massBound
def amplitudeI (a : ArcCertificate) (U k : ℚ) (W : Interval) : Interval :=
  (massI a U).add ((Interval.point k).mul W)

theorem massI_mem (a : ArcCertificate) (ha : a.Valid) (U : ℚ) :
    (massI a U).Contains ((U:ℝ)*RadialScalar30.angle a.x/Real.pi) := by
  simpa only [massI,mul_div_assoc] using (point_mem U).mul (a.mass_mem ha)

theorem amplitudeI_mem (a : ArcCertificate) (ha : a.Valid) (U k : ℚ)
    {W : Interval} {w : ℝ} (hw : W.Contains w) :
    (amplitudeI a U k W).Contains ((U:ℝ)*RadialScalar30.angle a.x/Real.pi+(k:ℝ)*w) :=
  (massI_mem a ha U).add ((point_mem k).mul hw)

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
