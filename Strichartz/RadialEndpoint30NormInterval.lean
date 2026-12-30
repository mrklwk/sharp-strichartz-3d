module

public import Strichartz.RadialEndpoint30NormFormula
import all Strichartz.RadialEndpoint30NormFormula

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
open Interval RadialScalar30 RadialWitness RadialLine

namespace Interval
def sum (f : ℕ → Interval) : ℕ → Interval
  | 0 => point 0
  | n+1 => add (sum f n) (f n)

theorem sum_mem (f : ℕ → Interval) (g : ℕ → ℝ) (N : ℕ)
    (h : ∀n<N,(f n).Contains (g n)) :
    (sum f N).Contains (∑n ∈ Finset.range N,g n) := by
  induction N with
  | zero => simpa only [sum,Finset.sum_range_zero,Rat.cast_zero] using point_mem 0
  | succ n ih =>
    rw [sum,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))
def nonnegPow (a : Interval) (n : ℕ) : Interval := ⟨a.lo^n,a.hi^n⟩

theorem Contains.nonnegPow {a : Interval} {x : ℝ} (hx : a.Contains x) (ha : 0≤a.lo) (n : ℕ) :
    (nonnegPow a n).Contains (x^n) := by
  have ha' : (0:ℝ)≤a.lo := by exact_mod_cast ha
  constructor
  · simpa only [Interval.nonnegPow,Rat.cast_pow] using pow_le_pow_left₀ ha' hx.1 n
  · simpa only [Interval.nonnegPow,Rat.cast_pow] using pow_le_pow_left₀ (ha'.trans hx.1) hx.2 n
end Interval

def correctionI (v W Z : Interval) (k : ℚ) (n : ℕ) : Interval :=
  (v.pow 2).add (((((Interval.point (2*k*(-1)^n)).mul v).mul W).mul (Z.nonnegPow n)))

theorem correctionI_mem {v W Z : Interval} {a w z : ℝ}
    (ha : v.Contains a) (hw : W.Contains w) (hz : Z.Contains z) (hZ : 0≤Z.lo) (k : ℚ) (n : ℕ) :
    (correctionI v W Z k n).Contains (correction a (k:ℝ) w z n) := by
  have hh := (ha.pow 2).add ((((point_mem (2*k*(-1)^n)).mul ha).mul hw).mul (hz.nonnegPow hZ n))
  simpa only [correctionI,correction,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,
    Rat.cast_one,Rat.cast_ofNat] using hh

def remainderI (r z k U : ℚ) : Interval :=
  ((Interval.point (U^2*r^38/(361*(1-r^2)))).div (Interval.pi.pow 2)).add
    ((Interval.point (2*k*U*(r*z)^19/(19*(1-r*z)))).div Interval.pi)

theorem remainderI_mem (r z k U : ℚ) :
    (remainderI r z k U).Contains (remainder (r:ℝ) z k U) := by
  have hπ : 0<Interval.pi.lo := by norm_num [Interval.pi]
  have hπ2 : 0<(Interval.pi.pow 2).lo := by norm_num [Interval.pi,Interval.pow,Interval.point,Interval.mul]
  have hh := ((point_mem (U^2*r^38/(361*(1-r^2)))).div (pi_mem.pow 2) (Or.inl hπ2)).add
    ((point_mem (2*k*U*(r*z)^19/(19*(1-r*z)))).div pi_mem (Or.inl hπ))
  convert! hh using 1
  simp only [remainder,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_inv,div_eq_mul_inv,mul_inv_rev]
  ring

def planeV (a : ArcCertificate) (A : ℚ) (n : ℕ) : Interval :=
  (Interval.point (4*A*(1/2)^(n+2))).mul (a.read n)
def lineV (a : ArcCertificate) (A c₃ c₄ : ℚ) (n : ℕ) : Interval :=
  (Interval.point (A*(6*c₃*(2/3)^(n+2)+10*c₄*(2/5)^(n+2)))).mul (a.read n)

theorem planeV_mem (a : ArcCertificate) (ha : a.Valid) (A : ℚ) (n : Fin 17) :
    (planeV a A n).Contains
      (4*(A:ℝ)*(1/2)^(n.val+2)*(ArcBounds.arcCoefficient (RadialScalar30.angle a.x) (n+2)).re) := by
  simpa only [planeV,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    using (point_mem (4*A*(1/2)^(n.val+2))).mul (a.coefficient_mem ha n)

theorem lineV_mem (a : ArcCertificate) (ha : a.Valid) (A c₃ c₄ : ℚ) (n : Fin 17) :
    (lineV a A c₃ c₄ n).Contains
      ((A:ℝ)*(6*c₃*(2/3)^(n.val+2)+10*c₄*(2/5)^(n.val+2))*
        (ArcBounds.arcCoefficient (RadialScalar30.angle a.x) (n+2)).re) := by
  simpa only [lineV,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
    using (point_mem (A*(6*c₃*(2/3)^(n.val+2)+10*c₄*(2/5)^(n.val+2)))).mul
      (a.coefficient_mem ha n)

def planeFiniteI (a : ArcCertificate) (A k : ℚ) (W Z : Interval) : Interval :=
  Interval.sum (fun n => correctionI (planeV a A n) W Z k (n+2)) 17
def lineFiniteI (a : ArcCertificate) (A c₃ c₄ k : ℚ) (W Z : Interval) : Interval :=
  Interval.sum (fun n => (Interval.point (binomialQ (n+2))).mul
    (correctionI (lineV a A c₃ c₄ n) W Z k (n+2))) 17

theorem planeFiniteI_mem (a : ArcCertificate) (ha : a.Valid) (A k : ℚ)
    {W Z : Interval} {z : ℝ} (hw : W.Contains (Real.sqrt (1-z^2))) (hz : Z.Contains z) (hZ : 0≤Z.lo) :
    (planeFiniteI a A k W Z).Contains
      (∑n ∈ Finset.range 17,planeCorrection (A:ℝ) (RadialScalar30.angle a.x) k (-z) n) := by
  apply Interval.sum_mem
  intro n hn
  rw [plane_correction]
  exact correctionI_mem (planeV_mem a ha A ⟨n,hn⟩) hw hz hZ k (n+2)

theorem lineFiniteI_mem (a : ArcCertificate) (ha : a.Valid) (A c₃ c₄ k : ℚ)
    {W Z : Interval} {z : ℝ} (hw : W.Contains (Real.sqrt (Real.sqrt (1-z^2)))) (hz : Z.Contains z) (hZ : 0≤Z.lo) :
    (lineFiniteI a A c₃ c₄ k W Z).Contains
      (∑n ∈ Finset.range 17,lineCorrection (A:ℝ) c₃ c₄ (Real.pi-RadialScalar30.angle a.x) k z n) := by
  apply Interval.sum_mem
  intro n hn
  rw [line_correction]
  exact (point_mem (binomialQ (n+2))).mul
    (correctionI_mem (lineV_mem a ha A c₃ c₄ ⟨n,hn⟩) hw hz hZ k (n+2))

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
