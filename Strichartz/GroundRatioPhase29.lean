module

public import Strichartz.GroundRatioHeight29
import all Strichartz.GroundRatioHeight29
public import Strichartz.ReplaceNearest
import all Strichartz.ReplaceNearest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Unit phases are removed consistently from both the actual Gaussian
and its residual before applying the normalized source estimate. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1400000

theorem ground_source_phase (C : ℂ) (hC : ‖C‖=1) (f g : PlaneH) :
    Free.LineScalar.groundSource (C • f) (C • g)=ᵐ[volume] Free.LineScalar.groundSource f g := by
  have hf := planeRep_smul C f
  have hg := planeRep_smul C g
  rw [Measure.volume_eq_prod] at hf hg
  filter_upwards [Measure.ae_ae_of_ae_prod hf,Measure.ae_ae_of_ae_prod hg] with t ht hu
  unfold Free.LineScalar.groundSource
  apply integral_congr_ae
  filter_upwards [ht,hu] with x hx hy
  rw [hx,hy,norm_mul,hC,one_mul]
  have hc : conj C*C=1 := by rw [Complex.conj_mul',hC]; norm_num
  have he : star (C*planeRep f (t,x))*(C*planeRep g (t,x))=
      star (planeRep f (t,x))*planeRep g (t,x) := by
    change conj (C*planeRep f (t,x))*(C*planeRep g (t,x))=_
    rw [map_mul]
    calc
      _ = (conj C*C)*(conj (planeRep f (t,x))*planeRep g (t,x)) := by ring
      _ = _ := by rw [hc,one_mul]; rfl
  rw [he]

theorem source_height_phase (C : ℂ) (hC : ‖C‖=1) (f g : PlaneH) :
    Free.LineScalar.sourceHeight (C • f) (C • g)=Free.LineScalar.sourceHeight f g := by
  unfold Free.LineScalar.sourceHeight
  congr 2
  apply integral_congr_ae
  filter_upwards [ground_source_phase C hC f g] with t ht
  rw [ht]

theorem ground_curve_phase (C : ℂ) (hC : ‖C‖=1) (P g : PlaneH) (z : ℝ) :
    groundCurve (C • P) g z=C • groundCurve P (conj C • g) z := by
  have hc : C*conj C=1 := by rw [Complex.mul_conj',hC]; norm_num
  unfold groundCurve
  rw [smul_add,smul_smul,smul_smul,smul_smul]
  congr 1
  · congr 1
    ring
  · rw [smul_smul,show (C*(√z:ℂ))*conj C=(√z:ℂ)*(C*conj C) by ring,hc,mul_one]

theorem source_height_phased {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (C : ℂ) (hC : ‖C‖=1) {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    Free.LineScalar.sourceHeight (groundCurve (C • shiftedBasis ha c d (0,0)) g z)
      (C • shiftedBasis ha c d (0,0))=
    (1-z)^(7/6:ℝ)*
      (∫ t,(max (sourceAverage ha c d (conj C • g) (z/(1-z)) t) 0)^(3/2:ℝ)
        ∂timeLaw ha)^(2/3:ℝ) := by
  rw [ground_curve_phase C hC,source_height_phase C hC]
  exact source_height ha c d (conj C • g) hz hz1

theorem rephased_unit (C : ℂ) (hC : ‖C‖=1) (g : PlaneH) (hg : ‖g‖=1) :
    ‖conj C • g‖=1 := by rw [norm_smul,Complex.norm_conj,hC,hg,mul_one]

end Strichartz.LineVariation.GaussianRatio

namespace Strichartz.Free.Decomposition
open Gauss LineVariation.GaussianRatio SpectralNextPlaneLimit

theorem line_square_phase {a : ℂ} (ha : 0<a.re) (c C : ℂ) :
    lineSquare (C • Gauss.Line.Fock.Basis.shifted ha c 0)=C^2 • shiftedBasis ha c c (0,0) := by
  simp only [lineSquare,shiftedBasis,pairBasis_apply,Cube.separatedInput,
    ←ProductL2.tensorMap_apply,map_smul,LinearMap.smul_apply,smul_smul,sq]

theorem direction_source_height {F : H} {ι : Type} (D : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : D.BestLine a p) (c C : ℂ) (hC : ‖C‖=1)
    (hP : p=C • Gauss.Line.Fock.Basis.shifted hp.1.2.1 c 0)
    {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    Free.LineScalar.sourceHeight (D.planeCurve p z) (lineSquare p)=
    (1-z)^(7/6:ℝ)*
      (∫ t,(max (sourceAverage hp.1.2.1 c c (conj (C^2) • D.planeDirection p)
        (z/(1-z)) t) 0)^(3/2:ℝ) ∂timeLaw hp.1.2.1)^(2/3:ℝ) := by
  have he : lineSquare p=C^2 • shiftedBasis hp.1.2.1 c c (0,0) := by
    exact (congrArg lineSquare hP).trans (line_square_phase hp.1.2.1 c C)
  change Free.LineScalar.sourceHeight (groundCurve (lineSquare p) (D.planeDirection p) z) (lineSquare p)=_
  rw [he]
  exact source_height_phased hp.1.2.1 c c (D.planeDirection p) (C^2)
    (by rw [norm_pow,hC,one_pow]) hz hz1

end Strichartz.Free.Decomposition
