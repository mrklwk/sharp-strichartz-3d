module

public import Strichartz.GroundBilinearBase29
import all Strichartz.GroundBilinearBase29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual normalized Hermite modes of the physical Gaussian ratio. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens SpectralNextPlaneLimit
open SpectralNextIdentificationTwo
set_option maxHeartbeats 1600000

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

def ratioHermite (n : ℕ × ℕ) (x : Lens.Plane) : ℂ :=
  (↑((realHermite n.1).eval x.1):ℂ)/(↑√(n.1.factorial:ℝ):ℂ)*
    ((↑((realHermite n.2).eval x.2):ℂ)/(↑√(n.2.factorial:ℝ):ℂ))

theorem ratio_hermite_real (n : ℕ × ℕ) (x : Lens.Plane) :
    conj (ratioHermite n x)=ratioHermite n x := by
  simp only [ratioHermite,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.conj_ofReal]

theorem line_rep_hermite (t : ℝ) (n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    lineRep (shifted ha c n) (t,x)=lineRep (shifted ha c 0) (t,x)*modePhase a t^n*
      (↑((realHermite n).eval (nu a t*(x-center a c t))):ℂ)/(↑√(n.factorial:ℝ):ℂ) := by
  filter_upwards [lineRep_slice (shifted ha c n) t,lineRep_slice (shifted ha c 0) t,
    shifted_flow_hermite ha c t n] with x hn h0 hh
  rw [hn,h0]
  simpa only [shifted_zero,shift_zero] using hh

theorem plane_rep_hermite (t : ℝ) (n : ℕ × ℕ) : ∀ᵐ x : Lens.Plane ∂volume,
    planeRep (shiftedBasis ha c d n) (t,x)=
      planeRep (shiftedBasis ha c d (0,0)) (t,x)*modePhase a t^pairDegree n*
        ratioHermite n (nu a t*(x.1-center a c t),nu a t*(x.2-center a d t)) := by
  have hl : ∀ᵐ x : Lens.Plane ∂volume,
      lineRep (shifted ha c n.1) (t,x.1)=lineRep (shifted ha c 0) (t,x.1)*modePhase a t^n.1*
        (↑((realHermite n.1).eval (nu a t*(x.1-center a c t))):ℂ)/(↑√(n.1.factorial:ℝ):ℂ) ∧
      lineRep (shifted ha d n.2) (t,x.2)=lineRep (shifted ha d 0) (t,x.2)*modePhase a t^n.2*
        (↑((realHermite n.2).eval (nu a t*(x.2-center a d t))):ℂ)/(↑√(n.2.factorial:ℝ):ℂ) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (line_rep_hermite ha c t n.1),
      Measure.quasiMeasurePreserving_snd.ae (line_rep_hermite ha d t n.2)] with x hx hy
    exact ⟨hx,hy⟩
  filter_upwards [hl,Cube.flow_factor_rep t (shifted ha c n.1) (shifted ha d n.2),
    Cube.flow_factor_rep t (shifted ha c 0) (shifted ha d 0)] with x hx hn h0
  simp only [shiftedBasis,pairBasis_apply,hn,h0,hx.1,hx.2,pairDegree,pow_add,ratioHermite]
  ring

theorem source_ratio_basis (t : ℝ) (n : ℕ × ℕ) : ∀ᵐ x ∂spatialLaw,
    sourceRatio ha c d (shiftedBasis ha c d n) (t,x)=modePhase a t^pairDegree n*ratioHermite n x := by
  have he := QuasiMeasurePreserving.ae (point_qmp ha c d t) (plane_rep_hermite ha c d t n)
  filter_upwards [(withDensity_absolutelyContinuous volume _).ae_le he,
    (withDensity_absolutelyContinuous volume _).ae_le (point_ground_ne ha c d t)] with x hx hz
  unfold sourceRatio
  rw [hx]
  have hxy : (nu a t*((point a c d t x).1-center a c t),
      nu a t*((point a c d t x).2-center a d t))=x := by
    ext <;> simp only [point,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      smul_eq_mul,add_sub_cancel_right,←mul_assoc,mul_inv_cancel₀ (nu_pos ha t).ne',one_mul]
  rw [hxy]
  field_simp

theorem source_ratio_basis_conj (t : ℝ) (n : ℕ × ℕ) : ∀ᵐ x ∂spatialLaw,
    sourceRatio ha c d (shiftedBasis ha c d n) (t,x)=
      modePhase a t^(2*pairDegree n)*conj (sourceRatio ha c d (shiftedBasis ha c d n) (t,x)) := by
  have hp : modePhase a t^pairDegree n*conj (modePhase a t^pairDegree n)=1 := by
    rw [Complex.mul_conj',←Complex.ofReal_pow,norm_pow,modePhase_norm ha]
    norm_num
  filter_upwards [source_ratio_basis ha c d t n] with x hx
  rw [hx,map_mul,ratio_hermite_real,two_mul,pow_add]
  linear_combination -(modePhase a t^pairDegree n*ratioHermite n x)*hp

theorem source_bilinear_basis (t : ℝ) (m n : ℕ × ℕ) :
    sourceBilinear ha c d (shiftedBasis ha c d m) (shiftedBasis ha c d n) t=
      modePhase a t^(pairDegree m+pairDegree n)*((5/3:ℂ)*entry X m n) := by
  have hp : modePhase a t^pairDegree m*conj (modePhase a t)^pairDegree m=1 := by
    rw [←map_pow,Complex.mul_conj',←Complex.ofReal_pow,norm_pow,modePhase_norm ha]
    norm_num
  unfold sourceBilinear
  calc
    _ = ∫ x,modePhase a t^(2*pairDegree m)*
        (conj (sourceRatio ha c d (shiftedBasis ha c d m) (t,x))*
          sourceRatio ha c d (shiftedBasis ha c d n) (t,x)) ∂spatialLaw := by
      apply integral_congr_ae
      filter_upwards [source_ratio_basis_conj ha c d t m] with x hx
      conv_lhs => rw [hx]
      ring
    _ = _ := by
      erw [integral_const_mul (L:=ℂ)]
      erw [source_pair ha c d (shiftedBasis ha c d m) (shiftedBasis ha c d n) t]
      rw [moving_form_shifted,two_mul,pow_add,pow_add]
      linear_combination (5/3:ℂ)*modePhase a t^pairDegree m*modePhase a t^pairDegree n*entry X m n*hp

end Strichartz.LineVariation.GaussianRatio
