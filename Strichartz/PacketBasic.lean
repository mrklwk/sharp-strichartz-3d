module

public import Strichartz.FreeGaussian
import all Strichartz.FreeGaussian
public import Strichartz.GaussianNorm
import all Strichartz.GaussianNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Normalized Gaussian data

The physical-space parametrization uses a positive dilation, a free time
shift, a modulation, a translation, and a constant phase. The associated
frequency transformation has the reciprocal dilation and a Jacobian.
-/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform
namespace Strichartz.Free

def carrier (p x : R3) : ℂ := Complex.exp (↑(2*π*inner ℝ p x) * Complex.I)

theorem carrier_norm (p x : R3) : ‖carrier p x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def move (a : ℝ) (p q : R3) (c : ℂ) (f : R3 → ℂ) (x : R3) : ℂ :=
  c * ↑(a^(3/2:ℝ)) * carrier p x * f (a • x + q)

def Gaussian (f : H) : Prop :=
  ∃ (a b : ℝ) (p q : R3) (c : ℂ), 0 < a ∧ ‖c‖ = 1 ∧
    ⇑f =ᵐ[volume] move a p q c (flow b gaussian)

theorem gaussian_mem : Gaussian gaussian := by
  refine ⟨1,0,0,0,1,one_pos,norm_one,?_⟩
  filter_upwards with x
  simp [move,carrier,flow_zero]

def freqMove (a : ℝ) (p q : R3) (c : ℂ) (v : R3 → ℂ) (ξ : R3) : ℂ :=
  let η := a⁻¹ • (ξ-p)
  c * ↑(a^(3/2:ℝ)) / ↑(a^3) * carrier η q * v η

def drift (a t : ℝ) (p q : R3) := q - (4*π*a*t) • p

variable {a : ℝ} {f g : R3 → ℂ}

theorem move_congr (ha : 0 < a) (p q : R3) (c : ℂ) (h : f =ᵐ[volume] g) :
    move a p q c f =ᵐ[volume] move a p q c g := by
  have he := (measurePreserving_add_right volume q).quasiMeasurePreserving.ae h
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume ha.ne').ae he] with x hx
  rw [move,move,hx]

theorem freqMove_cancel (ha : 0 < a) (p q : R3) (c : ℂ) (v : R3 → ℂ) (η : R3) :
    freqMove a p q c v (a • η+p) =
      c * ↑(a^(3/2:ℝ)) / ↑(a^3) * carrier η q * v η := by
  simp only [freqMove,add_sub_cancel_right,inv_smul_smul₀ ha.ne']

theorem carrier_affine (a : ℝ) (p q x η : R3) :
    carrier (a • η+p) x * carrier η q = carrier p x * carrier η (a • x+q) := by
  unfold carrier
  rw [← Complex.exp_add,← Complex.exp_add,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  congr 1
  push_cast
  ring

theorem phase_affine (ha : 0 < a) (t : ℝ) (p q η : R3) :
    phase t (a • η+p) * carrier η q =
      phase t p * carrier η (drift a t p q) * phase (a^2*t) η := by
  unfold phase carrier drift
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,norm_add_sq_real,
    real_inner_smul_left,inner_sub_right,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos ha]
  congr 1
  push_cast
  ring

theorem phase_freqMove (ha : 0 < a) (t : ℝ) (p q : R3) (c : ℂ) (v : R3 → ℂ) :
    (fun ξ => phase t ξ * freqMove a p q c v ξ) =
      freqMove a p (drift a t p q) (phase t p*c) (fun η => phase (a^2*t) η * v η) := by
  funext ξ
  obtain ⟨η,rfl⟩ : ∃ η : R3, ξ = a • η+p :=
    ⟨a⁻¹ • (ξ-p),by rw [smul_inv_smul₀ ha.ne',sub_add_cancel]⟩
  rw [freqMove_cancel ha,freqMove_cancel ha]
  have h := phase_affine ha t p q η
  calc
    _ = (phase t (a • η+p)*carrier η q) * (c * ↑(a^(3/2:ℝ)) / ↑(a^3) * v η) := by ring
    _ = _ := by rw [h]; ring

end Strichartz.Free
