module

public import Strichartz.PacketChange
import all Strichartz.PacketChange

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Propagation of the full family
The frequency packet is an integrable representative of the Plancherel
transform. After evolution we may therefore apply Fourier inversion
and the affine change of variables at every fixed time.
-/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform
namespace Strichartz.Free

def baseFreq (b : ℝ) (ξ : R3) := factor * packet (width b) ξ

theorem baseFreq_mem (b : ℝ) : MemLp (baseFreq b) 2 volume :=
  (packet_mem (width_pos b)).const_mul factor

theorem baseFreq_integrable (b : ℝ) : Integrable (baseFreq b) :=
  (packet_integrable (width_pos b)).const_mul factor

theorem baseFreq_ae (b : ℝ) : ⇑(fourier (flow b gaussian)) =ᵐ[volume] baseFreq b := by
  have hm : mult b (factor • initial) = factor • mult b initial := by
    simpa using mult_linear factor 0 b initial initial
  rw [flow,gaussian,LinearIsometryEquiv.apply_symm_apply,map_smul,
    LinearIsometryEquiv.apply_symm_apply,hm]
  filter_upwards [Lp.coeFn_smul factor (mult b initial),mult_initial b] with ξ ha hb
  rw [ha,Pi.smul_apply,smul_eq_mul,hb,baseFreq]

theorem phase_baseFreq (t b : ℝ) :
    (fun ξ => phase t ξ * baseFreq b ξ) = baseFreq (t+b) := by
  funext ξ
  rw [baseFreq,baseFreq,mul_left_comm,packet,packet,phase,← Complex.exp_add]
  congr 2
  unfold width
  push_cast
  ring

theorem inverse_baseFreq (b : ℝ) : ⇑(flow b gaussian) =ᵐ[volume] 𝓕⁻ (baseFreq b) := by
  have h := inverse_fourier_ae _ (baseFreq_ae b) (baseFreq_integrable b)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

variable {a : ℝ}

def wave (ha : 0 < a) (b : ℝ) (p q : R3) (c : ℂ) : H :=
  fourier.symm ((freqMove_mem (baseFreq_mem b) ha p q c).toLp (freqMove a p q c (baseFreq b)))

theorem wave_fourier (ha : 0 < a) (b : ℝ) (p q : R3) (c : ℂ) :
    ⇑(fourier (wave ha b p q c)) =ᵐ[volume] freqMove a p q c (baseFreq b) := by
  rw [wave,LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

theorem wave_ae (ha : 0 < a) (b : ℝ) (p q : R3) (c : ℂ) :
    ⇑(wave ha b p q c) =ᵐ[volume] move a p q c (flow b gaussian) := by
  have h := inverse_fourier_ae _ (wave_fourier ha b p q c)
    (freqMove_integrable (baseFreq_integrable b) ha p q c)
  rw [LinearIsometryEquiv.symm_apply_apply,inverse_freqMove ha] at h
  exact h.trans (move_congr ha p q c (inverse_baseFreq b).symm)

theorem flow_wave (ha : 0 < a) (t b : ℝ) (p q : R3) (c : ℂ) :
    flow t (wave ha b p q c) =
      wave ha (a^2*t+b) p (drift a t p q) (phase t p*c) := by
  apply fourier.injective
  rw [flow,LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (wave_fourier _ _ _ _ _).symm
  rw [← phase_baseFreq,← phase_freqMove ha]
  filter_upwards [mult_ae t (fourier (wave ha b p q c)),wave_fourier ha b p q c] with ξ h h'
  rw [h,h']

theorem wave_gaussian (ha : 0 < a) (b : ℝ) (p q : R3) {c : ℂ} (hc : ‖c‖ = 1) :
    Gaussian (wave ha b p q c) :=
  ⟨a,b,p,q,c,ha,hc,wave_ae ha b p q c⟩

end Strichartz.Free
