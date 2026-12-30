module

public import Strichartz.SharpGaussFamily
import all Strichartz.SharpGaussFamily

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exponential tilts by linear and radial quadratic functions

The family of unnormalized Gaussian data admits small complex tilts by
any linear functional plus a multiple of the squared radius.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

private theorem exp_mem {a : ℂ} (ha : 0 < a.re) (C : ℂ) (b : R3 →L[ℝ] ℂ) :
    MemLp (fun x => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) 2 volume := by
  have hm : Continuous (fun x => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  let v := (InnerProductSpace.toDual ℝ R3).symm (Complex.reCLM.comp b)
  have hv (x) : inner ℝ v x = (b x).re := InnerProductSpace.toDual_symm_apply
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (↑a.re : ℂ)) (by simpa using ha) 2 v
  refine (hi.norm.const_mul (‖C‖^2)).congr ?_
  filter_upwards with x
  rw [norm_mul,mul_pow,Complex.norm_exp,Complex.norm_exp,sq (Real.exp _),← Real.exp_add]
  congr 2
  rw [hv,← Complex.ofReal_pow]
  simp [Complex.mul_re,sq]
  ring

def Tiltable (g : H) (T : R3 → ℝ) : Prop :=
  ∀ᶠ z : ℂ in 𝓝 0, ∃ v : H, ExponentialGaussian v ∧
    ∀ᵐ x ∂volume, v x = g x * Complex.exp (z * ↑(T x))

theorem tiltable {g : H} (hg : Gaussian g) (k : ℝ) (L : R3 →L[ℝ] ℝ) :
    Tiltable g (fun x => k*‖x‖^2 + L x) := by
  obtain ⟨C,a,b,hC,ha,he⟩ := hg.exponential
  have hc : Continuous (fun z : ℂ => (a-z*↑(2*k)).re) := by fun_prop
  have ht := (hc.tendsto 0).eventually (lt_mem_nhds
    (show (0:ℝ) < (a-(0:ℂ)*↑(2*k)).re by simpa using ha))
  filter_upwards [ht] with z hz
  let A := a-z*↑(2*k)
  let B := b + z • (Complex.ofRealCLM.comp L)
  have hA : 0 < A.re := hz
  have hm := exp_mem hA C B
  refine ⟨hm.toLp _,⟨C,A,B,hC,hA,hm.coeFn_toLp⟩,?_⟩
  filter_upwards [hm.coeFn_toLp,he] with x hx h
  rw [hx,h,mul_assoc,← Complex.exp_add]
  change C * Complex.exp (-(a-z*↑(2*k))*(↑‖x‖:ℂ)^2/2 + (b x + z * ↑(L x))) = _
  congr 2
  push_cast
  ring

theorem maximal_exponential {f g : H} (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖)
    {v : H} (hv : ExponentialGaussian v) : ‖⟪f,v⟫_ℂ‖^2 ≤ ‖⟪f,g⟫_ℂ‖^2 * ‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  let u := (↑‖v‖:ℂ)⁻¹ • v
  have hc : (↑‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have he : ExponentialGaussian u := by
    obtain ⟨C,a,b,hC,ha,h⟩ := hv
    refine ⟨_,a,b,mul_ne_zero (inv_ne_zero hc) hC,ha,?_⟩
    filter_upwards [Lp.coeFn_smul (↑‖v‖:ℂ)⁻¹ v,h] with x hx hx'
    unfold u
    rw [hx,Pi.smul_apply,smul_eq_mul,hx',mul_assoc]
  have hi := hf u (he.gaussian hu)
  unfold u at hi
  rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,
    inv_mul_le_iff₀ hn,mul_comm ‖v‖] at hi
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

end Strichartz.Free.Gauss
