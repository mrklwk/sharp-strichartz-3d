module

public import Strichartz.LineFockMass
import all Strichartz.LineFockMass
public import Strichartz.LeaderRow
import all Strichartz.LeaderRow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Center and difference coordinates on the two-copy line space. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model ProductL2

def frame (p : ℝ × ℝ) : ℝ × ℝ :=
  ((√2/2) • (p.1+p.2), (√2/2) • (p.1-p.2))

theorem frame_norm (p : ℝ × ℝ) :
    ‖(frame p).1‖^2 + ‖(frame p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  have hs : ‖√2 / (2:ℝ)‖^2 = (1:ℝ)/2 := by
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [frame,norm_smul,mul_pow,hs]
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

def frameLin : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 (frame p.ofLp)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [frame] <;> ring
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [frame] <;> ring
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 p]
    exact frame_norm _

theorem frame_preserving : MeasurePreserving frame volume volume :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).comp
    ((frameLin.toLinearIsometryEquiv rfl).measurePreserving.comp
      (WithLp.volume_preserving_toLp ℝ ℝ))

abbrev pairs := (volume : Measure ℝ).prod (volume : Measure ℝ)
theorem preserves : MeasurePreserving frame pairs pairs := by
  unfold pairs; rw [← Measure.volume_eq_prod]
  exact frame_preserving

def beam : Row.K →ₗᵢ[ℂ] Row.K := Lp.compMeasurePreservingₗᵢ ℂ _ preserves

theorem beam_ae (p : Row.K) : ∀ᵐ x ∂pairs, beam p x = p (frame x) :=
  Lp.coeFn_compMeasurePreserving p preserves

theorem kernel_beam (a z : ℂ) (p : ℝ × ℝ) :
    kernel a z (frame p).1 * kernel a z (frame p).2 =
      kernel a (√2 • z) p.1 * kernel a 0 p.2 := by
  simp only [kernel,← Complex.exp_add, Complex.ofReal_mul,Complex.real_smul]
  have hn := frame_norm p
  simp only [Real.norm_eq_abs,sq_abs] at hn
  have ht : ((frame p).1 : ℂ)^2+ ((frame p).2 : ℂ)^2 = (p.1:ℂ)^2 + (p.2:ℂ)^2 := by
    exact_mod_cast hn
  have he : ((frame p).1:ℂ) + ((frame p).2:ℂ) = (↑(√2):ℂ)*p.1 := by
    simp only [frame,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  congr 1
  linear_combination -a/2 * ht + z*(scale a:ℂ) * he

variable {a : ℂ} (ha : 0 < a.re)

theorem packet_tensor (z w : ℂ) :
    ∀ᵐ p ∂pairs, tensor (packet ha z) (packet ha w) p = kernel a z p.1 * kernel a w p.2 := by
  filter_upwards [tensor_ae (packet ha z) (packet ha w),
    Measure.quasiMeasurePreserving_fst.ae (packet_ae ha z),
    Measure.quasiMeasurePreserving_snd.ae (packet_ae ha w)] with p hp h₁ h₂
  exact hp.trans (congrArg₂ (· * ·) h₁ h₂)

theorem packet_beam (z : ℂ) :
    beam (tensor (packet ha z) (packet ha z)) =
      tensor (packet ha (√2 • z)) (packet ha 0) := by
  apply Lp.ext
  filter_upwards [beam_ae (tensor (packet ha z) (packet ha z)),
    preserves.quasiMeasurePreserving.ae (packet_tensor ha z z),
    packet_tensor ha (√2 • z) 0] with p hp h₁ h₂
  exact hp.trans (h₁.trans ((kernel_beam a z p).trans h₂.symm))

theorem tensor_smul (c d : ℂ) (u v : LineH) :
    tensor (c • u) (d • v) = (c*d) • tensor u v := by
  simp only [← tensorMap_apply,map_smul,LinearMap.smul_apply,mul_smul]
  exact smul_comm _ _ _

theorem unit_beam (z : ℂ) :
    beam (tensor (unitPacket ha z) (unitPacket ha z)) =
      tensor (unitPacket ha (√2 • z)) (unitPacket ha 0) := by
  have hn := congrArg norm (packet_beam ha z)
  rw [LinearIsometry.norm_map,norm_tensor,norm_tensor] at hn
  simp only [unitPacket,tensor_smul,map_smul,packet_beam,← mul_inv,← Complex.ofReal_mul,hn]

end Strichartz.Free.Gauss.Line.Fock
