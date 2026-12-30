module

public import Strichartz.OrbitPulse
import all Strichartz.OrbitPulse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Pointwise realization of the packet action. The ground Gaussian product
is invariant because exchange preserves the sum and total squared norm. The
linear part of the exponent transforms by the transpose of the reflection. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem twist_ground (hp : Width a p) (θ : ℝ) :
    circleTwist θ (tensor p p) = tensor p p := by
  obtain ⟨_,_,C,b,_,h⟩ := hp
  let f := fun z : Plane₂ × Plane₂ =>
    C^2 * Complex.exp (-a * (Complex.ofReal (‖z.1‖^2+‖z.2‖^2))/2 + b (z.1+z.2))
  have hf : ∀ᵐ z ∂((volume : Measure Plane₂).prod volume), tensor p p z = f z := by
    filter_upwards [tensor_ae p p,Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z hz h₁ h₂
    rw [hz,h₁,h₂,mul_mul_mul_comm,← sq,← Complex.exp_add]
    unfold f
    rw [map_add,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
    congr 2
    ring
  apply Lp.ext
  filter_upwards [circleTwist_ae θ (tensor p p),
    (circleReflect_preserving θ).quasiMeasurePreserving.ae hf,hf] with z ht hr hz
  have hs : (circleReflect θ z).1 + (circleReflect θ z).2 = z.1+z.2 := by
    unfold circleReflect
    dsimp
    abel
  rw [ht,hr,hz]
  unfold f
  rw [circleReflect_norm,hs]

private def wave (x y : ℂ) (z : Plane₂) :=
  (↑(scale a) : ℂ) * (x * ↑z.ofLp.1 + y * ↑z.ofLp.2) -
    (w.c + conj w.c)*x - (w.d + conj w.d)*y - (x^2+y^2)/2

private theorem pulse_raw (x y : ℂ) :
    ∀ᵐ z : Plane₂ ∂volume, w.pulse x y z =
      w.phase * (Basis.shift hp.2.1 w.c x z.ofLp.1 * Basis.shift hp.2.1 w.d y z.ofLp.2) := by
  let s := Basis.shift hp.2.1 w.c x
  let t := Basis.shift hp.2.1 w.d y
  filter_upwards [Lp.coeFn_smul w.phase (Cube.separatedInput s t),Cube.factor_ae s t]
    with z hz hf
  exact hz.trans (congrArg (w.phase * ·) hf)

private theorem pulse_ae (x y : ℂ) :
    ∀ᵐ z : Plane₂ ∂volume, w.pulse x y z = p z * Complex.exp (w.wave x y z) := by
  have h₁ := Cube.split_preserving.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae (Basis.shift_ae hp.2.1 w.c x))
  have h₂ := Cube.split_preserving.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (Basis.shift_ae hp.2.1 w.d y))
  have hg := w.pulse_raw 0 0
  rw [w.pulse_zero] at hg
  filter_upwards [w.pulse_raw x y,hg,h₁,h₂] with z hz hz' hx hy
  rw [hz,hz',hx,hy,mul_mul_mul_comm,← Complex.exp_add,← mul_assoc]
  congr 2
  unfold wave
  ring

private theorem pulse_tensor (x y u v : ℂ) :
    ∀ᵐ z ∂((volume : Measure Plane₂).prod volume),
      tensor (w.pulse x y) (w.pulse u v) z =
        tensor p p z * Complex.exp (w.wave x y z.1 + w.wave u v z.2) := by
  filter_upwards [tensor_ae (w.pulse x y) (w.pulse u v),tensor_ae p p,
    Measure.quasiMeasurePreserving_fst.ae (w.pulse_ae x y),
    Measure.quasiMeasurePreserving_snd.ae (w.pulse_ae u v)] with z hz hp' h₁ h₂
  rw [hz,hp',h₁,h₂,mul_mul_mul_comm,Complex.exp_add]

private def pairing (x y : ℂ) (z : Plane₂) := x * (↑z.ofLp.1 : ℂ) + y * ↑z.ofLp.2

private theorem transpose_reflection (θ : ℝ) (x y u v : ℂ) (z : Plane₂ × Plane₂) :
    pairing x y (circleReflect θ z).1 + pairing u v (circleReflect θ z).2 =
      pairing (twistX θ x y u v) (twistY θ x y u v) z.1 +
      pairing (twistU θ x y u v) (twistV θ x y u v) z.2 := by
  have h : ⟪z.1-z.2,circleDir θ⟫_ℝ =
      cos θ * (z.1.ofLp.1-z.2.ofLp.1) + sin θ * (z.1.ofLp.2-z.2.ofLp.2) := rfl
  rw [circleReflect,h]
  simp only [pairing,WithLp.ofLp_sub,WithLp.ofLp_add,WithLp.ofLp_smul,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,circleDir,twistX,twistY,twistU,twistV,twistDot,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

private theorem wave_reflect (θ : ℝ) (x y u v : ℂ) (z : Plane₂ × Plane₂) :
    w.wave x y (circleReflect θ z).1 + w.wave u v (circleReflect θ z).2 =
      w.wave (twistX θ x y u v) (twistY θ x y u v) z.1 +
      w.wave (twistU θ x y u v) (twistV θ x y u v) z.2 := by
  have h := transpose_reflection θ x y u v z
  unfold pairing at h
  unfold wave
  linear_combination (↑(scale a):ℂ) * h + (w.c + conj w.c) * twist_sum_x θ x y u v +
    (w.d + conj w.d) * twist_sum_y θ x y u v + (twist_sq θ x y u v)/2

theorem twist_pulse (θ : ℝ) (x y u v : ℂ) :
    circleTwist θ (tensor (w.pulse x y) (w.pulse u v)) =
      tensor (w.pulse (twistX θ x y u v) (twistY θ x y u v))
        (w.pulse (twistU θ x y u v) (twistV θ x y u v)) := by
  have hg := circleTwist_ae θ (tensor p p)
  rw [twist_ground hp θ] at hg
  apply Lp.ext
  filter_upwards [circleTwist_ae θ (tensor (w.pulse x y) (w.pulse u v)),
    (circleReflect_preserving θ).quasiMeasurePreserving.ae (w.pulse_tensor x y u v),
    w.pulse_tensor (twistX θ x y u v) (twistY θ x y u v)
      (twistU θ x y u v) (twistV θ x y u v),hg] with z ht hr hz hs
  rw [ht,hr,hz,hs,w.wave_reflect]

end Strichartz.Free.Gauss.Signed.Coordinates
