module

public import Strichartz.OscScale
import all Strichartz.OscScale
public import Strichartz.OscAxis
import all Strichartz.OscAxis
public import Strichartz.OscSpectral
import all Strichartz.OscSpectral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Separation of the three spatial coordinates in the first weighted form. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Lens
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem pulse_plane (x y : ℂ) (t : ℝ) :
    ∀ᵐ X : Plane, planeFlow t (w.pulse x y) (WithLp.toLp 2 X) =
      w.phase * (lineFlow t (shift hp.2.1 w.c x) X.1 * lineFlow t (shift hp.2.1 w.d y) X.2) := by
  have he (c : ℂ) (F : PlaneH) :
      planeFlow t (c • F) = c • planeFlow t F := map_smul (DimFlow.evolve t) c F
  rw [pulse,he,Cube.flow_factor]
  let u := lineFlow t (shift hp.2.1 w.c x)
  let v := lineFlow t (shift hp.2.1 w.d y)
  filter_upwards [plane_coord_preserving.quasiMeasurePreserving.ae
    (Lp.coeFn_smul w.phase (Cube.separatedInput u v)),
    plane_coord_preserving.quasiMeasurePreserving.ae (Cube.factor_ae u v)] with X h h'
  change (w.phase • Cube.separatedInput u v) (WithLp.toLp 2 X) = _
  exact h.trans (congrArg (w.phase * ·) h')

theorem pulse_spatial (x y : ℂ) (f : LineH) (t : ℝ) :
    ∀ᵐ z : Lens.Space, Free.U (separatedInput (w.pulse x y) f) (t,z) =
      w.phase * (lineFlow t (shift hp.2.1 w.c x) z.1.1 * lineFlow t (shift hp.2.1 w.d y) z.1.2)
        * lineFlow t f z.2 := by
  have h := flow_factor_coord t (w.pulse x y) f
  rw [Measure.volume_eq_prod] at h ⊢
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae (w.pulse_plane x y t)] with z hz hx
  rw [hz,hx]

theorem pair_slice (x y u v : ℂ) (f g : LineH) (t : ℝ) :
    (∫ z : Lens.Space, w.weight.pair (separatedInput (w.pulse x y) f)
        (separatedInput (w.pulse u v) g) (t,z)) =
    ↑(μ a t * (193/100)) *
      ((∫ s, axisPair hp.2.1 w.c t x u s) * (∫ s, axisPair hp.2.1 w.d t y v s)) * ⟪f,g⟫_ℂ := by
  let A := axisPair hp.2.1 w.c t x u
  let B := axisPair hp.2.1 w.d t y v
  let C := fun s : ℝ => conj (lineFlow t f s) * lineFlow t g s
  have hc : (∫ s, C s) = ⟪f,g⟫_ℂ := by
    rw [← lineFlow_inner t f g,L2.inner_def]
    exact integral_congr_ae (.of_forall fun s => (RCLike.inner_apply' _ _).symm)
  have he : (fun z : Lens.Space => w.weight.pair (separatedInput (w.pulse x y) f)
      (separatedInput (w.pulse u v) g) (t,z)) =ᵐ[volume] fun z =>
      (↑(μ a t * (193/100)):ℂ) * ((A z.1.1 * B z.1.2) * C z.2) := by
    filter_upwards [w.pulse_spatial x y f t,w.pulse_spatial u v g t] with z h k
    have hph : conj w.phase * w.phase = 1 := by rw [Complex.conj_mul',w.norm]; norm_num
    simp only [Weight.pair,h,k,weight,density,Complex.ofReal_mul,map_mul,A,B,C,axisPair]
    conv_rhs => rw [← one_mul ((↑(μ a t):ℂ) * _ * _),← hph]
    ring
  erw [integral_congr_ae he,integral_const_mul,Measure.volume_eq_prod,
    integral_prod_mul (fun z : Plane => A z.1 * B z.2) C,Measure.volume_eq_prod,
    integral_prod_mul A B,hc,← mul_assoc]

private theorem amplitude_sq {r : ℝ} (hr : 0 < r) :
    (193/100:ℂ) * ((↑(r / √π):ℂ) * ((π:ℂ) / ↑((193/100)*r^2:ℝ))^(1/2:ℂ))^2 = 1 := by
  rw [mul_pow,← Complex.cpow_mul_nat,show (1/2:ℂ) * ↑(2:ℕ) = 1 by norm_num,Complex.cpow_one,
    ← Complex.ofReal_pow,div_pow,sq_sqrt pi_pos.le]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp


theorem pair_time (x y u v : ℂ) (f g : LineH) (t : ℝ) :
    (∫ z : Lens.Space, w.weight.pair (separatedInput (w.pulse x y) f)
        (separatedInput (w.pulse u v) g) (t,z)) =
    (μ a t:ℂ) * Complex.exp (axis a t x u + axis a t y v) * ⟪f,g⟫_ℂ := by
  rw [w.pair_slice]
  let A : ℂ := (↑(nu a t / √π):ℂ) *
    ((π:ℂ) / ↑((193/100)*(nu a t)^2:ℝ))^(1/2:ℂ)
  have hx : (∫ s : ℝ, axisPair hp.2.1 w.c t x u s) = A * Complex.exp (axis a t x u) :=
    axis_integral hp.2.1 w.c t x u
  have hy : (∫ s : ℝ, axisPair hp.2.1 w.d t y v s) = A * Complex.exp (axis a t y v) :=
    axis_integral hp.2.1 w.d t y v
  rw [hx,hy]
  rw [mul_mul_mul_comm A (Complex.exp (axis a t x u)),← sq,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,Complex.exp_add]
  rw [mul_assoc (μ a t:ℂ),← mul_assoc (193/100:ℂ),amplitude_sq (nu_pos hp.2.1 t),one_mul]

theorem physical_spectral (F G : H) : w.weight.physical.val F G = w.spectral.val F G := by
  refine w.form_ext _ _ ?_ F G
  intro x y u v f g
  let X := separatedInput (w.pulse x y) f
  let Y := separatedInput (w.pulse u v) g
  have h := w.weight.pair_int X Y
  rw [Measure.volume_eq_prod] at h
  change (∫ z, w.weight.pair X Y z) = _
  rw [Measure.volume_eq_prod,integral_prod _ h,w.spectral_pulse]
  unfold X Y
  simp_rw [w.pair_time]
  erw [integral_mul_const,axes_integral hp.2.1 x y u v]

theorem diagonal_identity {N : ℕ} {G : H} (hG : G ∈ w.spaceSpan N) :
    (∫ z, Projection.Schur.B w.radius (Free.U G) z) = w.diagonalSum N G := by
  apply Complex.ofReal_injective
  rw [← w.spectral_diagonal hG,← w.physical_spectral]
  erw [← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall (fun z => (w.pair_square G z).symm))

end Strichartz.Free.Gauss.Signed.Coordinates
