module

public import Strichartz.SharpExtractFailed
import all Strichartz.SharpExtractFailed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The one-dimensional Gaussian moments in free coordinates -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line
open Lens

def bell (r b x : ℝ) := exp (-r * (x+b)^2)
def B (r p : ℝ) := √(π/(r*p))
def moment (r p : ℝ) := B r p / B r 2 ^ (p/2)

theorem bell_power (r b p : ℝ) :
    (∫ x : ℝ, (bell r b x)^p) = B r p := by
  simp only [bell, ← Real.exp_mul]
  have he (x : ℝ) : -r*(x+b)^2*p = -(r*p)*(x+b)^2 := by ring
  simp only [he]
  unfold B
  exact (integral_add_right_eq_self (fun x : ℝ => exp (-(r*p)*x^2)) b).trans
    (integral_gaussian _)

theorem B_pos {r p : ℝ} (hr : 0 < r) (hp : 0 < p) : 0 < B r p := by
  unfold B
  positivity

theorem B_sq {r p : ℝ} (hr : 0 < r) (hp : 0 < p) : B r p^2 = π/(r*p) :=
  Real.sq_sqrt (by positivity)

theorem moment_pos {r p : ℝ} (hr : 0 < r) (hp : 0 < p) : 0 < moment r p :=
  div_pos (B_pos hr hp) (Real.rpow_pos_of_pos (B_pos hr (by norm_num)) _)

theorem constant_square : constant^2 = (1/2:ℝ)^2 * (3/5)^3 := by
  rw [constant,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
    show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

theorem moment_cube {r : ℝ} (hr : 0 < r) :
    (moment r (10/3))^3 = 4*constant*(moment r 4)^2 := by
  have hp := moment_pos hr (by norm_num : (0:ℝ) < 10/3)
  have hq := moment_pos hr (by norm_num : (0:ℝ) < 4)
  have hc := constant_pos
  have h₂ := B_pos hr (by norm_num : (0:ℝ) < 2)
  have h₄ := B_pos hr (by norm_num : (0:ℝ) < 4)
  have h₁ := B_pos hr (by norm_num : (0:ℝ) < 10/3)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [moment,moment,div_pow,← Real.rpow_mul_natCast h₂.le,
    show (10/3:ℝ)/2*↑(3:ℕ)=↑(5:ℕ) by norm_num,Real.rpow_natCast,
    show (4:ℝ)/2 = 2 by norm_num,Real.rpow_two,div_pow,mul_pow,mul_pow,constant_square,
    div_pow,div_pow,← pow_mul,show (3:ℕ)*2=2*3 from rfl,pow_mul]
  have he (n : ℕ) : ((B r 2)^n)^2 = ((B r 2)^2)^n := by rw [← pow_mul,mul_comm,pow_mul]
  simp only [div_pow]
  simp only [he,B_sq hr (by norm_num : (0:ℝ) < 2),
    B_sq hr (by norm_num : (0:ℝ) < 4), B_sq hr (by norm_num : (0:ℝ) < 10/3)]
  field_simp
  ring

theorem line_unit {q : LineH} (hh : ‖q‖ = 1) (t : ℝ) :
    Integrable (fun x => ‖lineRep q (t,x)‖^2) ∧
    (∫ x, ‖lineRep q (t,x)‖^2) = 1 := by
  have he := lineRep_slice q t
  have hs : (fun x => ‖lineRep q (t,x)‖^2) =ᵐ[volume] fun x => ‖lineFlow t q x‖^2 :=
    he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h
  have hf := Lp.memLp (lineFlow t q)
  refine ⟨((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).congr hs.symm,?_⟩
  rw [integral_congr_ae hs]
  have hi := real_inner_self_eq_norm_sq (lineFlow t q)
  rw [L2.inner_def,lineFlow_norm,hh,one_pow] at hi
  simpa only [real_inner_self_eq_norm_sq] using hi

theorem scaled_power {X : Type} [MeasureSpace X] {u : X → ℂ} {b : X → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (hb : ∀ x, 0 ≤ b x) (he : ∀ᵐ x, ‖u x‖ = k*b x)
    (hu : (∫ x, ‖u x‖^2) = 1)
    (p : ℝ) :
    (∫ x, ‖u x‖^p) = (∫ x, (b x)^p) / (∫ x, (b x)^(2:ℝ))^(p/2) := by
  have h (q : ℝ) : (∫ x, ‖u x‖^q) = k^q * (∫ x, (b x)^q) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,Real.mul_rpow hk (hb x)]
  have h₂ := h 2
  simp only [Real.rpow_two,hu] at h₂
  have hpos : 0 < (∫ x, (b x)^2) := by
    have hn : 0 ≤ (∫ x, (b x)^2) := integral_nonneg fun x => sq_nonneg _
    exact lt_of_le_of_ne hn (fun e => by rw [← e,mul_zero] at h₂; norm_num at h₂)
  have h₃ : k^p * (∫ x, (b x)^2)^(p/2) = 1 := by
    conv_rhs => rw [← Real.one_rpow (p/2),h₂]
    rw [Real.mul_rpow (sq_nonneg _) hpos.le,← Real.rpow_natCast_mul hk]
    norm_num
    left; rw [show (2:ℝ)*(p/2) = p by ring]
  simp only [h p,Real.rpow_two]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_right_comm,h₃,one_mul]

theorem factor_power {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [NeZero (volume : Measure X)] [NeZero (volume : Measure Y)] [SFinite (volume : Measure Y)]
    {f : X → ℂ} {g : Y → ℂ} {b : X → ℝ} {d : Y → ℝ} {K : ℝ}
    (hk : 0 < K) (hb : ∀ x, 0 < b x) (hd : ∀ y, 0 < d y)
    (he : ∀ᵐ z : X × Y ∂volume.prod volume, ‖f z.1‖ * ‖g z.2‖ = K * (b z.1*d z.2))
    (hu : (∫ y, ‖g y‖^2) = 1)
    (p : ℝ) :
    (∫ y, ‖g y‖^p) = (∫ y, (d y)^p) / (∫ y, (d y)^(2:ℝ))^(p/2) := by
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod he).exists
  obtain ⟨y,hy⟩ := hx.exists
  have h₁ : 0 < ‖f x‖ * ‖g y‖ := hy.symm ▸ mul_pos hk (mul_pos (hb x) (hd y))
  have h₂ : ‖f x‖ ≠ 0 := left_ne_zero_of_mul h₁.ne'
  apply scaled_power (u := g)
    (div_nonneg (mul_pos hk (hb x)).le (norm_nonneg (f x))) (fun z => (hd z).le) _ hu
  filter_upwards [hx] with z hz
  rw [div_mul_eq_mul_div,eq_div_iff h₂,mul_comm, mul_assoc]
  exact hz

end Strichartz.Free.Gauss.Line
