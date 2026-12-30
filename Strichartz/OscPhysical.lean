module

public import Strichartz.OscForms
import all Strichartz.OscForms
public import Strichartz.OscTimeMass
import all Strichartz.OscTimeMass
public import Strichartz.SmoothEulerSlope
import all Strichartz.SmoothEulerSlope

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Spacetime weights dominated by an integrable function of time
give bounded forms on all L² inputs. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed
open Lens OscTime

theorem weighted_mass {a : ℂ} (ha : 0 < a.re) (f : H) :
    Integrable (fun z : Domain => μ a z.1 * ‖Free.U f z‖^2) ∧
      (∫ z : Domain, μ a z.1 * ‖Free.U f z‖^2) = ‖f‖^2 := by
  have hi (t : ℝ) : Integrable (fun x : Lens.Space => ‖Free.U f (t,x)‖^2) := by
    have h := coord_volume.integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp (flow t f)).aestronglyMeasurable).mp (Lp.memLp (flow t f)))
    exact h.congr ((U_slice t f).symm.mono fun _ he => by simp only [Function.comp_apply,he])
  have he (t : ℝ) : (∫ x : Lens.Space, ‖Free.U f (t,x)‖^2) = ‖f‖^2 := by
    rw [← flow_norm t f,norm_square]
    exact integral_congr_ae ((U_slice t f).mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hm : Measurable (fun z : Domain => μ a z.1 * ‖Free.U f z‖^2) :=
    ((μ_cont ha).measurable.comp measurable_fst).mul ((measurable_U _).norm.pow_const _)
  rw [Measure.volume_eq_prod]
  have hI : Integrable (fun z : Domain => μ a z.1 * ‖Free.U f z‖^2) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall
      (fun t => (hi t).const_mul (μ a t)),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (μ_pos ha _).le (sq_nonneg _)),integral_const_mul,he]
    exact (μ_integrable ha).mul_const _
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI]
  simp only [integral_const_mul,he,integral_mul_const,μ_mass ha,one_mul]

structure Weight (a : ℂ) where
  val : Domain → ℝ
  pos : 0 < a.re
  meas : Measurable val
  nn : ∀ z, 0 ≤ val z
  le : ∀ z, val z ≤ 2*μ a z.1

namespace Weight
variable {a : ℂ} (r : Weight a)
def pair (f g : H) (z : Domain) : ℂ :=
  ↑(r.val z) * (conj (Free.U f z) * Free.U g z)

theorem major (f g : H) (z : Domain) :
    ‖r.pair f g z‖ ≤ μ a z.1 * ‖Free.U f z‖^2 + μ a z.1 * ‖Free.U g z‖^2 := by
  rw [pair,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (r.nn z)]
  refine (mul_le_mul_of_nonneg_right (r.le z) (by positivity)).trans ?_
  linarith only [mul_nonneg (μ_pos r.pos z.1).le (sq_nonneg (‖Free.U f z‖-‖Free.U g z‖))]

theorem pair_int (f g : H) : Integrable (r.pair f g) := by
  have hm : Measurable (r.pair f g) := r.meas.complex_ofReal.mul
    ((Complex.continuous_conj.measurable.comp (measurable_U _)).mul (measurable_U _))
  exact ((weighted_mass r.pos f).1.add (weighted_mass r.pos g).1).mono' hm.aestronglyMeasurable
    (.of_forall (r.major f g))

def physical : Form where
  val f g := ∫ z, r.pair f g z
  swap f g := by
    erw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with z
    simp only [pair,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  add f g h := by
    rw [← integral_add (r.pair_int f g) (r.pair_int f h)]
    apply integral_congr_ae
    have he := linear_U 1 1 g h
    simp only [one_smul] at he
    filter_upwards [he] with z hz
    simp only [pair,hz,mul_add,Complex.real_smul,Complex.ofReal_one,one_mul]
  smul f g c := by
    erw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Variational.U_mul c g] with z hz
    rw [pair,hz,pair]
    ring
  bound f := by
    refine ⟨‖f‖^2+1,fun g hg => ?_⟩
    have h₁ := weighted_mass r.pos f
    have h₂ := weighted_mass r.pos g
    refine (norm_integral_le_of_norm_le (h₁.1.add h₂.1) (.of_forall (r.major f g))).trans ?_
    simp only [Pi.add_apply,integral_add h₁.1 h₂.1,h₁.2,h₂.2,hg,one_pow,le_refl]

end Weight
end Strichartz.Free.Gauss.Signed
