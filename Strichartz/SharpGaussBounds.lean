module

public import Strichartz.SharpGaussResidual
import all Strichartz.SharpGaussResidual
public import Strichartz.SharpGaussSpectrum
import all Strichartz.SharpGaussSpectrum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The two mixed moments as continuous functions of the residual -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss
open Lens Variational

def quad (g v : H) := second (v+g) g 1
def tri (g v : H) := third (v+g) g 1

def Bounds (g v : H) : Prop :=
  quad g v ≤ 4656/10000*‖v‖^2*constant ∧
  9/8*‖v‖*quad g v + 172/1000*|tri g v| ≤
    ‖v‖*(4459/10000*‖v‖^2 + 86/1000*(3/5))*constant

theorem continuous_quad (g : H) : Continuous (quad g) := by
  have h : Continuous (fun f => second f g 1) := by
    refine continuous_moment g 1 (φ := fun z => ‖z‖^2) (by fun_prop) fun z => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact power_bound z (by decide : 2 ≤ 3)
  exact h.comp (continuous_id.add continuous_const)

theorem continuous_tri (g : H) : Continuous (tri g) := by
  have h : Continuous (fun f => third f g 1) := by
    refine continuous_moment g 1 (φ := fun z => ‖z‖^2*z.re) (by fun_prop) fun z => ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (sq_nonneg _)).trans ?_
    rw [← pow_succ]
    exact le_add_of_nonneg_left zero_le_one
  exact h.comp (continuous_id.add continuous_const)

theorem closed_bounds (g : H) : IsClosed {v | Bounds g v} := by
  have hc := continuous_quad g
  have hd := continuous_tri g
  unfold Bounds
  rw [Set.setOf_and]
  apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

theorem res_moments (f g : H) (c : ℝ) :
    quad g (res f g c) = second f g c ∧ tri g (res f g c) = third f g c := by
  have hu := linear_U c 0 f g
  rw [zero_smul,add_zero] at hu
  have he : rel (c • f) g 1 =ᵐ[volume] rel f g c := by
    filter_upwards [hu] with p hp
    simp only [rel,hp,Complex.ofReal_zero,zero_mul,add_zero,Complex.real_smul,Complex.ofReal_one,one_mul]
  unfold quad tri res
  rw [sub_add_cancel]
  constructor <;> apply integral_congr_ae <;> filter_upwards [he] with p hp <;> simp only [hp]

theorem Closest.mixed {f g : H} {c s : ℝ} (a : Closest f g c s)
    (h : Bounds g (res f g c)) : Mixed f g c s := by
  obtain ⟨he,ht⟩ := res_moments f g c
  have hn : ‖res f g c‖ = √s := by rw [← a.res_norm,Real.sqrt_sq (norm_nonneg _)]
  unfold Bounds at h
  rw [he,ht,a.res_norm,hn] at h
  exact ⟨fun _ => h.1,fun _ => h.2⟩

theorem quad_of_expansion {g v : H} {ι : Type*} {n l : ι → ℕ} {p : ι → ℝ}
    (ha : ∀ i, Spectrum.Allowed (n i) (l i)) (hp : ∀ i, 0 ≤ p i)
    (hm : HasSum p (‖v‖^2)) (hA : quad g v =
      (∑' i, Spectrum.coeff (n i) (l i)*p i)*constant) :
    quad g v ≤ 4656/10000*‖v‖^2*constant :=
  hA.trans_le (mul_le_mul_of_nonneg_right (Spectrum.weighted_tsum ha hp hm).2 constant_pos.le)

end Strichartz.Free.Gauss
