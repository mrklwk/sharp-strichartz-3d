module

public import Strichartz.WeightedLowAngularTime
import all Strichartz.WeightedLowAngularTime

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonality, mass and regularity of actual finite angular waves. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem angular_finite_norm (S : Finset ℕ) (l : ℕ) (s : Fin 2)
    (hs : ¬(l=0 ∧ s=1)) (c : ℕ → ℂ) :
    ‖angularFinite w S l s c‖^2=∑ i ∈ S,‖c i‖^2 := by
  have he : ⟪angularFinite w S l s c,angularFinite w S l s c⟫_ℂ =
      ∑ i ∈ S,conj (c i)*c i :=
    (radial_modes_orthonormal w l s hs).inner_sum c c S
  have hr := congrArg (fun z : ℂ => RCLike.re z) he
  rw [← norm_sq_eq_re_inner] at hr
  simpa only [RCLike.re_eq_complex_re,Complex.re_sum,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.ofReal_re] using hr

theorem angular_wave_norm (S : Finset ℕ) (l : ℕ) (s : Fin 2)
    (hs : ¬(l=0 ∧ s=1)) (c : ℕ → ℂ) {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    ‖angularWave w S l s c a t‖^2=∑ i ∈ S,‖c i‖^2 := by
  rw [angularWave,angular_finite_norm w S l s hs]
  simp only [norm_mul,norm_pow,OscTime.ρ_norm ha,one_pow,one_mul]

theorem angular_wave_zero (S : Finset ℕ) (l : ℕ) (s : Fin 2)
    (hs : ¬(l=0 ∧ s=1)) (c : ℕ → ℂ) {a : ℂ} (ha : 0<a.re)
    (hc : (∑ i ∈ S,‖c i‖^2)=0) (t : ℝ) : angularWave w S l s c a t=0 := by
  have hn := angular_wave_norm w S l s hs c ha t
  rw [hc] at hn
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

theorem angular_wave_continuous (S : Finset ℕ) (l : ℕ) (s : Fin 2)
    (c : ℕ → ℂ) {a : ℂ} (ha : 0<a.re) : Continuous (angularWave w S l s c a) := by
  have hρ := OscTime.ρ_cont ha
  unfold angularWave angularFinite
  exact continuous_finsetSum S (fun i hi => by fun_prop)

theorem angular_weighted_continuous (S : Finset ℕ) (l : ℕ) (s : Fin 2)
    (c : ℕ → ℂ) {a : ℂ} (ha : 0<a.re) :
    Continuous (fun t => (⟪angularWave w S l s c a t,
      gaussianAct (angularWave w S l s c a t)⟫_ℂ).re) := by
  exact Complex.continuous_re.comp ((angular_wave_continuous w S l s c ha).inner
    (gaussianAct.continuous.comp (angular_wave_continuous w S l s c ha)))

theorem angular_finite_cross (hc : w.c=0) (hd : w.d=0)
    (S T : Finset ℕ) (l k : ℕ) (s t : Fin 2)
    (hs : ¬(l=0 ∧ s=1)) (ht : ¬(k=0 ∧ t=1)) (hne : (l,s)≠(k,t))
    (c d : ℕ → ℂ) :
    ⟪angularFinite w S l s c,gaussianAct (angularFinite w T k t d)⟫_ℂ=0 := by
  have he : ¬(l=k ∧ s=t) := fun h => hne (Prod.ext h.1 h.2)
  unfold angularFinite
  rw [sum_inner]
  simp only [map_sum,map_smul,inner_sum,inner_smul_left,inner_smul_right]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [gaussian_modes_entry w hc hd i l j k s t hs ht,if_neg he,mul_zero,mul_zero]

theorem angular_finite_orthogonal
    (S T : Finset ℕ) (l k : ℕ) (s t : Fin 2) (hne : (l,s)≠(k,t)) (c d : ℕ → ℂ) :
    ⟪angularFinite w S l s c,angularFinite w T k t d⟫_ℂ=0 := by
  unfold angularFinite
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have he : ⟪w.modes (i,l,s),w.modes (j,k,t)⟫_ℂ=0 :=
    Angular.orthogonal hp.2.1 w.c w.d w.norm (i,l,s) (j,k,t)
      (fun h => hne (congrArg Prod.snd h))
  rw [he,mul_zero,mul_zero]

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
