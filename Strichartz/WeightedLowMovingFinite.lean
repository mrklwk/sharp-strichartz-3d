module

public import Strichartz.WeightedLowMovingMatrix
import all Strichartz.WeightedLowMovingMatrix
public import Strichartz.SpectralNextTwoSecondLimit
import all Strichartz.SpectralNextTwoSecondLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual finite shifted angular second-moment bound. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open Line.Fock.Basis
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1600000

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

def movingAngularInput {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (D : Finset Sector) (S : Sector → Finset ℕ) (b : Sector → ℕ → ℂ) : PlaneH :=
  ∑ j ∈ D,∑ n ∈ S j,b j n • Angular.mode (shiftedBasis ha c d) (n,j)

theorem shifted_angular_inner {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (m n : Projection.Schur.Mode) :
    ⟪Angular.mode (shiftedBasis ha c d) m,Angular.mode (shiftedBasis ha c d) n⟫_ℂ=
      ⟪w.modes m,w.modes n⟫_ℂ := by
  have he : (⇑(shiftedBasis ha c d))=cartesian 1 (shifted ha c) (shifted ha d) := by
    funext k
    simp only [shiftedBasis,pairBasis_apply,cartesian,one_smul]
  rw [he]
  by_cases hmn : m=n
  · subst n
    by_cases hm : m.2.1=0 ∧ m.2.2=1
    · simp only [Coordinates.modes,Angular.mode,if_pos hm,inner_zero_left]
    · rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
        Angular.occupied_norm _ _ (C:=1) (by simp) m hm]
      have hn : ‖w.modes m‖=1 := Angular.occupied_norm _ _ w.norm m hm
      rw [hn]
  · rw [Angular.orthogonal ha c d (C:=1) (by simp) m n hmn]
    exact (Angular.orthogonal hp.2.1 w.c w.d w.norm m n hmn).symm

theorem moving_angular_norm {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (D : Finset Sector) (S : Sector → Finset ℕ) (b : Sector → ℕ → ℂ) :
    ‖movingAngularInput ha c d D S b‖=‖planarInput w D S b‖ := by
  have he : ⟪movingAngularInput ha c d D S b,movingAngularInput ha c d D S b⟫_ℂ=
      ⟪planarInput w D S b,planarInput w D S b⟫_ℂ := by
    simp only [movingAngularInput,planarInput,angularFinite,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,shifted_angular_inner w ha c d]
  have hr := congrArg Complex.re he
  have hsq : ‖movingAngularInput ha c d D S b‖^2=‖planarInput w D S b‖^2 := by
    calc
      _ = (⟪movingAngularInput ha c d D S b,movingAngularInput ha c d D S b⟫_ℂ).re :=
        norm_sq_eq_re_inner (𝕜:=ℂ) _
      _ = _ := hr
      _ = _ := (norm_sq_eq_re_inner (𝕜:=ℂ) (planarInput w D S b)).symm
  nlinarith only [hsq,norm_nonneg (movingAngularInput ha c d D S b),
    norm_nonneg (planarInput w D S b)]

theorem moving_angular_transport (hc : w.c=0) (hd : w.d=0)
    {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ)
    (D : Finset Sector) (S : Sector → Finset ℕ) (b : Sector → ℕ → ℂ) :
    (5/3:ℂ)*movingForm a c d t (movingAngularInput ha c d D S b)
      (movingAngularInput ha c d D S b)=
    ⟪planarFiniteWave w D S b a t,gaussianAct (planarFiniteWave w D S b a t)⟫_ℂ := by
  rw [planar_finite_wave_degrees w D S b ha t]
  simp only [movingAngularInput,movingForm,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Finset.mul_sum,map_mul,map_pow]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro m hm
  have he := moving_mode_transport w hc hd ha c d t (m,k) (n,j)
  unfold movingForm at he
  dsimp only at he
  linear_combination conj (b k m)*b j n*he

theorem moving_angular_second (hc₀ : w.c=0) (hd₀ : w.d=0)
    {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (D : Finset Sector) (S : Sector → Finset ℕ) (b : Sector → ℕ → ℂ)
    (hD : ∀ j ∈ D,¬(j.1=0 ∧ j.2=1))
    (hb : ∀ j ∈ D,∀ n,2*n+j.1≤2 → b j n=0) :
    movingSecond a c d (movingAngularInput ha c d D S b)≤
      (3/10:ℝ)*‖movingAngularInput ha c d D S b‖^4 := by
  have he (t : ℝ) :
      (5/3:ℝ)*(movingForm a c d t (movingAngularInput ha c d D S b)
        (movingAngularInput ha c d D S b)).re=
      (⟪planarFiniteWave w D S b a t,gaussianAct (planarFiniteWave w D S b a t)⟫_ℂ).re := by
    have h := congrArg Complex.re (moving_angular_transport w hc₀ hd₀ ha c d t D S b)
    norm_num [Complex.mul_re] at h
    exact h
  rw [movingSecond,←integral_const_mul,moving_angular_norm w]
  calc
    _ = ∫ t : ℝ,OscTime.μ a t*
        (⟪planarFiniteWave w D S b a t,gaussianAct (planarFiniteWave w D S b a t)⟫_ℂ).re^2 := by
      apply integral_congr_ae
      filter_upwards with t
      rw [←he]
      ring
    _ ≤ _ := (finite_second_moment w hc₀ hd₀ D S b hD hb ha).2

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
