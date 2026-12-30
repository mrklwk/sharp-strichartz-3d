module

public import Strichartz.SixCenterWindows
import all Strichartz.SixCenterWindows

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The four shifted Gaussian center windows and their frame constants -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Six

variable {a : ℂ} (ha : 0 < a.re)

def wave (ha : 0 < a.re) (p : PhaseSpace) (i : Fin 4) := displaced p (windows ha i)

theorem wave_orthonormal (p : PhaseSpace) : Orthonormal ℂ (wave ha p) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [wave,wave,displaced_inner,orthonormal_iff_ite.mp (windows_orthonormal ha)]

theorem wave_ae (p : PhaseSpace) : ∀ᵐ x : Plane₂ ∂volume,
    wave ha p 0 x = modulate p.2 x * gaussian a (x-p.1) ∧
    wave ha p 1 x = ↑(√(2*a.re)*(x-p.1).ofLp.1) * wave ha p 0 x ∧
    wave ha p 2 x = ↑(√(2*a.re)*(x-p.1).ofLp.2) * wave ha p 0 x ∧
    wave ha p 3 x = (1-(↑a.re:ℂ)*(↑‖x-p.1‖:ℂ)^2)*wave ha p 0 x := by
  have h := (measurePreserving_sub_right volume p.1).quasiMeasurePreserving
  filter_upwards [displaced_ae p (windows ha 0),displaced_ae p (windows ha 1),
      displaced_ae p (windows ha 2),displaced_ae p (windows ha 3),
      h.ae (windows_zero ha),h.ae (windows_tangent ha)]
    with x h₀ h₁ h₂ h₃ hx ht
  unfold wave
  rw [h₀,h₁,h₂,h₃,ht.1,ht.2.1,ht.2.2,hx,Gauss.Line.Fock.scale]
  exact ⟨rfl,mul_left_comm _ _ _,mul_left_comm _ _ _,mul_left_comm _ _ _⟩

theorem wave_frame (k : ℝ) (hk : 0 < k) (f : PlaneH) (i : Fin 4) :
    Integrable (fun p : PhaseSpace => ‖⟪wave ha (√k • p) i,f⟫_ℂ‖^2) ∧
    (∫ p : PhaseSpace, ‖⟪wave ha (√k • p) i,f⟫_ℂ‖^2) = ‖f‖^2 / k^2 := by
  simp only [wave,← center_inner]
  exact center_scaled k hk f ((windows_orthonormal ha).norm_eq_one i)

theorem wave_cross (k : ℝ) (hk : 0 < k) (f g : PlaneH) {i j : Fin 4} (hij : i ≠ j) :
    (∫ p : PhaseSpace, ⟪⟪wave ha (√k • p) i,f⟫_ℂ,⟪wave ha (√k • p) j,g⟫_ℂ⟫_ℂ) = 0 := by
  simp only [wave,← center_inner]
  exact center_orthogonal k hk f g ((windows_orthonormal ha).2 hij)

/-- In the radial tangent, `f` and `g` are the two different signals
left after pairing with the basic and tangent relative vectors. -/
theorem wave_radial (k : ℝ) (hk : 0 < k) (f g : PlaneH) :
    Integrable (fun p : PhaseSpace =>
      ‖(⟪wave ha (√k • p) 3,f⟫_ℂ + ⟪wave ha (√k • p) 0,g⟫_ℂ) / (↑√k : ℂ)‖^2) ∧
    (∫ p : PhaseSpace,
      ‖(⟪wave ha (√k • p) 3,f⟫_ℂ + ⟪wave ha (√k • p) 0,g⟫_ℂ) / (↑√k : ℂ)‖^2) =
      (‖f‖^2 + ‖g‖^2) / k^3 := by
  simp only [wave,← center_inner]
  have hw := windows_orthonormal ha
  exact center_radial k hk f g (hw.norm_eq_one 3) (hw.norm_eq_one 0)
    (hw.2 (by decide : (3:Fin 4) ≠ 0))

def width (t : ℝ × ℝ) : ℂ := (t.1:ℂ) + (t.2:ℂ)*Complex.I

@[simp] theorem width_re (t : ℝ × ℝ) : (width t).re = t.1 := by simp [width]

def family (t : ℝ × ℝ) (p : PhaseSpace) (i : Fin 4) : PlaneH :=
  if h : 0 < (width t).re then wave h p i else 0

theorem family_eq {t : ℝ × ℝ} (ht : 0 < t.1) (p : PhaseSpace) (i : Fin 4) :
    family t p i = wave (a := width t) (by rwa [width_re]) p i := by
  rw [family,dif_pos (show 0 < (width t).re by rwa [width_re])]

end Strichartz.Free.Six
