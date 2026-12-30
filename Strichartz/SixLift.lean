module

public import Strichartz.SixMatch
import all Strichartz.SixMatch
public import Strichartz.SixPush
import all Strichartz.SixPush
public import Strichartz.SixDensity
import all Strichartz.SixDensity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The center and relative coordinate map is an isometry onto the
closed span used to define the collision projection. -/
noncomputable section
open MeasureTheory Real Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six

def J (n : ℕ) (x : (stack (n+2)).α) := coord ((n:ℝ)+3) ((stack (n+2)).moment x)

theorem J_pres (n : ℕ) :
    MeasurePreserving (J n) (stack (n+2)).μ (V.prod (law (n+1))) := by
  have h := push (n+1)
  rw [Nat.cast_succ,show (n:ℝ)+1+2 = (n:ℝ)+3 by ring] at h
  exact h

theorem rho_ae (n : ℕ) : ∀ᵐ s ∂Radial.halfLine, 0 < rho n s :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => rho_pos _ hs

def embed (n : ℕ) : Radial.Full →ₗᵢ[ℂ] (stack (n+2)).Space :=
  lift _ (rho_continuous (n+1)).measurable (rho_ae _) (J_pres n)

theorem embed_mem (n : ℕ) (F : Radial.Full) : embed n F ∈ hull (stack (n+2)).atoms := by
  let f := fun z : Plane₂ × ℝ => (↑√(rho (n+1) z.2):ℂ)⁻¹ * F z
  have hf : Measurable f :=
    ((rho_continuous _).measurable.comp measurable_snd).sqrt.complex_ofReal.inv.mul
      (Lp.stronglyMeasurable F).measurable
  exact (stack (n+2)).invariant (hf.comp (coord_cont _).measurable)
    (lift_ae _ (rho_continuous (n+1)).measurable (rho_ae _) (J_pres n) F)

theorem embed_onto (n : ℕ) (g : PlaneH) :
    ∃ F, embed n F = (stack (n+2)).projected g := by
  have hr := (embed n).isometry.isUniformInducing.isComplete_range.isClosed
  suffices hull (stack (n+2)).atoms ≤ LinearMap.range (embed n).toLinearMap from
    this ((stack (n+2)).projected_mem g)
  apply hull_le hr
  rintro _ ⟨b,rfl⟩
  let f := fun z : Plane₂ × ℝ => gaussianChar b (combine ((n:ℝ)+3) z.1 z.2)
  have hf : Measurable f := (continuous_gaussianChar b).measurable.comp (by
    unfold combine; fun_prop)
  apply mem_range_lift _ (rho_continuous (n+1)).measurable (rho_ae _) (J_pres n) hf
  filter_upwards [(stack (n+2)).factored b] with x hx
  unfold f J
  rw [recover (by positivity : 0 < (n:ℝ)+3),hx]

theorem embed_test (n : ℕ) {t : ℝ × ℝ} (ht : 0 < t.1) (p : PhaseSpace) (i : Fin 4) :
    embed n (test n t p i) = insertTest (n+2) t p i := by
  apply Lp.ext
  have h := lift_quasi _ (rho_continuous (n+1)).measurable (J_pres n)
  filter_upwards [QuasiMeasurePreserving.ae h (test_ae n ht p i),
    lift_ae _ (rho_continuous (n+1)).measurable (rho_ae _) (J_pres n) (test n t p i),
    insert_ae (n+2) ht p i,
    QuasiMeasurePreserving.ae h (Measure.quasiMeasurePreserving_snd.ae (rho_ae (n+1)))]
    with x h₁ h₂ h₃ hs
  have hpos : (↑√(rho (n+1) (J n x).2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hs).ne'
  unfold embed
  rw [h₂,h₁,inv_mul_cancel_left₀ hpos,h₃]
  unfold J
  rw [recover (by positivity : 0 < (n:ℝ)+3)]

end Strichartz.Free.Stability.Six
