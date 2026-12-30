module

public import Strichartz.SixComplete
import all Strichartz.SixComplete
public import Strichartz.SixCenterFull
import all Strichartz.SixCenterFull

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The pointwise identity relating the four center and radial tests
to insertions before passing to the invariant coordinates. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Stability.Six
open ProductL2 Strichartz.Free.Six

theorem grad_combine (t : ℝ × ℝ) (p : PhaseSpace) {k : ℝ} (hk : 0 < k)
    (X : Plane₂) (s : ℝ) :
    grad 1 k t p (combine k X s) = (↑√k:ℂ) * ↑(√(2*t.1)*(X-√k • p.1).ofLp.1) ∧
    grad 2 k t p (combine k X s) = (↑√k:ℂ) * ↑(√(2*t.1)*(X-√k • p.1).ofLp.2) ∧
    grad 3 k t p (combine k X s) =
      (1-(t.1:ℂ)*(↑‖X-√k • p.1‖:ℂ)^2) + ↑(k-1-2*t.1*s) := by
  have h : (combine k X s).ofLp.1-k • p.1 = √k • (X-√k • p.1) := by
    rw [smul_sub,smul_smul,Real.mul_self_sqrt hk.le]
    rfl
  norm_num only [grad,h,dist_combine hk,WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Fin.reduceEq,if_true,if_false]
  push_cast
  exact ⟨by ring,by ring,by ring⟩

theorem family_values {t : ℝ × ℝ} (ht : 0 < t.1) (p : PhaseSpace) :
    ∀ᵐ X ∂V, family t p 0 X = groundAt t p X ∧
      family t p 1 X = ↑(√(2*t.1)*(X-p.1).ofLp.1)*groundAt t p X ∧
      family t p 2 X = ↑(√(2*t.1)*(X-p.1).ofLp.2)*groundAt t p X ∧
      family t p 3 X = (1-(t.1:ℂ)*(↑‖X-p.1‖:ℂ)^2)*groundAt t p X := by
  filter_upwards [Strichartz.Free.Six.wave_ae (a := Strichartz.Free.Six.width t)
    (by rwa [width_re]) p] with X hx
  simp only [width_re] at hx
  simp only [family_eq ht,groundAt,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,and_self]

theorem test_ae (n : ℕ) {t : ℝ × ℝ} (ht : 0 < t.1) (p : PhaseSpace) (i : Fin 4) :
    ∀ᵐ z ∂V.prod Radial.halfLine, test n t p i z =
      (↑√(rho (n+1) z.2):ℂ) * formula (n+2) t p i (combine (n+3) z.1 z.2) := by
  let k := (n:ℝ)+3
  have hk : 0 < k := by unfold k; positivity
  let w := family t (√k • p)
  let r := Radial.packet n 1 0 t.1 t.2
  let d := Radial.packet n (n+2) (-1) t.1 t.2
  let c := (↑√k:ℂ)⁻¹
  change ∀ᵐ z ∂V.prod Radial.halfLine,
    (if i = 3 then c • (tensor (w 3) r + tensor (w 0) d) else tensor (w i) r) z = _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (family_values ht (√k • p)),
    Measure.quasiMeasurePreserving_snd.ae (Radial.packet_ae n 1 0 t.2 ht),
    Measure.quasiMeasurePreserving_snd.ae (Radial.packet_ae n (n+2) (-1) t.2 ht),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))),
    tensor_ae (w i) r,tensor_ae (w 3) r,tensor_ae (w 0) d,
    Lp.coeFn_smul c (tensor (w 3) r + tensor (w 0) d),
    Lp.coeFn_add (tensor (w 3) r) (tensor (w 0) d)] with z h₁ h₂ h₃ hs h₄ h₅ h₆ h₇ h₈
  have hg := ground_eq n ht p z.1 (Set.mem_Ioi.mp hs)
  have hp := grad_combine t p hk z.1 z.2
  have hn : (↑√k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hk).ne'
  have hh : (↑(n+2:ℕ):ℝ)+1 = k := by unfold k; push_cast; ring
  rw [formula,hh]
  by_cases hi : i = 3
  · subst i
    rw [if_pos rfl,if_neg (by decide : (3:Fin 4) ≠ 0),h₇,Pi.smul_apply,smul_eq_mul,h₈,
      Pi.add_apply,h₅,h₆]
    unfold w r d
    rw [h₁.2.2.2,h₁.1,h₂,h₃,Radial.tangent_atom,hp.2.2,Prod.smul_fst,
      mul_assoc,← mul_assoc (groundAt _ _ _) _ _,mul_comm (groundAt _ _ _) (↑(_ : ℝ) : ℂ),
      mul_assoc]
    unfold c k at *
    rw [hg]
    push_cast
    ring
  · rw [if_neg hi,h₄]
    unfold w r
    rw [h₂]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl|rfl|rfl|rfl
    · rw [if_pos rfl,h₁.1]
      exact hg
    · rw [if_neg (by decide : (1:Fin 4) ≠ 0),h₁.2.1,Prod.smul_fst,hp.1,mul_assoc,hg]
      field_simp
    · rw [if_neg (by decide : (2:Fin 4) ≠ 0),h₁.2.2.1,Prod.smul_fst,hp.2.1,mul_assoc,hg]
      field_simp
    · exact (hi rfl).elim

end Strichartz.Free.Stability.Six
