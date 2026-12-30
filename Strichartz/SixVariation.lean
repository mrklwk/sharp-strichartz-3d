module

public import Strichartz.SixCoordinates
import all Strichartz.SixCoordinates
public import Strichartz.SixCenterTest
import all Strichartz.SixCenterTest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! One insertion into an arbitrary tensor power. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open ProductL2 Strichartz.Free.Six

def variation (g h : PlaneH) : (n : ℕ) → (stack n).Space
  | 0 => h
  | n+1 => tensor h ((stack n).pure g) + tensor g (variation g h n)

theorem variation_pair (n : ℕ) (g h f : PlaneH) :
    ⟪variation g h n,(stack n).pure f⟫_ℂ =
      ((n:ℂ)+1)*⟪h,f⟫_ℂ*⟪g,f⟫_ℂ^n := by
  induction n with
  | zero =>
    change ⟪h,f⟫_ℂ = _
    simp
  | succ n ih =>
    change ⟪tensor h ((stack n).pure g) + tensor g (variation g h n),
      tensor f ((stack n).pure f)⟫_ℂ = _
    rw [inner_add_left,inner_tensor,inner_tensor,gram,ih,pow_succ]
    push_cast
    ring

def distSq (k : ℝ) (M : Phase) (y : Plane₂) :=
  energy M - 2*⟪M.ofLp.1,y⟫_ℝ + k*‖y‖^2

def body (k : ℕ) (t : ℝ × ℝ) (p : PhaseSpace) (M : Phase) :=
  (↑√(t.1/π):ℂ)^k * modulate p.2 M.ofLp.1 *
    Complex.exp (-Strichartz.Free.Six.width t*↑(distSq k M p.1)/2)

def grad (i : Fin 4) (k : ℝ) (t : ℝ × ℝ) (p : PhaseSpace) (M : Phase) : ℂ :=
  if i = 1 then ↑(√(2*t.1)*(M.ofLp.1-k • p.1).ofLp.1)
  else if i = 2 then ↑(√(2*t.1)*(M.ofLp.1-k • p.1).ofLp.2)
  else ↑(k-t.1*distSq k M p.1)

theorem dist_one (x y : Plane₂) : distSq 1 (momentum x) y = ‖x-y‖^2 := by
  rw [distSq,energy_single,norm_sub_sq_real,one_mul]
  rfl

theorem dist_add (k : ℝ) (M : Phase) (x y : Plane₂) :
    distSq (k+1) (momentum x+M) y = distSq 1 (momentum x) y + distSq k M y := by
  unfold distSq
  rw [energy_add,energy_single,WithLp.ofLp_add,Prod.fst_add,inner_add_left]
  ring


theorem body_add (k : ℕ) (t : ℝ × ℝ) (p : PhaseSpace) (M : Phase) (x : Plane₂) :
    body (k+1) t p (momentum x+M) = body 1 t p (momentum x) * body k t p M := by
  simp only [body,Nat.cast_add,Nat.cast_one,dist_add,modulate,WithLp.ofLp_add,Prod.fst_add,
    inner_add_left,Complex.ofReal_add,mul_add,Complex.exp_add,add_mul,add_div,pow_succ]
  ring

theorem grad_add (i : Fin 4) (k : ℝ) (t : ℝ × ℝ) (p : PhaseSpace) (M : Phase) (x : Plane₂) :
    grad i (k+1) t p (momentum x+M) = grad i 1 t p (momentum x) + grad i k t p M := by
  have he : (momentum x + M).ofLp.1 - (k+1) • p.1 =
      ((momentum x).ofLp.1- (1:ℝ) • p.1) + (M.ofLp.1 - k • p.1) := by
    rw [WithLp.ofLp_add,Prod.fst_add,add_smul]
    abel
  unfold grad
  rw [he,dist_add,WithLp.ofLp_add,Prod.fst_add,Prod.snd_add]
  split_ifs <;> push_cast <;> ring

theorem single {t : ℝ × ℝ} (ht : 0 < t.1) (p : PhaseSpace) (i : Fin 4) (hi : i ≠ 0) :
    ∀ᵐ x ∂V, family t p 0 x = body 1 t p (momentum x) ∧
      family t p i x = grad i 1 t p (momentum x)*body 1 t p (momentum x) := by
  rw [family_eq ht,family_eq ht]
  filter_upwards [Strichartz.Free.Six.wave_ae (a := Strichartz.Free.Six.width t) (by rwa [width_re]) p] with x hx
  have hg : Strichartz.Free.Six.wave (a := Strichartz.Free.Six.width t) (by rwa [width_re]) p 0 x = body 1 t p (momentum x) := by
    rw [hx.1,Strichartz.Free.Six.gaussian,body,width_re,Nat.cast_one,dist_one,Complex.ofReal_pow,pow_one]
    change modulate p.2 x * _ = _ * modulate p.2 x * _
    ring
  refine ⟨hg,?_⟩
  rw [← hg]
  simp only [width_re] at hx
  fin_cases i
  · exact (hi rfl).elim
  · simpa [grad,momentum] using hx.2.1
  · simpa [grad,momentum] using hx.2.2.1
  · simpa [grad,dist_one] using hx.2.2.2

