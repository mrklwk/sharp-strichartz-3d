module

public import Strichartz.SixVariation
import all Strichartz.SixVariation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The ground packet and the three normalized symmetric insertions are
functions of total momentum and total energy. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open ProductL2 Strichartz.Free.Six

theorem power_ae (n : ℕ) {t : ℝ × ℝ} (ht : 0 < t.1)
    (p : PhaseSpace) (i : Fin 4) (hi : i ≠ 0) :
    ∀ᵐ x ∂(stack n).μ, (stack n).pure (family t p 0) x = body (n+1) t p ((stack n).moment x) ∧
      variation (family t p 0) (family t p i) n x =
        grad i (n+1) t p ((stack n).moment x)*body (n+1) t p ((stack n).moment x) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add]
    exact single ht p i hi
  | succ n ih =>
    let g := family t p 0
    let h := family t p i
    let q := stack n
    change ∀ᵐ x ∂(V.prod q.μ), tensor g (q.pure g) x = body (n+1+1) t p (momentum x.1+q.moment x.2) ∧
      (tensor h (q.pure g) + tensor g (variation g h n)) x =
        grad i (↑(n+1:ℕ)+1) t p (momentum x.1+q.moment x.2) *
          body (n+1+1) t p (momentum x.1+q.moment x.2)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (single ht p i hi),
      Measure.quasiMeasurePreserving_snd.ae ih,tensor_ae g (q.pure g),tensor_ae h (q.pure g),
      tensor_ae g (variation g h n),Lp.coeFn_add (tensor h (q.pure g)) (tensor g (variation g h n))]
      with x hx hy h₀ h₁ h₂ ha
    dsimp only [g,h,q] at *
    rw [body_add (n+1),grad_add,ha,Pi.add_apply,h₀,h₁,h₂,hx.1,hx.2,hy.1,hy.2]
    push_cast
    exact ⟨rfl,by ring⟩

def insertTest (n : ℕ) (t : ℝ × ℝ) (p : PhaseSpace) (i : Fin 4) : (stack n).Space :=
  if i = 0 then (stack n).pure (family t p 0)
  else (↑√((n:ℝ)+1):ℂ)⁻¹ • variation (family t p 0) (family t p i) n

def formula (n : ℕ) (t : ℝ × ℝ) (p : PhaseSpace) (i : Fin 4) (M : Phase) :=
  if i = 0 then body (n+1) t p M else
    (↑√((n:ℝ)+1):ℂ)⁻¹ * (grad i (n+1) t p M * body (n+1) t p M)

theorem insert_ae (n : ℕ) {t : ℝ × ℝ} (ht : 0 < t.1)
    (p : PhaseSpace) (i : Fin 4) :
    ∀ᵐ x ∂(stack n).μ, insertTest n t p i x = formula n t p i ((stack n).moment x) := by
  unfold insertTest formula
  split_ifs with hi
  · exact (power_ae n ht p 1 (by decide)).mono fun _ h => h.1
  · filter_upwards [power_ae n ht p i hi,
      Lp.coeFn_smul (↑√((n:ℝ)+1):ℂ)⁻¹ (variation (family t p 0) (family t p i) n)] with x hx h
    rw [h,Pi.smul_apply,smul_eq_mul,hx.2]

theorem insert_mem (n : ℕ) {t : ℝ × ℝ} (ht : 0 < t.1)
    (p : PhaseSpace) (i : Fin 4) : insertTest n t p i ∈ hull (stack n).atoms := by
  refine (stack n).invariant (F := formula n t p i) ?_ (insert_ae n ht p i)
  apply Continuous.measurable
  unfold formula body modulate grad distSq energy
  split_ifs <;> fun_prop


theorem insert_squared (n : ℕ) (t : ℝ × ℝ) (p : PhaseSpace) (i : Fin 4) (g : PlaneH) :
    ‖⟪insertTest n t p i,(stack n).pure g⟫_ℂ‖^2 =
      if i = 0 then (‖⟪g,family t p 0⟫_ℂ‖^2)^(n+1)
      else ((n:ℝ)+1)*(‖⟪g,family t p 0⟫_ℂ‖^2)^n*‖⟪g,family t p i⟫_ℂ‖^2 := by
  unfold insertTest
  split_ifs
  · rw [gram,norm_pow,norm_inner_symm,pow_right_comm]
  · rw [inner_smul_left,variation_pair,norm_mul,RCLike.norm_conj,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),norm_mul,norm_mul,norm_pow,
      norm_inner_symm (family t p i) g,norm_inner_symm (family t p 0) g]
    rw [show ((n:ℂ)+1) = ↑((n:ℝ)+1) by push_cast; rfl,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    simp only [mul_pow,inv_pow,sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]
    rw [pow_right_comm ‖⟪g,family t p 0⟫_ℂ‖ n 2]
    field_simp

end Strichartz.Free.Stability.Six
