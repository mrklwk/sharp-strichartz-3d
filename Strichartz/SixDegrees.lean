module

public import Strichartz.SixSpan
import all Strichartz.SixSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A triangular self-adjoint form, with arbitrary multiplicities and
no choice of a polynomial basis in an individual degree. -/
noncomputable section
open Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (e : ℕ → Set E)

def upto (n : ℕ) := {x | ∃ i ≤ n, x ∈ e i}
def allTests := {x | ∃ i, x ∈ e i}

theorem upto_le {n m : ℕ} (h : n ≤ m) : hull (upto e n) ≤ hull (upto e m) := by
  apply hull_mono
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,hi.trans h,hx⟩

theorem upto_all (n : ℕ) : hull (upto e n) ≤ hull (allTests e) := by
  apply hull_mono
  rintro x ⟨i,_,hx⟩
  exact ⟨i,hx⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem upto_zero : upto e 0 = e 0 := by
  ext x
  simp [upto]

theorem all_of_upto {P : E → Prop} (hc : IsClosed {x | P x})
    (hp : ∀ n x, x ∈ hull (upto e n) → P x) {x : E} (hx : x ∈ hull (allTests e)) :
    P x := by
  refine closure_minimal (s := (span ℂ (allTests e) : Set E)) ?_ hc hx
  intro y hy
  suffices ∃ n, y ∈ hull (upto e n) by
    obtain ⟨n,hn⟩ := this
    exact hp n y hn
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,hn⟩ := hz
    exact ⟨n,generator ⟨n,le_rfl,hn⟩⟩
  | zero => exact ⟨0,zero_mem _⟩
  | smul a z _ h =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,smul_mem _ a hn⟩
  | add z w _ _ hz hw =>
    obtain ⟨n,hn⟩ := hz
    obtain ⟨m,hm⟩ := hw
    exact ⟨max n m,(hull (upto e (max n m))).add_mem (upto_le e (le_max_left n m) hn) (upto_le e (le_max_right n m) hm)⟩

variable (T : E →ₗᵢ[ℂ] E) (c : ℕ → ℝ)

/-- It suffices to test against vectors orthogonal to all earlier labels. -/
def Triangular : Prop :=
  ∀ i x, x ∈ hull (allTests e) → (∀ j < i, ∀ y ∈ e j, ⟪x,y⟫_ℂ = 0) →
    ∀ y ∈ e i, ⟪x,T y⟫_ℂ = (c i : ℂ)*⟪x,y⟫_ℂ

theorem row (h : Triangular e T c) {n : ℕ} {x : E}
    (hx : x ∈ hull (allTests e)) (ho : x ∈ (hull (upto e n))ᗮ)
    {y : E} (hy : y ∈ hull (upto e (n+1))) :
    ⟪x,T y⟫_ℂ = (c (n+1) : ℂ)*⟪x,y⟫_ℂ := by
  have hl (j : ℕ) (hj : j < n+1) (z : E) (hz : z ∈ e j) : ⟪x,z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp ho z
      (generator ⟨j,Nat.le_of_lt_succ hj,hz⟩))
  refine extend (P := fun z => ⟪x,T z⟫_ℂ = (c (n+1) : ℂ)*⟪x,z⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_ hy
  · rintro z ⟨j,hj,hz⟩
    rcases hj.eq_or_lt with rfl|hj'
    · exact h _ x hx hl z hz
    · rw [h j x hx (fun i hi => hl i (hi.trans hj')) z hz,hl j hj' z hz,mul_zero,mul_zero]
  · intro u v hu hv
    rw [map_add,inner_add_right,inner_add_right,hu,hv,mul_add]
  · intro a u hu
    rw [map_smul,inner_smul_right,inner_smul_right,hu,mul_left_comm]

variable [CompleteSpace E]

theorem form_bound (h : Triangular e T c) (ht : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    {u : ℝ} (hu : ∀ i : ℕ, 0 < i → c i ≤ u)
    {x : E} (hx : x ∈ hull (allTests e)) :
    (⟪x,T x⟫_ℂ).re ≤ ‖(hull (e 0)).starProjection x‖^2 +
      u*(‖x‖^2-‖(hull (e 0)).starProjection x‖^2) := by
  refine all_of_upto e (P := fun z => (⟪z,T z⟫_ℂ).re ≤ ‖(hull (e 0)).starProjection z‖^2 +
    u*(‖z‖^2-‖(hull (e 0)).starProjection z‖^2))
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ hx
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [upto_zero] at hz
    rw [starProjection_eq_self_iff.mpr hz,sub_self,mul_zero,add_zero,sq]
    have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) z (T z))
    rwa [T.norm_map] at hb
  | succ n ih =>
    intro z hz
    let W := hull (upto e n)
    let y := W.starProjection z
    let v := z-y
    have hy : y ∈ W := starProjection_apply_mem W z
    have hv : v ∈ Wᗮ := sub_starProjection_mem_orthogonal _
    have hy' : y ∈ hull (upto e (n+1)) := upto_le e (Nat.le_succ n) hy
    have hv' := (hull (upto e (n+1))).sub_mem hz hy'
    have hr {b : E} (hb : b ∈ hull (upto e (n+1))) : ⟪v,T b⟫_ℂ = (c (n+1) : ℂ)*⟪v,b⟫_ℂ := row e T c h (upto_all e _ hv') hv hb
    have ho : ⟪y,v⟫_ℂ = 0 := (mem_orthogonal _ _).mp hv y hy
    have h₁ : ⟪v,T y⟫_ℂ = 0 := by rw [hr hy',inner_eq_zero_symm.mp ho,mul_zero]
    have h₂ : ⟪y,T v⟫_ℂ = 0 := by rw [← ht,inner_eq_zero_symm.mpr h₁]
    have he : (⟪v,T v⟫_ℂ).re = c (n+1)*‖v‖^2 := by
      rw [hr hv' ,inner_self_eq_norm_sq_to_K]
      change ((c (n+1) : ℂ)*(↑‖v‖ : ℂ)^2).re = _
      rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    have hnorm : ‖v‖^2 = ‖z‖^2 - ‖y‖^2 := by
      have hvy : ⟪z,y⟫_ℂ = ⟪y,y⟫_ℂ := by
        have hh := inner_eq_zero_symm.mp ho
        rw [show v = z-y from rfl,inner_sub_left,sub_eq_zero] at hh
        exact hh
      rw [show v = z-y from rfl,norm_sub_sq (𝕜 := ℂ),hvy,inner_self_eq_norm_sq]
      ring
    have hproj : (hull (e 0)).starProjection z = (hull (e 0)).starProjection y := by
      rw [← sub_eq_zero,← map_sub,starProjection_apply_eq_zero_iff]
      rw [← upto_zero e]
      exact (Submodule.orthogonal_le (upto_le e (Nat.zero_le n))) hv
    have hz' : (⟪z,T z⟫_ℂ).re = (⟪y,T y⟫_ℂ).re + c (n+1)*‖v‖^2 := by
      have eq : z = y+v := (by unfold v; abel)
      conv_lhs => rw [eq,map_add,inner_add_left,inner_add_right,inner_add_right,h₁,h₂,
        zero_add,add_zero,Complex.add_re,he]
    rw [hz',hproj]
    linarith only [ih y hy,mul_le_mul_of_nonneg_right (hu (n+1) (Nat.succ_pos n)) (sq_nonneg ‖v‖),
      congrArg (fun t => u*t) hnorm]

end Strichartz.Free.Stability.Six
