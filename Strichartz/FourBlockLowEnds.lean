module

public import Strichartz.FourBlockGram
import all Strichartz.FourBlockGram
public import Strichartz.HermiteEndpoints
import all Strichartz.HermiteEndpoints

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact compression of the projection on the two endpoints
of one circular block. The input need only vanish on the rest of its box. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

theorem two_terms {M : Type*} [AddCommMonoid M] {a b : ℕ} (hn : 0 < a+b)
    (f : Index → M) (hz : ∀ i ∈ box a b, i ≠ (0,0) → i ≠ (a,b) → f i = 0) :
    ∑ i ∈ box a b, f i = f (0,0) + f (a,b) := by
  have hs : ({(0,0), (a,b)} : Finset Index) ⊆ box a b := by
    refine insert_subset (by simp [box]) (singleton_subset_iff.mpr (by simp [box]))
  have h : (0,0) ∉ ({(a,b)} : Finset Index) := by
    simp only [mem_singleton,Prod.mk.injEq]
    omega
  rw [← sum_subset hs, sum_insert h, sum_singleton]
  intro i hi hh
  simp only [mem_insert,mem_singleton,not_or] at hh
  exact hz i hi hh.1 hh.2

theorem endpoint_projection {a b : ℕ} (hn : 0 < a+b) (F : Index → ℂ)
    (hz : ∀ i ∈ box a b, i ≠ (0,0) → i ≠ (a,b) → F i = 0) :
    projected a b F = p (a+b) b / 2 * ‖F (0,0) + F (a,b)‖^2 := by
  rw [projected,← edges a b (0,0) (.inl rfl),sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have hh := two_terms hn (fun i => (Z a b i r:ℂ)*F i)
    (fun i hi h0 h1 => by simp only [hz i hi h0 h1,mul_zero])
  rw [hh,Z_edges,← mul_add,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem parallelogram (x y : ℂ) :
    ‖x+y‖^2+‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

theorem endpoint_defect {a b : ℕ} (hn : 0 < a+b) (F : Index → ℂ)
    (hz : ∀ i ∈ box a b, i ≠ (0,0) → i ≠ (a,b) → F i = 0) :
    (∑ i ∈ box a b, ‖F i‖^2) - projected a b F =
      (1-p (a+b) b)*(‖F (0,0)‖^2+‖F (a,b)‖^2)
        + p (a+b) b / 2 * ‖F (0,0) - F (a,b)‖^2 := by
  have hh := two_terms hn (fun i => ‖F i‖^2) (fun i hi h0 h1 => by simp [hz i hi h0 h1])
  rw [hh,endpoint_projection hn F hz]
  linarith only [congrArg (fun y => p (a+b) b*y) (parallelogram (F (0,0)) (F (a,b)))]

end Strichartz.Free.Stability.Hermite.Four
