module

public import Strichartz.TripleLimit
import all Strichartz.TripleLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The squared residual in shifted line coordinates, grouped by degree. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.TripleBlock
open Free ProductL2

theorem diagonal {h : ℕ × ℕ → ℝ} {s : ℝ} (hh : HasSum h s) :
    HasSum (fun n => ∑ a ∈ range (n+1), h (a,n-a)) s := by
  have he := (Gauss.Signed.Angular.cart.trans (Equiv.prodComm ℕ ℕ)).hasSum_iff.mpr hh
  apply he.sigma
  intro n
  rw [← Fin.sum_univ_eq_sum_range]
  exact hasSum_fintype _

theorem by_degree {h : ℕ × ℕ × ℕ → ℝ} {s : ℝ} (hh : HasSum h s) (hn : 0 ≤ h) :
    HasSum (fun n => ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), h (a,b,n-a-b)) s := by
  let t := fun i : ℕ × ℕ => ∑ b ∈ range (i.2+1), h (i.1,b,i.2-b)
  let g := fun a : ℕ => ∑' j : ℕ × ℕ, h (a,j)
  have hx (a : ℕ) : HasSum (fun j : ℕ × ℕ => h (a,j)) (g a) :=
    (((summable_prod_of_nonneg (f:=h) hn).mp hh.summable).1 a).hasSum
  have hy (a : ℕ) : HasSum (fun j : ℕ => t (a,j)) (g a) :=
    diagonal (h:=fun j : ℕ × ℕ => h (a,j)) (s:=g a) (hx a)
  have ht : HasSum t s := (sum_prod_iff (f:=t) (g:=g)
    (fun _ => sum_nonneg (fun _ _ => hn _)) hy).mpr (hh.prod_fiberwise hx)
  exact diagonal (h:=t) ht

abbrev Basis₁ := HilbertBasis ℕ ℂ LineH
def scale (i : ℕ) : ℂ := (Real.sqrt i.factorial : ℂ)
def coords (e : Basis₁) (y : TripleH) (a b c : ℕ) : ℂ :=
  ⟪three (e a) (e b) (e c), y⟫_ℂ / (scale a * scale b * scale c)

theorem factor (e : Basis₁) (v : LineH) (a b c : ℕ) :
    coords e (three v v v) a b c = lineCoeff e v a * lineCoeff e v b * lineCoeff e v c := by
  simp only [coords,lineCoeff,scale,three,inner_tensor,div_mul_div_comm,mul_assoc]

theorem residual (e : Basis₁) (v : LineH) (y : TripleH) (a b c : ℕ) :
    ‖⟪three v v v - y, three (e a) (e b) (e c)⟫_ℂ‖^2 =
      ↑(a.factorial*b.factorial*c.factorial) *
      ‖lineCoeff e v a * lineCoeff e v b * lineCoeff e v c - coords e y a b c‖^2 := by
  have np (i : ℕ) : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [← factor,coords,coords,← sub_div,← inner_sub_right,norm_inner_symm, norm_div,div_pow]
  simp only [scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (np _).le,Nat.cast_mul]
  field_simp [np]

theorem expand (e : Basis₁) (v : LineH) (y : TripleH)
    (hy : ∀ n : ℕ, ∃ z : Col n → ℂ, ∀ a b c : ℕ, a+b+c=n →
      coords e y a b c = entry (poly n z) a b c) :
    ∃ q : ∀ n, Col n → ℂ, HasSum (defect (lineCoeff e v) q) (‖three v v v - y‖^2) := by
  choose q hq using hy
  have h := (basis_tight e).tensor_product ((basis_tight e).tensor_product (basis_tight e))
  refine ⟨q,(by_degree (h (three v v v - y)) (fun _ => sq_nonneg _)).congr_fun fun n => ?_⟩
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [mem_range] at ha hb
  exact (congrArg (fun u : ℂ => (↑(a.factorial*b.factorial*(n-a-b).factorial):ℝ) *
    ‖lineCoeff e v a * lineCoeff e v b * lineCoeff e v (n-a-b) - u‖^2)
    (hq n a b (n-a-b) (by omega)).symm).trans (residual e v y _ _ _).symm

end Strichartz.TripleBlock
