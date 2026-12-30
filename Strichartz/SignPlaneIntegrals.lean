module

public import Strichartz.SignPlaneLaguerre
import all Strichartz.SignPlaneLaguerre
public import Strichartz.SignPlaneSum
import all Strichartz.SignPlaneSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Evaluation of the squared modulus of every radial sum after Hermite
diagonal restriction. The alternating signs belong to the input coefficients. -/
noncomputable section
open MeasureTheory Finset Real
open scoped ComplexConjugate
namespace Strichartz.Projection.Schur.Planar

theorem mode_int {p : ℝ} (hp : p ≤ 1) (l i j : ℕ) :
    Integrable (fun x => mode l i ((1-p)*x) * mode l j ((1-p)*x)) law := by
  refine Integrable.congr ?_ (mode_product hp l i j).symm
  exact ((int_dilate p l i j).const_mul _).div_const _

def radial (d : Block) (x : ℝ) :=
  ∑ i ∈ range (d.n+1), (↑(√(b (d.n-i)) * mode d.l i ((1-q)*x)):ℂ) * d.a i

def diagonal (l i : ℕ) := ∫ x, mode l i ((1-y)*x)^2 ∂law

theorem diagonal_eq (l i : ℕ) : diagonal l i = entry y l i i := by
  unfold diagonal
  simp_rw [sq]
  rw [integral_mode (by norm_num [y]),V_diag]

private def cross (d : Block) (i j : ℕ) (x : ℝ) :=
  (√(b (d.n-i) * b (d.n-j)) * (conj (d.a i) * d.a j).re) *
     (mode d.l i ((1-q)*x) * mode d.l j ((1-q)*x))

private theorem cross_int (d : Block) (i j : ℕ) : Integrable (cross d i j) law :=
  (mode_int (by norm_num [q] : q ≤ 1) d.l i j).const_mul _

private theorem cross_eq (d : Block) (x : ℝ) :
    ‖radial d x‖^2 = ∑ i ∈ range (d.n+1), ∑ j ∈ range (d.n+1), cross d i j x := by
  have he (a : ℂ) : ‖a‖^2 = (conj a * a).re := by
    simp [Complex.sq_norm,Complex.normSq_apply]
  rw [he,radial,map_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum,map_mul,Complex.conj_ofReal]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [cross,sqrt_mul (b_pos _).le]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem radial_int (d : Block) : Integrable (fun x => ‖radial d x‖^2) law := by
  simp_rw [cross_eq]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => cross_int d i j

theorem radial_form (d : Block) :
    (∫ x, ‖radial d x‖^2 ∂law) = form d.n d.l d.a := by
  simp_rw [cross_eq]
  rw [form,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => cross_int d i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => cross_int d i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold cross
  rw [integral_const_mul,integral_mode (by norm_num [q]),U]
  ring

theorem radial_bound (d : Block) :
    m * (∫ x, ‖radial d x‖^2 ∂law) - (m+s-Q) * d.zero ≤ d.pay := by
  rw [radial_form]
  exact d.bound

end Strichartz.Projection.Schur.Planar
