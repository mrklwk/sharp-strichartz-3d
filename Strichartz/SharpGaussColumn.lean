module

public import Strichartz.SharpGaussBounds
import all Strichartz.SharpGaussBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The distinguished column in the second variation

This version works on the unnormalized residual. In particular there
is no division by the distance to the reference Gaussian.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
namespace Polar
variable {ι : Type*} [Fintype ι] {B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ}
  {v y : ι → ℂ} {r : ℝ}

private theorem parallelogram (u v : ℂ) :
    ‖u+v‖^2 + ‖u-v‖^2 = 2*‖u‖^2 + 2*‖v‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem polarize (hs : ∀ x y, B x y = B y x)
    (hB : ∀ w, r * ‖B w w‖ ≤ ∑ i, ‖w i‖^2) (hr : 0 ≤ r) (x y : ι → ℂ) :
    4*r*‖B x y‖ ≤ 2*(∑ i, ‖x i‖^2) + 2*(∑ i, ‖y i‖^2) := by
  have he : B (x+y) (x+y) - B (x-y) (x-y) = 4 * B x y := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hs y x]
    ring
  have hi := norm_sub_le (B (x+y) (x+y)) (B (x-y) (x-y))
  rw [he,norm_mul,show ‖(4:ℂ)‖=(4:ℝ) by norm_num] at hi
  have hh : (∑ i, ‖(x+y) i‖^2) + (∑ i, ‖(x-y) i‖^2) =
      2*(∑ i, ‖x i‖^2) + 2*(∑ i, ‖y i‖^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => parallelogram (x i) (y i)
  linarith only [hh,hB (x+y),hB (x-y),mul_le_mul_of_nonneg_left hi hr]

theorem column (hs : ∀ x y, B x y = B y x)
    (hB : ∀ w, r * ‖B w w‖ ≤ ∑ i, ‖w i‖^2) (hr : 0 ≤ r)
    (hy : ∑ i, ‖y i‖^2 = 1) (hcol : ∀ x, B x y = ∑ i, x i*v i) :
    r^2 * (∑ i, ‖v i‖^2) ≤ 1 := by
  let x := fun i => star (v i)
  let a := Real.sqrt (∑ i, ‖v i‖^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he : a^2 = ∑ i, ‖v i‖^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h := polarize hs hB hr x ((a:ℂ) • y)
  have hx : ∑ i, ‖x i‖^2 = a^2 := by simp only [x,norm_star,he]
  have hz : ∑ i, ‖((a:ℂ) • y) i‖^2 = a^2 := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,
      mul_pow,← Finset.mul_sum,hy,mul_one]
  have hxy : B x y = ↑(a^2) := by
    rw [hcol,he]
    simp only [x,Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  rw [map_smul,hxy,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,
      Complex.norm_real,Real.norm_of_nonneg (sq_nonneg a),hx,hz] at h
  rw [← he,← mul_pow]
  rcases ha.eq_or_lt with hz₀ | hp
  · rw [← hz₀]
    norm_num
  apply (sq_le_sq₀ (mul_nonneg hr ha) zero_le_one).mpr _ |>.trans (by norm_num)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [h]

theorem column_estimate {g u : H} {P : ℝ} (h : Curvature g u)
    (hs : ∀ x y, B x y = B y x)
    (hrep : ∀ w, ∃ (a b : ℂ) (L : R3 →L[ℝ] ℂ),
      B w w = stat g u a b L 2 ∧
      (∫ x, ‖g x‖^2 * ‖a * (↑‖x‖:ℂ)^2 + L x + b‖^2) ≤ ∑ i, ‖w i‖^2)
    (hy : ∑ i, ‖y i‖^2 = 1) (hcol : ∀ x, B x y = ∑ i, x i*v i)
    (hP : ∑ i, ‖v i‖^2 = 5/3*P) : P ≤ 3/5 := by
  have hq (w) : 1 * ‖B w w‖ ≤ ∑ i, ‖w i‖^2 := by
    obtain ⟨a,b,L,hb,hl⟩ := hrep w
    rw [hb,one_mul]
    exact (h a b L).trans hl
  have hh := column hs hq zero_le_one hy hcol
  rw [hP] at hh
  linarith only [hh]

end Polar
namespace Certificate
open Lens
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p L : ι → ℝ} {Mtx : ι → ι → ℝ}
  {u P : ℝ}

theorem simplex (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i j, (Mtx i j+Mtx j i+L i+L j)/2 ≤ 4459/10000) :
    (∑ i, p i*L i) + (∑ i, ∑ j, p i*p j*Mtx i j) ≤ 4459/10000 := by
  let M (i j : ι) := p i*p j*Mtx i j
  have row (i : ι) : (∑ j, (M i j+M j i+p j*(p i*L i)+p i*(p j*L j))) ≤
      2*(4459/10000)*p i := by
    have hr : ∀ j, M i j+M j i+p j*(p i*L i)+p i*(p j*L j) ≤ 2*(4459/10000)*p i*p j := by
      intro j
      unfold M
      linarith only [mul_le_mul_of_nonneg_left (he i j) (mul_nonneg (hp i) (hp j))]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hr j)
    simpa only [← Finset.mul_sum,hs,mul_one] using h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,mul_one,one_mul] at h
  have hi : (∑ i, ∑ j, M j i) = ∑ i, ∑ j, M i j := Finset.sum_comm
  rw [hi] at h
  unfold M at h
  linarith only [h]

theorem joint {g v : H} (V : κ → ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i j, (Mtx i j+Mtx j i+L i+L j)/2 ≤ 4459/10000)
    (hu : 0 ≤ u) (hu' : u ≤ 86/1000) (hP : P ≤ 3/5)
    (h : 9/8*‖v‖*quad g v + 172/1000*|tri g v| - ‖v‖*constant*u*P +
        ‖v‖^3*constant*(∑ k, (∑ i, V k i*p i)^2) ≤
      ‖v‖^3*constant*((∑ i, p i*L i) + ∑ i, ∑ j, p i*p j*Mtx i j)) :
    9/8*‖v‖*quad g v + 172/1000*|tri g v| ≤
      ‖v‖*(4459/10000*‖v‖^2 + 86/1000*(3/5))*constant := by
  have hg := constant_pos
  have hb := mul_le_mul_of_nonneg_left (simplex hp hs he) (by positivity : 0 ≤ ‖v‖^3*constant)
  have hn : 0 ≤ ∑ k, (∑ i, V k i*p i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : u * P ≤ 86/1000*(3/5) :=
    (mul_le_mul_of_nonneg_left hP hu).trans (mul_le_mul_of_nonneg_right hu' (by norm_num))
  linarith only [h,hb,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ‖v‖*constant),
    mul_nonneg (by positivity : 0 ≤ ‖v‖^3*constant) hn]

end Certificate
end Strichartz.Free.Gauss
