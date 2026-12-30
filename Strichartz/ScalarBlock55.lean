module

public import Mathlib.Analysis.Real.Sqrt
import all Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import all Mathlib.Algebra.Order.BigOperators.Ring.Finset

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A scalar bound for one distinguished functional and a family of other functionals.
This file does not import the Strichartz project or any of its numerical data. -/
noncomputable section
namespace Strichartz.Free.Stability.ScalarBlock
variable {ι κ : Type*}

def pair (s : Finset ι) (A u v : ι → ℝ) := ∑ i ∈ s, A i * u i * v i

lemma cs (s : Finset ι) (A u v : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ A i) :
    pair s A u v ^ 2 ≤ pair s A u u * pair s A v v := by
  have eq (f g : ι → ℝ) :
      (∑ i ∈ s, (Real.sqrt (A i) * f i) * (Real.sqrt (A i) * g i)) = pair s A f g := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show Real.sqrt (A i) * f i * (Real.sqrt (A i) * g i) =
          Real.sqrt (A i)^2 * f i * g i by ring, Real.sq_sqrt (ha i hi)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (A i) * u i)
    (fun i => Real.sqrt (A i) * v i)
  rw [eq u v] at h
  rw [← eq u u, ← eq v v]
  simpa only [pow_two] using h

lemma shift (s : Finset ι) (A u v h : ι → ℝ) (t : ℝ) :
    pair s A u (fun i => v i - t*h i) = pair s A u v - t * pair s A u h := by
  unfold pair
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma shift2 (s : Finset ι) (A v h : ι → ℝ) (t : ℝ) :
    pair s A (fun i => v i - t*h i) (fun i => v i - t*h i) =
    pair s A v v - 2*t*pair s A h v + t^2*pair s A h h := by
  unfold pair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma one_term (s : Finset ι) (A x h g : ι → ℝ) (p t b : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ A i) (hb : 0 < b) :
    (pair s A g x - t*b*p)^2 / b ≤
      (8/7)*(pair s A g g / b)*pair s A (fun i => x i - t*h i) (fun i => x i - t*h i) +
      8*t^2*((pair s A g h - b*p)^2 / b) := by
  let y := fun i => x i - t*h i
  have eq : pair s A g x - t*b*p = pair s A g y + t*(pair s A g h - b*p) := by
    dsimp [y]; rw [shift]; ring
  rw [eq]
  have step (r w : ℝ) : (r + w)^2 ≤ (8/7)*r^2 + 8*w^2 := by
    linarith only [sq_nonneg (r-7*w)]
  apply le_trans (div_le_div_of_nonneg_right (step _ _) hb.le)
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (cs s A g y ha) (show (0:ℝ) ≤ 8/7 by norm_num)) _) hb.le)
  dsimp [y]
  exact le_of_eq (by ring)

theorem bound (s : Finset ι) (E : Finset κ) (A h : ι → ℝ) (g : κ → ι → ℝ)
    (p b : κ → ℝ) (b₀ : ℝ) (ha : ∀ i ∈ s, 0 ≤ A i) (hb : ∀ e ∈ E, 0 < b e)
    (h₀ : 0 < b₀)
    (trace : ∑ e ∈ E, pair s A (g e) (g e) / b e ≤ 7/8)
    (cost : pair s A h h + 8 * ∑ e ∈ E, (pair s A (g e) h - b e*p e)^2 / b e ≤
      b₀ + ∑ e ∈ E, b e * (p e)^2)
    (x : ι → ℝ) :
    (pair s A h x - ∑ e ∈ E, p e * pair s A (g e) x)^2 / b₀ +
      ∑ e ∈ E, (pair s A (g e) x)^2 / b e ≤ pair s A x x := by
  let f := pair s A h x - ∑ e ∈ E, p e * pair s A (g e) x
  let t := f / b₀
  let y := fun i => x i - t*h i
  have hy : 0 ≤ pair s A y y :=
    Finset.sum_nonneg fun i hi => by
      rw [mul_assoc]
      exact mul_nonneg (ha i hi) (mul_self_nonneg _)
  have hs := Finset.sum_le_sum (s:=E) fun e he =>
    one_term s A x h (g e) (p e) t (b e) ha (hb e he)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have aux := mul_le_mul_of_nonneg_right
    (show (8/7:ℝ)*(∑ e ∈ E, pair s A (g e) (g e) / b e) ≤ 1 by linarith) hy
  have csq := mul_le_mul_of_nonneg_left cost (sq_nonneg t)
  have id : (∑ e ∈ E, (pair s A (g e) x - t*b e*p e)^2 / b e) =
      (∑ e ∈ E, (pair s A (g e) x)^2 / b e) - 2*t*(∑ e ∈ E, p e * pair s A (g e) x) +
      t^2*(∑ e ∈ E, b e * (p e)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hb' := (hb e he).ne'
    field_simp
    ring
  rw [id] at hs
  have eq : f^2 / b₀ = 2*t*f - t^2*b₀ := by
    dsimp [t]; field_simp; ring
  change f^2 / b₀ + _ ≤ _
  rw [eq]
  dsimp [y] at aux
  rw [shift2] at hs aux
  change 2*t*(pair s A h x - ∑ e ∈ E, p e * pair s A (g e) x) - t^2*b₀ + _ ≤ _
  linarith only [hs, aux, csq]

/-- The form used for a block. The A's are the dual weights, so the input
for bound is u i * μ i / A i. The b's include the squared scale of the
integer arrays. The represented functionals may be specified on a subspace. -/
theorem block (s : Finset ι) (E : Finset κ) (μ A h : ι → ℝ) (g : κ → ι → ℝ)
    (p b : κ → ℝ) (b₀ : ℝ) (ha : ∀ i ∈ s, 0 < A i) (hb : ∀ e ∈ E, 0 < b e)
    (h₀ : 0 < b₀)
    (trace : ∑ e ∈ E, pair s A (g e) (g e) / b e ≤ 7/8)
    (cost : pair s A h h + 8 * ∑ e ∈ E, (pair s A (g e) h - b e*p e)^2 / b e ≤
      b₀ + ∑ e ∈ E, b e * (p e)^2)
    (u : ι → ℝ) (f : κ → ℝ) (f₀ : ℝ)
    (main : pair s μ h u = f₀ + ∑ e ∈ E, p e * f e)
    (aux : ∀ e ∈ E, pair s μ (g e) u = f e) :
    f₀^2 / b₀ + ∑ e ∈ E, (f e)^2 / b e ≤ ∑ i ∈ s, (μ i*u i)^2 / A i := by
  let x := fun i => μ i * u i / A i
  have eq (v : ι → ℝ) : pair s A v x = pair s μ v u := by
    unfold pair
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (ha i hi).ne'
    dsimp [x]
    field_simp
  have norm : pair s A x x = ∑ i ∈ s, (μ i*u i)^2 / A i := by
    unfold pair
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (ha i hi).ne'
    dsimp [x]
    field_simp
  have hy (e) (he : e ∈ E) : pair s A (g e) x = f e := (eq _).trans (aux e he)
  have H := bound s E A h g p b b₀ (fun i hi => (ha i hi).le) hb h₀ trace cost x
  have h1 : (∑ e ∈ E, p e * pair s A (g e) x) = ∑ e ∈ E, p e * f e :=
    Finset.sum_congr rfl fun e he => by rw [hy e he]
  have h2 : (∑ e ∈ E, pair s A (g e) x ^ 2 / b e) = ∑ e ∈ E, f e ^ 2 / b e :=
    Finset.sum_congr rfl fun e he => by rw [hy e he]
  rwa [h1, h2, eq h, main, add_sub_cancel_right, norm] at H

/-- The local search arrays may be arbitrary. A reversible stencil
annihilating u does not change the represented functional. -/
theorem local_identity (s : Finset ι) (μ u v q : ι → ℝ) (L : ι → ι → ℝ)
    (bal : ∀ i ∈ s, ∀ j ∈ s, μ i * L i j = μ j * L j i)
    (zero : ∀ j ∈ s, ∑ i ∈ s, L j i * u i = 0) :
    pair s μ (fun i => q i - ∑ j ∈ s, L i j * v j) u = pair s μ q u := by
  have z : (∑ i ∈ s, ∑ j ∈ s, μ i * L i j * v j * u i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    calc
      _ = ∑ i ∈ s, μ j * v j * (L j i * u i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [bal i hi j hj]; ring
      _ = 0 := by rw [← Finset.mul_sum, zero j hj, mul_zero]
  unfold pair
  conv_rhs => rw [← sub_zero (∑ i ∈ s, μ i * q i * u i), ← z]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (fun z => μ i*q i*u i-z) ?_
  exact Finset.sum_congr rfl fun j _ => by ring

#print axioms bound
#print axioms block
#print axioms local_identity
end Strichartz.Free.Stability.ScalarBlock
