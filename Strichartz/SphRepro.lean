module

public import Strichartz.SphBase
import all Strichartz.SphBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonality and the exact reproducing constant for the spherical
average. We polarize its power moments in an auxiliary scalar variable,
and project in the first parameter to eliminate all traces. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

/-- Projection commutes with a linear functional in the other variable,
because the power kernel has finite rank. -/
private theorem project_mean (μ : SphereMean) (a : ℕ) (v : V) (x : R3) :
    project a (a/2) (fun z => μ.m (P a z * v)) x = μ.m (harmonic a x * v) := by
  obtain ⟨ι,hi,F,hf⟩ := gramP a
  let f : ι → V := fun i z => F z i
  have hp (z : R3) : P a z = ∑ i, f i z • f i := by
    ext w
    rw [hf,Finset.sum_apply]
    rfl
  have hm (c : ι → ℝ) :
      μ.m ((∑ i, c i • f i) * v) = ∑ i, c i * μ.m (f i * v) := by
    simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  have h₁ : (fun z => μ.m (P a z * v)) = ∑ i, μ.m (f i * v) • f i := by
    ext z
    rw [hp,hm,Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have h₂ : harmonic a x = ∑ i, project a (a/2) (f i) x • f i := by
    ext z
    rw [harmonic_comm,← projection,hp,map_sum,Finset.sum_apply,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm (f _ z)]
  rw [h₁,map_sum,Finset.sum_apply,h₂,hm]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm (μ.m _)]

private theorem kill_trace (d k n : ℕ) (y : R3) (hn : n+1 ≤ k) :
    project d k (U (n+1) (harmonic (d-2*(n+1)) y)) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [project_succ,harmonic_hom _ _ (n+1),D_harmonic,map_zero,zero_add,map_smul]
    by_cases h : n = k
    · subst n
      rw [inv_smul_smul₀ (eig_pos k _).ne',sub_self]
    · rw [ih (by omega),smul_zero,smul_zero,sub_zero]

private theorem kill_radial (a j k : ℕ) (y : R3) (ha : 2*(j+1)+k = a) :
    project a (a/2) (U (j+1) (fun x => ⟪x,y⟫_ℝ^k)) = 0 := by
  suffices h : project a (a/2) (U (j+1) (P k y)) = 0 by
    rw [P,map_smul,map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by unfold g; positivity)
  rw [expand,map_sum,map_sum]
  apply sum_eq_zero
  intro n hn
  rw [mem_range] at hn
  rw [Z,map_smul,map_smul,← U_add,show j+1+n = j+n+1 by omega,
    show k-2*n = a-2*(j+n+1) by omega,kill_trace a (a/2) (j+n) y (by omega),smul_zero]

private def coeffFn (a : ℕ) := (Polynomial.lcoeff ℝ a).comp recover.choose

open Polynomial in
private theorem coeff_monomial (a i : ℕ) (c : ℝ) :
    coeffFn a (fun t => c * t^i) = if i = a then c else 0 := by
    have h (p : ℝ[X]) : coeffFn a (fun t => p.eval t) = p.coeff a := by
      change (lcoeff ℝ a) ((recover.choose ∘ₗ realize) p) = _
      rw [recover.choose_spec]
      rfl
    have hh := h (C c * X^i)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero] at hh
    simpa only [eq_comm] using hh

private theorem coeff_polar (μ : SphereMean) (a b : ℕ) (x y : R3) :
    coeffFn a (fun t => μ.m (P (a+b) (t • x+y))) = μ.m (P a x * P b y) := by
  have h (t : ℝ) : P (a+b) (t • x+y) =
      ∑ i ∈ range (a+b+1), t^i • (P i x * P (a+b-i) y) := by
    ext z
    simp only [P,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      inner_add_right,real_inner_smul_right,← power_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow]
    ring
  have h' : (fun t : ℝ => μ.m (P (a+b) (t • x+y))) =
      ∑ i ∈ range (a+b+1), fun t => μ.m (P i x * P (a+b-i) y)*t^i := by
    ext t
    rw [h,map_sum,Finset.sum_apply]
    simp only [map_smul,smul_eq_mul,mul_comm (t^_)]
  rw [h',map_sum]
  simp only [coeff_monomial,sum_ite_eq',mem_range,if_pos (by omega : a < a+b+1),
    Nat.add_sub_cancel_left]

private def radialCoef (m j k : ℕ) (y : R3) : ℝ :=
  m.choose j * ((m-j).choose k:ℝ) * 2^k * R y^(m-j-k)

private theorem expand_radial (m : ℕ) (x y : R3) (t : ℝ) :
    R (t • x+y)^m = ∑ j ∈ range (m+1), ∑ k ∈ range (m-j+1),
      radialCoef m j k y * (R x^j * ⟪x,y⟫_ℝ^k) * t^(2*j+k) := by
  have hr : R (t • x+y) = R x*t^2 + (2*⟪x,y⟫_ℝ*t + R y) := by
    simp only [R,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm y x]
    ring
  rw [hr,add_pow]
  apply sum_congr rfl
  intro j _
  rw [add_pow,mul_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [radialCoef,mul_pow,pow_add,pow_mul]
  ring

private theorem coeff_radial (a m : ℕ) (y : R3) :
    (fun x : R3 => coeffFn a (fun t => R (t • x+y)^m)) =
    ∑ j ∈ range (m+1), ∑ k ∈ range (m-j+1), if 2*j+k = a then
      radialCoef m j k y • U j (fun x => ⟪x,y⟫_ℝ^k) else 0 := by
  ext x
  have he : (fun t : ℝ => R (t • x+y)^m) =
      ∑ j ∈ range (m+1), ∑ k ∈ range (m-j+1), fun t =>
        radialCoef m j k y * (R x^j * ⟪x,y⟫_ℝ^k) * t^(2*j+k) := by
    ext t
    simp only [Finset.sum_apply,expand_radial]
  rw [he]
  simp only [map_sum,coeff_monomial,Finset.sum_apply,ite_apply,Pi.zero_apply]
  rfl

private theorem project_radial (a m : ℕ) (hm : m ≤ a) (y : R3) :
    project a (a/2) (fun x : R3 => coeffFn a (fun t => R (t • x+y)^m)) =
    if a = m then (2^a / g a) • harmonic a y else 0 := by
  rw [coeff_radial,sum_range_succ',map_add,map_sum]
  have h (j : ℕ) :
      project a (a/2) (∑ k ∈ range (m-(j+1)+1), if 2*(j+1)+k = a then
        radialCoef m (j+1) k y • U (j+1) (fun x => ⟪x,y⟫_ℝ^k) else 0) = 0 := by
    rw [map_sum]
    apply sum_eq_zero
    intro k _
    split
    · rename_i hh
      rw [map_smul,kill_radial a j k y hh,smul_zero]
    · rw [map_zero]
  rw [sum_eq_zero (fun j _ => h j),zero_add]
  simp only [Nat.sub_zero,Nat.mul_zero,zero_add,U_zero,sum_ite_eq',mem_range]
  by_cases ha : a = m
  · subst m
    rw [if_pos (by omega : a < a+1),if_pos rfl,← projection,P,map_smul,map_smul,smul_smul]
    have hg : g a ≠ 0 := by unfold g; positivity
    simp [radialCoef,div_mul_cancel₀ _ hg]
  · rw [if_neg (by omega : ¬a < m+1),map_zero,if_neg ha]

private theorem sphWt_factor (a : ℕ) :
    (1/4:ℝ)^a / ((a+a+1).factorial:ℝ) * (2^a / g a) = sphWt a := by
  unfold g sphWt
  rw [two_mul,show (1/4:ℝ)=(1/2)/2 by norm_num,div_pow]
  field_simp

/-- The projected moment can only see the top cross term. -/
theorem sph_power (μ : SphereMean) (a b : ℕ) (hb : b ≤ a) (x y : R3) :
    μ.m (harmonic a x * P b y) =
      if a = b then sphWt a * harmonic a x y else 0 := by
  rw [← project_mean]
  have h (z : R3) : μ.m (P a z * P b y) =
      if (a+b)%2 = 0 then
        (1/4:ℝ)^((a+b)/2) / ((a+b+1).factorial:ℝ) *
          coeffFn a (fun t => R (t • z+y)^((a+b)/2))
      else 0 := by
    rw [← coeff_polar]
    simp only [μ.power]
    split
    · rw [← smul_eq_mul,← map_smul]
      rfl
    · exact map_zero (coeffFn a)
  by_cases he : (a+b)%2=0
  · have hh : (fun z => μ.m (P a z * P b y)) =
        ((1/4:ℝ)^((a+b)/2) / ((a+b+1).factorial:ℝ)) •
          (fun z => coeffFn a (fun t => R (t • z+y)^((a+b)/2))) := by
      ext z
      rw [h,if_pos he]
      rfl
    rw [hh,map_smul,project_radial _ _ (by omega)]
    by_cases hab : a = b
    · subst b
      rw [show (a+a)/2 = a by omega,if_pos rfl,if_pos rfl,smul_smul,sphWt_factor,
        Pi.smul_apply,smul_eq_mul,harmonic_comm]
    · rw [if_neg (by omega : a ≠ (a+b)/2),if_neg hab,smul_zero,Pi.zero_apply]
  · have hh : (fun z => μ.m (P a z * P b y)) = 0 := by
      ext z
      rw [h,if_neg he]
      rfl
    rw [hh,map_zero,Pi.zero_apply,if_neg (by omega : a ≠ b)]

private theorem sph_repro_ge (μ : SphereMean) (a b : ℕ) (hb : b ≤ a) (x y : R3) :
    μ.m (harmonic a x * harmonic b y) =
      if a = b then sphWt a * harmonic a x y else 0 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [rec_harmonic b y,mul_sub,map_sub,sph_power μ a b hb,mul_sum,map_sum]
    suffices h : (∑ n ∈ range (b/2), μ.m (harmonic a x * Z (n+1) (b-2*(n+1)) y)) = 0 by
      rw [h,sub_zero]
    apply sum_eq_zero
    intro n hn
    rw [mem_range] at hn
    have hu (f g : V) (k : ℕ) : f * U k g = U k (f*g) := by
      ext z
      exact mul_left_comm (f z) (R z^k) (g z)
    rw [Z,mul_smul_comm,map_smul,hu,μ.radial,ih _ (by omega) (by omega),
      if_neg (by omega : a ≠ b-2*(n+1)),smul_zero]

/-- Orthogonality across degrees, with the reproducing identity on each degree. -/
theorem sph_repro (μ : SphereMean) (a b : ℕ) (x y : R3) :
    μ.m (harmonic a x * harmonic b y) =
      if a = b then sphWt a * harmonic a x y else 0 := by
  rcases le_or_gt b a with hb | hb
  · exact sph_repro_ge μ a b hb x y
  · rw [mul_comm,sph_repro_ge μ b a hb.le,if_neg hb.ne',if_neg hb.ne]

end Strichartz.Free.Gauss.Zonal
