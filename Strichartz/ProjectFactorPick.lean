module

public import Mathlib.Analysis.Complex.Liouville
import all Mathlib.Analysis.Complex.Liouville

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The Schwarz–Pick estimate for a centered Fock function
At a fixed point of an entire disk self-map, Cauchy's estimate on all
iterates bounds the derivative by one. The centered map below already
has a disk bound, so there is no need to invoke a boundary principle. -/
noncomputable section
open Metric Set Real
namespace Strichartz.Projection.Model

theorem fixed_disk {f : ℂ → ℂ} {z w : ℂ} (hf : Differentiable ℂ f)
    (hm : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖f y‖ ≤ 1)
    (hz : ‖z‖ < 1) (he : f z = z) (hd : HasDerivAt f w z) :
    ‖w‖ ≤ 1 := by
  have h (n : ℕ) (y : ℂ) (hy : ‖y‖ ≤ 1) : ‖f^[n] y‖ ≤ 1 := by
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hm _ ih
  by_contra! hw
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(1-‖z‖)) hw
  have hb (y : ℂ) (hy : y ∈ sphere z (1-‖z‖)) : ‖f^[n] y‖ ≤ 1 := by
    apply h
    have hle : ‖y‖ ≤ ‖y-z‖ + ‖z‖ := norm_le_norm_sub_add _ _
    rw [mem_sphere_iff_norm.mp hy] at hle
    linarith
  have hs := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hz)
    (hf.iterate n).diffContOnCl hb
  rw [(hd.iterate z he n).deriv,norm_pow] at hs
  exact hn.not_ge hs

def disk (A : ℂ → ℂ) (t : ℝ) (k z : ℂ) :=
  (t:ℂ) * Complex.exp ((t:ℂ)*(z-t)) * A (k*(z-t)) / A 0

theorem disk_maps {A : ℂ → ℂ} {t : ℝ} {k : ℂ} (ht : 0 < t)
    (hb : ∀ z, ‖A z‖^2 ≤ exp (‖z‖^2)) (he : ‖A 0‖^2 = t^2*exp (1-t^2))
    (hk : ‖k‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖disk A t k z‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [disk,norm_div,norm_mul,norm_mul,div_pow,he,one_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (mul_le_mul_of_nonneg_left (hb (k*(z-t))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
  rw [Complex.norm_exp,← exp_natCast_mul,mul_assoc,← exp_add,norm_mul,hk,one_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply exp_le_exp.mpr
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq (t:ℂ),Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,
    mul_zero,sub_zero,Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ (norm_nonneg z) hz 2]

theorem phase (c : ℂ) : ∃ k : ℂ, ‖k‖ = 1 ∧ k*c = ↑‖c‖ := by
  by_cases h : c = 0
  · exact ⟨1,by simp,by simp [h]⟩
  exact ⟨↑‖c‖/c,by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr h)],div_mul_cancel₀ _ h⟩

theorem disk_deriv {A : ℂ → ℂ} {t : ℝ} {k : ℂ} (ha : A 0 ≠ 0)
    (hd : Differentiable ℂ A) :
    HasDerivAt (disk A t k) ((t:ℂ)^2 + t*(k*(deriv A 0 / A 0))) (t:ℂ) := by
  have h := (hasDerivAt_id' (t:ℂ)).sub_const (t:ℂ)
  have h' := (h.const_mul k)
  have hA := (hd (k*((t:ℂ)-t))).hasDerivAt.comp (t:ℂ) h'
  convert ((((h.const_mul (t:ℂ)).cexp.const_mul (t:ℂ)).mul hA).div_const (A 0)) using 1 <;> try rfl
  try simp only [Function.comp_apply,sub_self,mul_zero,Complex.exp_zero,mul_one]
  field_simp

theorem log_deriv_bound {A : ℂ → ℂ} {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hd : Differentiable ℂ A) (hb : ∀ z, ‖A z‖^2 ≤ exp (‖z‖^2))
    (he : ‖A 0‖^2 = x*exp (1-x)) :
    x * ‖deriv A 0 / A 0‖^2 ≤ (1-x)^2 := by
  let t := √x
  have ht : 0 < t := sqrt_pos.mpr hx
  have hs : t^2 = x := sq_sqrt hx.le
  have ht' : ‖(t:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact lt_of_not_ge (fun hn => by nlinarith only [hn,hs,hx'])
  have ha : A 0 ≠ 0 := by
    intro h
    have hi : 0 < ‖A 0‖^2 := he.symm ▸ mul_pos hx (exp_pos _)
    simp [h] at hi
  obtain ⟨k,hk,hk'⟩ := phase (deriv A 0/A 0)
  have hf : Differentiable ℂ (disk A t k) := by unfold disk; fun_prop
  have hf' : disk A t k t = t := by
    simp only [disk,sub_self,mul_zero,Complex.exp_zero,mul_one]
    exact mul_div_cancel_right₀ _ ha
  have hh := fixed_disk hf (disk_maps ht hb (by rwa [hs]) hk)
    ht' hf' (disk_deriv ha hd)
  rw [hk',← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,hs] at hh
  have h₁ : t*‖deriv A 0/A 0‖ ≤ 1-x := by linarith only [(abs_le.mp hh).2]
  have h₂ := pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _)) h₁ 2
  rwa [mul_pow,hs] at h₂

end Strichartz.Projection.Model
