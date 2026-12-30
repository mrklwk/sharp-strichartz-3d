module

public import Strichartz.SharpGaussSpectrum
import all Strichartz.SharpGaussSpectrum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Positive rational arithmetic for the exact radial eigenvalues. -/
namespace Strichartz.Cost
open Free.Gauss.Spectrum
structure Fr where
  a : ℕ
  b : ℕ

def Fr.plus (x y : Fr) : Fr := ⟨x.a*y.b+y.a*x.b,x.b*y.b⟩
def Fr.times (x y : Fr) : Fr := ⟨x.a*y.a,x.b*y.b⟩
def falling (n l : ℕ) : ℕ → Fr
  | 0 => ⟨1,1⟩
  | j+1 => (falling n l j).times ⟨(n-j)*(2*(n+l-j)+1),2*(j+1)^2⟩

def summand (n l j : ℕ) :=
  let k := 2*n+l-2*j
  (falling n l j).times ⟨3^k * 2^(2*j),5^k * 5^(2*j)⟩

def radSum (n l : ℕ) : ℕ → Fr
  | 0 => ⟨0,1⟩
  | j+1 => (radSum n l j).plus (summand n l j)

noncomputable section
def Fr.rep (x : Fr) (r : ℝ) := 0 < x.b ∧ r = (x.a:ℝ)/x.b

theorem Fr.rep.plus {x y : Fr} {r s : ℝ} (hx : x.rep r) (hy : y.rep s) :
    (x.plus y).rep (r+s) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  refine ⟨Nat.mul_pos hx hy,?_⟩
  simp only [Fr.plus,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem Fr.rep.times {x y : Fr} {r s : ℝ} (hx : x.rep r) (hy : y.rep s) :
    (x.times y).rep (r*s) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  exact ⟨Nat.mul_pos hx hy,by simp only [Fr.times,Nat.cast_mul,div_mul_div_comm]⟩

theorem falling_rep (n l j : ℕ) (h : j ≤ n) :
    (falling n l j).rep (bin n j * bin ((n:ℝ)+l+1/2) j) := by
  induction j with
  | zero => norm_num [falling,Fr.rep,bin]
  | succ j ih =>
    have h₁ : j ≤ n := by omega
    have h₂ : j ≤ n+l := by omega
    rw [falling,bin,bin]
    rw [show bin n j * ((n:ℝ)-j)/(j+1) * (bin ((n:ℝ)+l+1/2) j *
      ((n:ℝ)+l+1/2-j)/(j+1)) =
      (bin n j*bin ((n:ℝ)+l+1/2) j)*(((n:ℝ)-j)*((n:ℝ)+l+1/2-j)/(j+1)^2) by field_simp]
    apply (ih h₁).times
    refine ⟨by dsimp; positivity,?_⟩
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_one,
      Nat.cast_ofNat,Nat.cast_pow]
    field_simp
    ring

theorem summand_rep (n l j : ℕ) (h : j ≤ n) :
    (summand n l j).rep (coeffTerm n l j) := by
  apply (falling_rep n l j h).times
  exact ⟨by dsimp; positivity,by simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    div_pow,div_mul_div_comm]⟩

theorem radSum_rep (n l j : ℕ) (h : j ≤ n+1) :
    (radSum n l j).rep (∑ k ∈ Finset.range j, coeffTerm n l k) := by
  induction j with
  | zero => simp [radSum,Fr.rep]
  | succ j ih =>
    rw [radSum,Finset.sum_range_succ]
    exact (ih (by omega)).plus (summand_rep n l j (by omega))

end
end Strichartz.Cost
