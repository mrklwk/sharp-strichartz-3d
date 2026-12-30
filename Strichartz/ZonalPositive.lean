module

public import Strichartz.ZonalHarmonic
import all Strichartz.ZonalHarmonic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Projection in both variables preserves the Gram representation. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

def project (d : ℕ) : ℕ → (V →ₗ[ℝ] V)
  | 0 => LinearMap.id
  | n+1 => (project d n).comp
      (LinearMap.id - (eig (n+1) (d-2*(n+1)))⁻¹ • D)

theorem project_succ (d n : ℕ) (f : V) :
    project d (n+1) f = project d n f - (eig (n+1) (d-2*(n+1)))⁻¹ • project d n (D f) := by
  simp [project]

theorem fixes (d k : ℕ) (y : R3) : project d k (harmonic d y) = harmonic d y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [project_succ,D_harmonic,map_zero,smul_zero,sub_zero,ih]

theorem kills (d k n : ℕ) (y : R3) (hn : n+1 ≤ k) :
    project d k (Z (n+1) (d-2*(n+1)) y) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [project_succ,Z_eigen,map_smul]
    by_cases h : n = k
    · subst n
      rw [inv_smul_smul₀ (eig_pos k _).ne',sub_self]
    · rw [ih (by omega),smul_zero,smul_zero,sub_zero]

theorem projection (d : ℕ) (y : R3) : project d (d/2) (P d y) = harmonic d y := by
  rw [expand,sum_range_succ',map_add,map_sum]
  simp only [Nat.mul_zero,Nat.sub_zero,Z_zero,fixes]
  rw [sum_eq_zero (fun n hn => kills d (d/2) n y (mem_range.mp hn)),zero_add]

theorem on_gram {ι : Type} [Fintype ι] (F G : ι → V) (c : ℝ) (L : V →ₗ[ℝ] V)
    (y x : R3) :
    L (fun z => c * ∑ i, F i y * G i z) x = c * ∑ i, F i y * L (G i) x := by
  have h : (fun z => c * ∑ i, F i y * G i z) = c • ∑ i, F i y • G i := by
    ext z
    simp [sum_apply]
  rw [h,map_smul,map_sum]
  simp [sum_apply]

theorem harmonic_gram (d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → V), ∀ x y : R3,
      harmonic d x y = g d * ∑ i, F i x * F i y := by
  obtain ⟨ι,hi,F,_,hf⟩ := feature id d
  let B : ι → V := fun i x => F x i
  let L := project d (d/2)
  have hp (x : R3) : P d x = (fun y => g d * ∑ i, B i x * B i y) := by
    ext y
    change g d * ⟪y,x⟫_ℝ^d = g d * ∑ i, F x i * F y i
    rw [(hf x y).1,real_inner_comm]
  have h (x : R3) : harmonic d x = (fun y => g d * ∑ i, B i x * L (B i) y) := by
    rw [← projection,hp]
    exact funext fun y => on_gram B B _ L x y
  refine ⟨ι,hi,fun i => L (B i),fun x y => ?_⟩
  have h' : harmonic d x = (fun z => g d * ∑ i, L (B i) x * B i z) := by
    ext z
    rw [harmonic_comm,h z]
    simp only [mul_comm (B _ z)]
  rw [← fixes d (d/2) x,h']
  exact on_gram (fun i => L (B i)) B _ L x y

theorem Z_pos (n l : ℕ) : pos (Z n l) := by
  obtain ⟨ι,hi,F,hf⟩ := harmonic_gram l
  let B : R3 → ι → ℝ := fun x i => R x^n * F i x
  have he : Z n l = (fun x y => beta n l*g l * ∑ i, B x i * B y i) := by
    ext x y
    rw [Z_apply,hf]
    simp only [B,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact (gram B).scale (mul_nonneg (beta_pos n l).le (by unfold g; positivity))

def weight (S : Finset R3) (a : R3 → ℝ) (n l : ℕ) :=
  ∑ x ∈ S, ∑ y ∈ S, a x*a y*Z n l x y

theorem weight_nonneg (S : Finset R3) (a : R3 → ℝ) (n l : ℕ) :
    0 ≤ weight S a n l := Z_pos n l S a

theorem G_eq (S : Finset R3) (a : R3 → ℝ) (d : ℕ) :
    G S a d = ∑ n ∈ range (d/2+1), weight S a n (d-2*n) := by
  unfold weight G M
  simp only [mul_sum,pow_zero,mul_one]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have h := congrFun (expand d x) y
  simp only [Finset.sum_apply] at h
  rw [← mul_sum,← h,P_comm]
  change g d * _ = _ * (g d * ⟪x,y⟫_ℝ^d)
  ring

end Strichartz.Free.Gauss.Zonal
