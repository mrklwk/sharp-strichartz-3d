module

public import Strichartz.ZonalQuadratic
import all Strichartz.ZonalQuadratic
public import Strichartz.CostSpectral
import all Strichartz.CostSpectral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passing from the degree expansion to the finite set of allowed indices.
Both cancellations and both specified columns are exact identities. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor Spectrum PolynomialTest

def indices (N : ℕ) : Finset Cost.Index :=
  ((range (N+1)) ×ˢ (range (N+1))).filter fun p => 2*p.1+p.2 ≤ N

theorem mem_indices {N n l : ℕ} : (n,l) ∈ indices N ↔ 2*n+l ≤ N := by
  simp [indices]
  omega

theorem reindex (N : ℕ) (F : Cost.Index → ℝ) :
    (∑ d ∈ range (N+1), ∑ n ∈ range (d/2+1), F (n,d-2*n)) = ∑ p ∈ indices N, F p := by
  rw [sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij' (fun p _ => (p.2,p.1-2*p.2)) (fun p _ => ⟨2*p.1+p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,n⟩ hn
    simp only [mem_sigma,mem_range] at hn
    rw [mem_indices]
    change 2*n + (d-2*n) ≤ N
    omega
  · rintro ⟨n,l⟩ hp
    rw [mem_indices] at hp
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨d,n⟩ hp
    simp only [mem_sigma,mem_range] at hp
    simp [show 2*n+(d-2*n)=d by omega]
  · rintro ⟨n,l⟩ _
    simp
  · intro p _
    rfl

def support (N : ℕ) : Finset Cost.Index :=
  (indices N).filter fun p => 2 ≤ 2*p.1+p.2 ∧ (p.1 ≠ 1 ∨ p.2 ≠ 0)

theorem mem_support {N n l : ℕ} :
    (n,l) ∈ support N ↔ 2*n+l ≤ N ∧ Allowed n l := by
  simp only [support,mem_filter,mem_indices,Allowed]

variable (S : Finset R3) (a : R3 → ℝ)

theorem low_weight (n l : ℕ) (hl : l ≤ 1) :
    weight S a n l = beta n l * g l * M S a l n := by
  simp only [weight,M,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Z_apply,rec_harmonic,show l/2=0 by omega,range_zero,sum_empty,sub_zero,P_comm]
  simp only [P,Pi.smul_apply,smul_eq_mul,R]
  ring

theorem weight_zero (h : Cancel S a) (n l : ℕ) (hl : ¬Allowed n l) :
    weight S a n l = 0 := by
  unfold Allowed at hl
  rw [low_weight S a n l (by omega)]
  rcases (show (n=0 ∧ l=0) ∨ (n=0 ∧ l=1) ∨ (n=1 ∧ l=0) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [M_zero,h.zero]
  · rw [M_first S a h,mul_zero]
  · simp [M_zero,h.radial]

variable (z : R3 → ℂ)

def raw (p : Cost.Index) :=
  weight S (fun x => (z x).re) p.1 p.2 + weight S (fun x => (z x).im) p.1 p.2

theorem raw_nonneg (p : Cost.Index) : 0 ≤ raw S z p :=
  add_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _)

theorem raw_column : column S z = raw S z (1,1) + 2 * raw S z (2,0) := by
  rw [column_eq]
  simp only [raw,low_weight S _ 1 1 (by decide),low_weight S _ 2 0 (by decide)]
  norm_num [beta,eig,g]
  ring

variable {S z} (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
include hr hi

theorem restrict_sum (N : ℕ) (b : Cost.Index → ℝ) :
    (∑ p ∈ indices N, b p * raw S z p) = ∑ p ∈ support N, b p * raw S z p := by
  symm
  apply sum_subset (filter_subset _ _)
  rintro ⟨n,l⟩ h hn
  rw [mem_indices] at h
  have hh : ¬Allowed n l := fun ha => hn (mem_support.mpr ⟨h,ha⟩)
  simp only [raw,weight_zero S _ hr _ _ hh,weight_zero S _ hi _ _ hh,add_zero,mul_zero]

theorem raw_sum (N : ℕ) : PolynomialTest.mass S z N = ∑ p ∈ support N, raw S z p := by
  have h := (reindex N (raw S z)).trans
    (by simpa only [one_mul] using restrict_sum hr hi N (fun _ => 1) :
      (∑ p ∈ indices N, raw S z p) = ∑ p ∈ support N, raw S z p)
  simpa only [PolynomialTest.mass,G_eq,raw,sum_add_distrib] using h

theorem raw_second (N : ℕ) :
    PolynomialTest.second S z N = ∑ p ∈ support N, coeff p.1 p.2 * raw S z p := by
  have h := (reindex N (fun p => coeff p.1 p.2 * raw S z p)).trans
    (restrict_sum hr hi N (fun p => coeff p.1 p.2))
  simpa only [PolynomialTest.second,total_eq,raw,mul_add,sum_add_distrib] using h

end Strichartz.Free.Gauss.Zonal
