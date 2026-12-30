module

public import Strichartz.SphBase
import all Strichartz.SphBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Inverting the power-kernel decomposition. The Laplacian acts
bidiagonally on radial multiples of power kernels. Its null vector has
an explicit coefficient at each trace depth, with all denominators
given by finite products of positive integers. -/
open Finset
namespace Strichartz.Free.Gauss.Zonal

def sphEigen (n l : ℕ) : ℕ := (4*n+4*l+2)*n

/-- Rational radial coefficient in the expansion of a power in harmonics. -/
def sphBeta (n l : ℕ) : ℚ := 1 / ((∏ k ∈ range n, 4 * sphEigen (k+1) l : ℕ) : ℚ)

/-- Rational trace coefficient in the inverse expansion. -/
def sphTrace (d n : ℕ) : ℚ :=
  (-1)^n / ((∏ k ∈ range n, 4 * sphEigen (k+1) (d-2*(k+1)) : ℕ) : ℚ)

noncomputable section

private theorem cast_eigen (n l : ℕ) : (sphEigen n l:ℝ) = eig n l := by
  unfold sphEigen eig
  push_cast
  rfl

theorem sphBeta_cast (n l : ℕ) : (sphBeta n l:ℝ) = beta n l := by
  induction n with
  | zero => simp [sphBeta,beta]
  | succ n ih =>
    rw [beta,← ih]
    simp only [sphBeta,prod_range_succ,Nat.cast_mul,Nat.cast_ofNat,Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_ofNat,cast_eigen,div_mul_eq_div_div]

private theorem trace_step (d i : ℕ) :
    -((sphTrace d (i+1):ℝ) * eig (i+1) (d-2*(i+1))) = (sphTrace d i:ℝ) / 4 := by
  have h := eig_pos i (d-2*(i+1))
  simp only [sphTrace,prod_range_succ,pow_succ,Nat.cast_mul,Nat.cast_ofNat,Rat.cast_div,
    Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_neg,
    cast_eigen,div_mul_eq_div_div]
  field_simp

private def lifted (d i : ℕ) (x : R3) : V :=
  (R x)^i • U i (P (d-2*i) x)

private theorem lap_step (d i : ℕ) (x : R3) (hi : i < d/2) :
    D (lifted d i x) =
      (1/4:ℝ) • lifted d (i+1) x + eig i (d-2*i) • lifted d i x := by
  have hp : D (P (d-2*i) x) = (R x/4) • U 1 (P (d-2*(i+1)) x) := by
    have h := DP (d-2*(i+1)) x
    rwa [show d-2*(i+1)+2 = d-2*i by omega] at h
  rw [lifted,lifted,map_smul,P_hom _ _ i,hp,map_smul,← U_add,pow_succ]
  module

private theorem lap_last (d : ℕ) (x : R3) :
    D (lifted d (d/2) x) =
      eig (d/2) (d-2*(d/2)) • lifted d (d/2) x := by
  have h : P (d-2*(d/2)) x = harmonic (d-2*(d/2)) x := by
    rw [rec_harmonic,show (d-2*(d/2))/2 = 0 by omega]
    simp
  rw [lifted,h,map_smul,harmonic_hom _ _ (d/2),D_harmonic,map_zero,zero_add,smul_comm]

private theorem lap_sum (d m : ℕ) (x : R3) (hm : m ≤ d/2) :
    D (∑ i ∈ range m, (sphTrace d i:ℝ) • lifted d i x) =
      -((sphTrace d m:ℝ) * eig m (d-2*m)) • lifted d m x := by
  induction m with
  | zero => simp [eig]
  | succ i ih =>
    rw [sum_range_succ,map_add,ih (by omega),map_smul,lap_step d i x (by omega),
      trace_step,smul_add,smul_smul,smul_smul,neg_smul]
    rw [show (sphTrace d i:ℝ)*(1/4) = (sphTrace d i:ℝ)/4 by ring]
    abel

private theorem lap_clean (d : ℕ) (x : R3) :
    D (∑ i ∈ range (d/2+1), (sphTrace d i:ℝ) • lifted d i x) = 0 := by
  rw [sum_range_succ,map_add,lap_sum d (d/2) x le_rfl,map_smul,lap_last,
    smul_smul,neg_smul,neg_add_cancel]

private theorem fixed_kernel (d m : ℕ) {f : V} (hf : D f = 0) : project d m f = f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [project_succ,hf,map_zero,smul_zero,sub_zero,ih]

private theorem lift_z (i j l : ℕ) (x : R3) :
    (R x)^i • U i (Z j l x) = (beta j l / beta (i+j) l) • Z (i+j) l x := by
  rw [Z,Z,map_smul,← U_add,smul_smul,smul_smul,pow_add]
  congr 1
  have h := beta_pos (i+j) l
  field_simp

private theorem kill_lifted (d i : ℕ) (x : R3) (hi : i < d/2) :
    project d (d/2) (lifted d (i+1) x) = 0 := by
  rw [lifted,expand,map_sum,smul_sum,map_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [lift_z,map_smul,show i+1+j = i+j+1 by omega,
    show d-2*(i+1)-2*j = d-2*(i+j+1) by omega,kills _ _ _ _ (by omega),smul_zero]

theorem sph_harmonic_trace (d : ℕ) (x y : R3) :
    harmonic d x y = ∑ i ∈ range (d/2+1),
      (sphTrace d i:ℝ) * (R x * R y)^i * P (d-2*i) x y := by
  have h := fixed_kernel d (d/2) (lap_clean d x)
  rw [map_sum,sum_range_succ' (f := fun i => project d (d/2)
    ((sphTrace d i:ℝ) • lifted d i x))] at h
  rw [sum_eq_zero (fun i hi => by rw [map_smul,kill_lifted _ _ _ (mem_range.mp hi),smul_zero]),
    zero_add,show sphTrace d 0 = 1 by simp [sphTrace],Rat.cast_one,one_smul,
    show lifted d 0 x = P d x by simp [lifted],projection] at h
  rw [h,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  change (sphTrace d i:ℝ) * (R x ^ i * (R y ^ i * P (d-2*i) x y)) = _
  rw [mul_pow]
  ring

end
end Strichartz.Free.Gauss.Zonal
