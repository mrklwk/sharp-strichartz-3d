module

public import Strichartz.WeightedHighCartesian
import all Strichartz.WeightedHighCartesian

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite angular rotation preserves Cartesian oscillator degree.
This transports the actual high-degree Gaussian bound to tensor blocks. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedHigh
open ProductL2 Line.Fock.Basis Line.Fock.Basis.SpectralNext WeightedLow

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem basis_standard (hc : w.c=0) (hd : w.d=0) (n : ℕ × ℕ) :
    w.basis n=w.phase • cartPlane n := by
  simp only [Coordinates.basis,cartesian,hc,hd,shifted_origin,cartPlane,Line.Fock.Basis.standard]

theorem basis_tensor_mem (hc : w.c=0) (hd : w.d=0) (n m : ℕ × ℕ) :
    tensor (w.basis n) (w.basis m)∈degreeSpace (n.1+n.2+m.1+m.2) := by
  rw [basis_standard w hc hd,basis_standard w hc hd]
  simp only [←tensorMap_apply,map_smul,LinearMap.smul_apply]
  repeat' apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨(n,m),rfl,rfl⟩

theorem mixed_tensor_mem (hc : w.c=0) (hd : w.d=0) (N M : ℕ)
    (r : Fin (N+1)) (s : Fin (M+1)) :
    tensor (Angular.mix w.basis N r) (Angular.mix w.basis M s)∈degreeSpace (N+M) := by
  simp only [Angular.mix,←tensorMap_apply,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  simp only [map_smul,LinearMap.smul_apply,tensorMap_apply]
  repeat' apply Submodule.smul_mem
  have he : N-j.val+j.val+(M-i.val)+i.val=N+M := by omega
  simpa only [he] using basis_tensor_mem w hc hd (N-j.val,j.val) (M-i.val,i.val)

theorem angular_tensor_mem (hc : w.c=0) (hd : w.d=0)
    (i j l k : ℕ) (s t : Fin 2) :
    tensor (w.modes (i,l,s)) (w.modes (j,k,t))∈degreeSpace (2*i+l+(2*j+k)) := by
  simp only [Coordinates.modes,Angular.mode]
  split_ifs
  · simp only [←tensorMap_apply,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · simp only [←tensorMap_apply,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · simp only [←tensorMap_apply,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · simp only [←tensorMap_apply,map_smul,LinearMap.smul_apply]
    repeat' apply Submodule.smul_mem
    exact mixed_tensor_mem w hc hd (2*i+l) (2*j+k) _ _

theorem tensorBlock_mem (hc : w.c=0) (hd : w.d=0)
    (H l : ℕ) (s : Fin 2) (b : ℕ → ℂ) :
    tensorBlock w H l s b∈degreeSpace (2*H+2*l) := by
  unfold tensorBlock
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  have hi' : i≤H := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have he : 2*i+l+(2*(H-i)+l)=2*H+2*l := by omega
  simpa only [tensorMode,he] using angular_tensor_mem w hc hd i (H-i) l l s s

theorem actual_tensor_high (hc : w.c=0) (hd : w.d=0)
    {H l : ℕ} (hhigh : 21≤2*H+2*l) (s : Fin 2) (b : ℕ → ℂ) :
    (⟪tensorBlock w H l s b,gaussianPairAct (tensorBlock w H l s b)⟫_ℂ).re≤
      (3/10:ℝ)*‖tensorBlock w H l s b‖^2 :=
  degreeSpace_high hhigh (tensorBlock_mem w hc hd H l s b)

theorem actual_tensor_all (hc : w.c=0) (hd : w.d=0)
    (H l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) (b : ℕ → ℂ) :
    (⟪tensorBlock w H l s b,gaussianPairAct (tensorBlock w H l s b)⟫_ℂ).re≤
      (3/10:ℝ)*‖tensorBlock w H l s b‖^2 := by
  by_cases hh : 2*H+2*l≤20
  · exact (actual_tensor_block_bound w hc hd hh s hs b).trans
      (by nlinarith only [sq_nonneg ‖tensorBlock w H l s b‖])
  · exact actual_tensor_high w hc hd (by omega) s b

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedHigh
