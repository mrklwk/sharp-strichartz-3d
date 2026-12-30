module

public import Strichartz.MedInt
import all Strichartz.MedInt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite matrix tests with no vector parameters

Multiply the reciprocals of the retained positive weights by a
fixed integer, rounding up. This strengthens the dual estimate.
The other reciprocals vanish, since those entries of the tensor
are zero. -/
namespace Strichartz.Free.Stability.Hermite.Row
open Finset

local instance (a b : ℕ) (i : Index) : Decidable (endRow a b i) := by
  unfold endRow
  infer_instance

local instance (a b : ℕ) (i : Index) : Decidable (interiorRow a b i) := by
  unfold interiorRow
  infer_instance

variable (r : Row) (a b : ℕ)

def wq (i : Index) :=
  if endRow a b i then 1-r.zq a b else 1+r.iq i (other a b i)

theorem wq_cast (i : Index) : (r.wq a b i:ℝ) = r.diagWeight a b i := by
  unfold diagWeight wq
  split_ifs <;> simp [iq_cast,zq_cast]

def units := 10^15

def multiplierInt (i : Index) : ℕ :=
  if endRow a b i ∨ interiorRow a b i then ⌈(units:ℚ) / r.wq a b i⌉₊ else 0

def weightsOK : Bool :=
  decide (∀ i ∈ box a b, endRow a b i ∨ interiorRow a b i → 0 < r.wq a b i)

def matrixCheck : Bool :=
  r.weightsOK a b && Medium.check a b units (r.multiplierInt a b)

theorem weight_ceil (h : r.weightsOK a b = true)
    (f : Index → ℂ) (hf : supported f) (i : Index) (hi : i ∈ box a b) :
    square f a b i = 0 ∨ (units:ℝ) ≤ r.multiplierInt a b i * r.diagWeight a b i := by
  by_cases hh : endRow a b i ∨ interiorRow a b i
  · have hp := (of_decide_eq_true h) i hi hh
    have hl : (units:ℚ) ≤ (r.multiplierInt a b i:ℚ) * r.wq a b i := by
      rw [multiplierInt,if_pos hh,← div_le_iff₀ hp]
      exact Nat.le_ceil _
    exact .inr (by simpa only [Rat.cast_mul,Rat.cast_natCast,wq_cast]
      using (Rat.cast_le (K:=ℝ)).mpr hl)
  exact .inl (retained a b f hf i hi (fun e => hh (.inl e)) (fun e => hh (.inr e)))

theorem checked_matrix (h : r.matrixCheck a b = true) (f : Index → ℂ) (hf : supported f) :
    projected a b (square f a b) ≤
      ∑ i ∈ box a b, r.diagWeight a b i * ‖square f a b i‖^2 := by
  rw [matrixCheck,Bool.and_eq_true] at h
  exact Medium.complex_bound a b (by norm_num [units]) (fun _ => Nat.cast_nonneg _)
    (Medium.contra_int a b h.2) _ _ (r.weight_ceil a b h.1 f hf)

def matrixAt (x y : Fin 208) : Bool :=
  if 15 ≤ x.val+y.val ∧ x.val+y.val < 2*r.cutoff then
    r.matrixCheck x.val y.val else true

theorem matrices_of_at (hr : r.check = true)
    (h : ∀ x y : Fin 208, r.matrixAt x y = true) : r.Matrices := by
  intro a b hl hu v
  have hc := (r.ok hr).2.2.2.2.2.1
  have he := h ⟨a,by omega⟩ ⟨b,by omega⟩
  simp only [matrixAt,if_pos (And.intro hl hu)] at he
  exact r.checked_matrix a b he _ (lift_supported _ _ v)

end Strichartz.Free.Stability.Hermite.Row
