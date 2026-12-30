module

public import Strichartz.ZonalFinite
import all Strichartz.ZonalFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact elimination for a symmetric rational kernel. Only strictly
positive pivots are used. The final remainder must vanish entrywise. -/
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.RatTest

abbrev Mat (X : Type) := X → X → ℚ
abbrev Cube (X : Type) := X → X → X → ℚ

variable {X Y : Type}

def step (K : Mat X) (p : X) : Mat X :=
  if 0 < K p p then fun i j => K i j - K i p * K j p / K p p else K

def sweep (K : Mat X) : List X → Mat X
  | [] => K
  | p::ps => sweep (step K p) ps

def check [Fintype X] (ps : List X) (K : Mat X) : Bool :=
  decide (∀ i j, sweep K ps i j = 0)

noncomputable section
open Zonal

def Positive (K : Mat X) := Gram (fun i j => (K i j : ℝ))

theorem positive_zero : Positive (fun _ _ : X => 0) := by
  refine ⟨Empty,inferInstance,fun _ _ => 0,fun i j => ?_⟩
  simp

theorem positive_step (K : Mat X) (p : X) (h : Positive (step K p)) : Positive K := by
  unfold step at h
  split at h
  · next hp =>
    obtain ⟨ι,hi,F,hf⟩ := h
    let v := fun i => (K i p:ℝ) / Real.sqrt (K p p)
    have hc : 0 < (K p p:ℝ) := by exact_mod_cast hp
    refine ⟨Option ι,inferInstance,fun i j => Option.elim j (v i) (F i),fun i j => ?_⟩
    rw [Fintype.sum_option]
    change _ = v i * v j + ∑ k, F i k * F j k
    rw [← hf]
    simp only [v, Rat.cast_sub,Rat.cast_div,Rat.cast_mul,div_mul_div_comm,
      ← sq,Real.sq_sqrt hc.le]
    ring
  · exact h

theorem positive_check [Fintype X] {K : Mat X} {ps : List X}
    (h : check ps K = true) : Positive K := by
  have ht : ∀ i j, sweep K ps i j = 0 := of_decide_eq_true h
  clear h
  induction ps generalizing K with
  | nil =>
    have he : K = fun _ _ => 0 := funext fun i => funext fun j => ht i j
    rw [he]
    exact positive_zero
  | cons p ps ih => exact positive_step _ _ (ih ht)

theorem Positive.symm {K : Mat X} (h : Positive K) (x y : X) : K x y = K y x := by
  obtain ⟨ι,hi,F,hf⟩ := h
  dsimp only at hf
  apply Rat.cast_injective (α := ℝ)
  rw [hf,hf]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype X] [Fintype Y]
def energy (K : Mat X) (a : X → ℂ) : ℝ :=
  ∑ i, ∑ j, (conj (a i)*a j).re * (K i j:ℝ)

theorem Positive.nn {K : Mat X} (h : Positive K) (a : X → ℂ) :
    0 ≤ energy K a := Gram.nn h univ a

theorem Positive.cs {K : Mat X} (h : Positive K) (a b : X → ℂ) :
    (∑ i, ∑ j, (conj (a i)*b j).re * (K i j:ℝ))^2 ≤ energy K a * energy K b := by
  have hh := Gram.bound h univ a univ b id id (fun _ => 1) (fun _ => 1)
  simp only [one_mul,id_eq] at hh
  exact hh

theorem Positive.sum_eq {K : Mat X} (h : Positive K) (a : X → ℂ) :
    (∑ i, ∑ j, conj (a i)*a j*(K i j:ℂ)) = ↑(energy K a) := by
  apply Complex.ext
  · simp [energy,Complex.re_sum]
  · rw [Complex.ofReal_im]
    let f := fun i j => conj (a i)*a j*(K i j:ℂ)
    have he : (∑ i, ∑ j, f i j) = conj (∑ i, ∑ j, f i j) := by
      simp only [map_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [f,map_mul,map_ratCast,starRingEnd_self_apply,h.symm j i]
      ring
    have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    change (∑ i, ∑ j, f i j).im = 0
    linarith only [hi]

def tensor (K L : Mat X) : Mat (X × X) :=
  fun p q => K p.1 q.1 * L p.2 q.2

omit [Fintype X] in
theorem Positive.tensor_pos {K L : Mat X} (h : Positive K) (g : Positive L) :
    Positive (tensor K L) := by
  unfold Positive tensor
  simp only [Rat.cast_mul]
  exact Gram.prod h g Prod.fst Prod.snd

theorem tensor_energy {K L : Mat X} (h : Positive K) (g : Positive L)
    (a b : X → ℂ) :
    energy (tensor K L) (fun p => a p.1*b p.2) = energy K a * energy L b := by
  have he := congrArg Complex.re (congrArg₂ (· * ·) (h.sum_eq a) (g.sum_eq b))
  rw [← Complex.ofReal_mul,Complex.ofReal_re] at he
  refine Eq.trans ?_ he
  simp only [energy,tensor,Fintype.sum_prod_type,sum_mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp [map_mul,Complex.mul_re,Complex.mul_im]
  ring

end
end Strichartz.Free.Gauss.RatTest
