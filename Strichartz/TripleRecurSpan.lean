module

public import Strichartz.TripleSumJoin
import all Strichartz.TripleSumJoin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Closure of each homogeneous polynomial block under finite linear
combinations. Multiplying by the first or second power sum raises
the degree by one or two. -/
open Finset Polynomial
namespace Strichartz.TripleBlock
noncomputable section

def InBlock (n : ℕ) (p : P₃) : Prop := ∃ z : Col n → ℂ, p = poly n z

def const₃ (w : ℂ) : P₃ := C (C (C w))

def powerSum (k : ℕ) : P₃ := X^k + C (X^k) + C (C (X^k))

namespace InBlock
variable {n : ℕ} {p r : P₃}

theorem zero (n : ℕ) : InBlock n 0 := by
  refine ⟨fun _ => 0,?_⟩
  simp [poly]

theorem add (hp : InBlock n p) (hr : InBlock n r) : InBlock n (p + r) := by
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hr
  refine ⟨fun i => x i + y i,?_⟩
  simp only [poly,_root_.map_add,add_mul,sum_add_distrib]

theorem scale (hp : InBlock n p) (w : ℂ) : InBlock n (const₃ w * p) := by
  obtain ⟨x,rfl⟩ := hp
  refine ⟨fun i => w * x i,?_⟩
  simp only [poly,const₃,_root_.map_mul,mul_sum,mul_assoc]

theorem sum {ι : Type} (s : Finset ι) (f : ι → P₃) (hf : ∀ i ∈ s, InBlock n (f i)) :
    InBlock n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem single (n k : ℕ) (hk : 2*k ≤ n) : InBlock n (basis n k) := by
  let i : Col n := ⟨k,by omega⟩
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  rw [poly,sum_eq_single i]
  · simp [i]
  · intro j _ hj
    simp [hj]
  · simp

theorem const (w : ℂ) : InBlock 0 (const₃ w) := by
  have h : basis 0 0 = 1 := by simp [basis]
  simpa only [h,mul_one] using (single 0 0 (by decide)).scale w

theorem extend {m : ℕ} (hp : InBlock n p) (g : P₃)
    (hh : ∀ k, 2*k ≤ n → InBlock m (g * basis n k)) : InBlock m (g * p) := by
  obtain ⟨z,rfl⟩ := hp
  rw [poly,mul_sum]
  refine sum _ _ fun i _ => ?_
  change InBlock m (g * (const₃ (z i) * basis n i))
  rw [_root_.mul_left_comm g (const₃ (z i)) (basis n i)]
  exact (hh i (by have := i.isLt; unfold Col at i; omega)).scale (z i)

private def elem₁ : P₃ := X + C (X + C X)
private def elem₂ : P₃ := C (X * C X) + X * C (X + C X)

private theorem first (hp : InBlock n p) : InBlock (n+1) (elem₁ * p) := by
  refine hp.extend _ fun k hk => ?_
  have he : elem₁ * basis n k = basis (n+1) k := by
    rw [basis,basis,show n+1-2*k = n-2*k+1 by omega,pow_succ]
    unfold elem₁
    ring
  rw [he]
  exact single _ _ (by omega)

private theorem second (hp : InBlock n p) : InBlock (n+2) (elem₂ * p) := by
  refine hp.extend _ fun k hk => ?_
  have he : elem₂ * basis n k = basis (n+2) (k+1) := by
    rw [basis,basis,show n+2-2*(k+1) = n-2*k by omega,pow_succ]
    unfold elem₂
    ring
  rw [he]
  exact single _ _ (by omega)

theorem mul₁ (hp : InBlock n p) : InBlock (n+1) (powerSum 1 * p) := by
  have he : powerSum 1 = elem₁ := by
    simp only [powerSum,elem₁,pow_one,_root_.map_add,add_assoc]
  rw [he]
  exact hp.first

theorem mul₂ (hp : InBlock n p) : InBlock (n+2) (powerSum 2 * p) := by
  have he : powerSum 2 * p = elem₁ * (elem₁ * p) + const₃ (-2) * (elem₂ * p) := by
    simp only [powerSum,elem₁,elem₂,const₃,_root_.map_add,_root_.map_mul,_root_.map_pow,
      _root_.map_neg,map_ofNat]
    ring
  rw [he]
  exact hp.first.first.add (hp.second.scale (-2))

end InBlock
end
end Strichartz.TripleBlock
