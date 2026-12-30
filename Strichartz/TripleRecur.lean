module

public import Strichartz.TripleRecurCoeff
import all Strichartz.TripleRecurCoeff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! If the ordinary line coefficients satisfy the two-step Gaussian
recurrence, every homogeneous part of the tensor cube belongs to the
polynomial range used in the weighted three-coordinate estimate. -/
open Polynomial
namespace Strichartz.TripleBlock

theorem recur_span (f : ℕ → ℂ) (u v : ℂ)
    (hr : ∀ i : ℕ, ((i:ℂ)+1)*f (i+1) = u*f i + v*(if i=0 then 0 else f (i-1))) (n : ℕ) :
    ∃ z : Col n → ℂ, ∀ a b c : ℕ, a+b+c=n →
      f a*f b*f c = entry (poly n z) a b c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      obtain ⟨z,hz⟩ := InBlock.const (f 0*f 0*f 0)
      refine ⟨z,fun a b c hs => ?_⟩
      rw [← hz,show a = 0 by omega,show b = 0 by omega,show c = 0 by omega]
      simp [const₃,entry]
    have hn' : 0 < n := by omega
    obtain ⟨i,hi⟩ := ih (n-1) (by omega)
    have h₁ : InBlock n (powerSum 1 * poly (n-1) i) := by
      have h : InBlock (n-1) (poly (n-1) i) := ⟨i,rfl⟩
      simpa only [show n-1+1=n by omega] using h.mul₁
    have prev : ∃ r : P₃, InBlock n (powerSum 2 * r) ∧
        ∀ a b c : ℕ, a+b+c+2=n → f a*f b*f c = entry r a b c := by
      by_cases h : 2 ≤ n
      · obtain ⟨j,hj⟩ := ih (n-2) (by omega)
        refine ⟨poly (n-2) j,?_,fun a b c hs => hj a b c (by omega)⟩
        have h' : InBlock (n-2) (poly (n-2) j) := ⟨j,rfl⟩
        simpa only [show n-2+2=n by omega] using h'.mul₂
      · refine ⟨0,?_,fun a b c hs => ?_⟩
        · rw [mul_zero]
          exact InBlock.zero _
        · omega
    obtain ⟨r,h₂,he⟩ := prev
    obtain ⟨z,hz⟩ := ((h₁.scale u).add (h₂.scale v)).scale (n:ℂ)⁻¹
    refine ⟨z,fun a b c hs => ?_⟩
    rw [← hz]
    exact recur_coeff f u v hr hn' (poly (n-1) i) r
      (fun a b c h => hi a b c (by omega)) he a b c hs

end Strichartz.TripleBlock
