module

public import Strichartz.RatGram
import all Strichartz.RatGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Fraction-free Gram verification
At each positive pivot the integer cross-products are divided by the
preceding pivot. Every exact division and the final zero remainder
are tested. No rank, pivot order, or divisibility assertion is assumed. -/
namespace Strichartz.Bareiss
open Free.Gauss.RatTest Finset

abbrev ZMat (X : Type) := X → X → ℤ
variable {X : Type} [Fintype X]

def change (M : ZMat X) (p : X) (d : ℤ) : ZMat X :=
  fun i j => (M p p * M i j - M i p * M j p) / d

def run (M : ZMat X) (d : ℤ) : List X → Bool
  | [] => decide (∀ i j, M i j = 0)
  | p::ps => if 0 < M p p then
    let N := change M p d
    decide (∀ i j, d * N i j = M p p * M i j - M i p * M j p) &&
      run N (M p p) ps
    else run M d ps

def lift (M : ZMat X) (d c : ℤ) : Mat X :=
  fun i j => (M i j:ℚ) / ((d:ℚ) * c)

theorem sound {M : ZMat X} {d : ℤ} {ps : List X} (h : run M d ps = true)
    (hd : 0 < d) {c : ℤ} (hc : 0 < c) : Positive (lift M d c) := by
  induction ps generalizing M d with
  | nil =>
    simp only [run,decide_eq_true_eq] at h
    have he : lift M d c = fun _ _ => 0 := by
      funext i j
      simp [lift,h i j]
    rw [he]
    exact positive_zero
  | cons p ps ih =>
    rw [run] at h
    split at h
    · next hp =>
      dsimp only at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hdiv,hnext⟩ := h
      have hm : 0 < lift M d c p p := by unfold lift; positivity
      apply positive_step _ p
      have he : step (lift M d c) p = lift (change M p d) (M p p) c := by
        rw [step,if_pos hm]
        funext i j
        have hv := (of_decide_eq_true hdiv) i j
        have hh : (d:ℚ) * change M p d i j =
            (M p p:ℚ) * M i j - (M i p:ℚ) * M j p := by exact_mod_cast hv
        unfold lift
        field_simp
        linarith only [hh]
      rw [he]
      exact ih hnext hp
    · exact ih h hd

def common (K : Mat X) : ℕ :=
  univ.lcm fun i => univ.lcm fun j => (K i j).den

def clear (K : Mat X) (c : ℕ) : ZMat X :=
  fun i j => (K i j).num * (c / (K i j).den : ℕ)

def checkQ (ps : List X) (K : Mat X) : Bool :=
  let c := common K
  let M := clear K c
  decide (0 < (c:ℤ) ∧ ∀ i j, lift M 1 c i j = K i j) &&
    run M 1 ps

theorem positiveQ {ps : List X} {K : Mat X} (h : checkQ ps K = true) : Positive K := by
  simp only [checkQ,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : lift (clear K (common K)) 1 (common K) = K :=
    funext fun i => funext fun j => h.1.2 i j
  rw [← he]
  exact sound h.2 (by decide) h.1.1

end Strichartz.Bareiss
