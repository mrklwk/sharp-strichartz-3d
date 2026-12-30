module

public import Strichartz.LocalCertificate44
import all Strichartz.LocalCertificate44

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
namespace Strichartz.Med.Local44
open Free.Stability.Hermite
open Strichartz.Med.Resolvent32

def reflection (a b : ℕ) (i : Points a b) : Points a b :=
  (⟨a-i.1,by omega⟩,⟨b-i.2,by omega⟩)

theorem feature_reflection (a b : ℕ) (i : Points a b) (r : Col a b) :
    f a b (reflection a b i) r = f a b i r := by
  apply Int.cast_injective (α:=ℝ)
  simp only [f_cast,reflection]
  rw [K_rev (by omega),K_rev (by omega)]
  have h : ((-1:ℝ)^r.val)^2=1 := by
    rw [←pow_mul,Nat.mul_comm r.val 2,pow_mul]
    norm_num
  calc
    _ = ((-1:ℝ)^r.val)^2*(K a i.1 r*K b i.2 r) := by ring
    _ = _ := by rw [h,one_mul]

theorem grouped_features {E : Type*} (a b : ℕ)
    (extra : Points a b → ℕ) (group : Points a b → E) (rep : E → Points a b)
    (h : ∀ i, extra i ≠ 0 → rep (group i)=i ∨ rep (group i)=reflection a b i) :
    ∀ i r, extra i ≠ 0 → f a b i r=f a b (rep (group i)) r := by
  intro i r hi
  rcases h i hi with he | he
  · rw [he]
  · rw [he,feature_reflection]

#print axioms grouped_features
end Strichartz.Med.Local44
