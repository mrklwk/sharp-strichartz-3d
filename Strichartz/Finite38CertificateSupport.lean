module

public import Strichartz.ResolventDual34
import all Strichartz.ResolventDual34
public import Strichartz.Finite31IntegerLiterals
import all Strichartz.Finite31IntegerLiterals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite38
open Free.Stability.Hermite
open Strichartz.Med.Resolvent32

theorem gram_identification (a b : ℕ) (full : ℕ → ℕ → ℕ)
    (diagonal : Col a b → ℤ) (coeff : ℕ → ℕ → ℤ) (feature : ℕ → ℕ → ℕ → ℤ)
    (hd : ∀ r : Col a b,diagonal r=(mass*2^(a+b)*Nat.fast_choose a r*Nat.fast_choose b r:ℕ))
    (hc : ∀ i : Fin (a+1),∀ j : Fin (b+1),coeff i j=(full i j*Nat.fast_choose a i*Nat.fast_choose b j:ℕ))
    (hf : ∀ i : Points a b,∀ r : Col a b,feature i.1 i.2 r=f a b i r) :
    Finite31.entriesGram31 a b diagonal coeff (fun r i j => feature i j r)=
      Medium.M a b mass (fun i => full i.1 i.2) := by
  funext r t
  simp only [Finite31.entriesGram31,Medium.M,hd]
  congr 1
  apply Finite31.total_congr31
  intro i hi
  apply Finite31.total_congr31
  intro j hj
  have hh := hc ⟨i,hi⟩ ⟨j,hj⟩
  have hr := hf (⟨i,hi⟩,⟨j,hj⟩) r
  have ht := hf (⟨i,hi⟩,⟨j,hj⟩) t
  simpa only [hh,hr,ht,f]
end Strichartz.Med.Finite38
