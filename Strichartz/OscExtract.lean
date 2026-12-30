module

public import Strichartz.OscExtractPolar
import all Strichartz.OscExtractPolar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# From the coherent Gaussian kernel to the exact polar matrix

First compare the series in the two conjugated coordinates of the left
packet. Each resulting coefficient is a polynomial in the two remaining
coordinates times a single exponential. A second coefficient comparison
gives the two finite sums and the two degree constraints.
-/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
namespace Extraction

private theorem Represents.congr {f g : ℕ → ℕ → ℂ} {F G : ℂ → ℂ → ℂ}
    (h : Represents f F) (hf : ∀ i j, g i j = f i j) (hF : ∀ x y, G x y = F x y) :
    Represents g G := by
  rw [show g = f from funext fun i => funext (hf i),show G = F from funext fun x => funext (hF x)]
  exact h

def cross (c : ℂ) (i j : ℕ) := c^(i+j) / ((i.factorial:ℂ)*j.factorial)

def partialKernel (c m d : ℂ) (i j : ℕ) (u v : ℂ) :=
  ∑ h ∈ range (min i j + 1), fac m h *
    (Complex.exp (d*u*v) * cross c (i-h) (j-h) * u^(i-h) * v^(j-h))

def matrixCoeff (c m d : ℂ) (i j k l : ℕ) : ℂ :=
  ∑ h ∈ range (min i j+1), ∑ g ∈ range (min k l+1),
    if i-h = k-g ∧ j-h = l-g then fac m h * fac d g * cross c (i-h) (j-h)
    else 0

theorem first_series (c m d u v : ℂ) :
    Represents (fun i j => partialKernel c m d i j u v)
      (fun x y => Complex.exp (c*(x*u+y*v) + m*x*y + d*u*v)) := by
  refine ((exp_pair c u v (Complex.exp (d*u*v))).couple m).congr
    (fun _ _ => rfl) (fun x y => ?_)
  rw [Complex.exp_add,Complex.exp_add]
  ring

theorem second_series (c m d : ℂ) (i j : ℕ) :
    Represents (matrixCoeff c m d i j) (partialKernel c m d i j) := by
  let f (h k l : ℕ) : ℂ :=
    ∑ g ∈ range (min k l+1), if i-h = k-g ∧ j-h = l-g then
      fac m h * fac d g * cross c (i-h) (j-h) else 0
  let F (h : ℕ) (u v : ℂ) := fac m h *
    (Complex.exp (d*u*v) * cross c (i-h) (j-h) * u^(i-h) * v^(j-h))
  refine finite (range (min i j+1)) (d := f) (D := F) (fun h _ => ?_)
  refine ((single (i-h) (j-h) (fac m h * cross c (i-h) (j-h))).couple d).congr ?_ ?_
  · intro k l
    refine sum_congr rfl fun g _ => ?_
    split <;> ring
  · intro u v
    unfold F
    ring

end Extraction
open Extraction
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem polar_extract (L : PlaneH →L[ℂ] PlaneH) (q r : ℂ)
    (he : ∀ x y u v, ⟪w.pulse x y,L (w.pulse u v)⟫_ℂ =
      let A := conj (minus x y)
      let B := conj (plus x y)
      let C := minus u v
      let D := plus u v
      Complex.exp ((1-q)*(A*C+B*D)-q*conj r*A*B-q*r*C*D))
    (i j k l : ℕ) :
    ⟪w.polar (i,j),L (w.polar (k,l))⟫_ℂ = extract q r i j k l := by
  have h₁ (u v : ℂ) : ⟪w.polar (i,j),L (w.circular u v)⟫_ℂ / den i j =
      partialKernel (1-q) (-q*conj r) (-q*r) i j u v := by
    refine (w.circular_left (L (w.circular u v))).unique
      (first_series (1-q) (-q*conj r) (-q*r) u v) ?_ i j
    intro x y
    rw [circular,circular,he]
    dsimp only
    rw [(inverse_args (conj x) (conj y)).1,(inverse_args (conj x) (conj y)).2,
      (inverse_args u v).1,(inverse_args u v).2,starRingEnd_self_apply,starRingEnd_self_apply]
    congr 1
    ring
  have h₂ := (w.circular_right L i j).unique
    (second_series (1-q) (-q*conj r) (-q*r) i j) h₁ k l
  rw [div_div] at h₂
  have h₃ := (div_eq_iff (mul_ne_zero (den_ne i j) (den_ne k l))).mp h₂
  rw [h₃,den_product,mul_comm]
  rfl

end Strichartz.Free.Gauss.Signed.Coordinates
