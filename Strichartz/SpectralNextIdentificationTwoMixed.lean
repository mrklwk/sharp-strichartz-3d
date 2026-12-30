module

public import Strichartz.SpectralNextIdentificationTwoDerivatives
import all Strichartz.SpectralNextIdentificationTwoDerivatives
public import Mathlib.Data.Nat.Choose.Multinomial
import all Mathlib.Data.Nat.Choose.Multinomial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The commuting coordinate derivatives give an explicit finite
multinomial expansion of every Laplacian power. -/
noncomputable section
open Finset MvPolynomial
open scoped Function
namespace Strichartz.SpectralNextIdentificationTwo
open SpectralNextTwo
set_option maxHeartbeats 2000000

def shift (v : Fin 2 → ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2*v 0)+Finsupp.single 1 (2*v 1)

def ascWeight (n : Fin 2 →₀ ℕ) (v : Fin 2 → ℕ) : ℝ :=
  ∏ i : Fin 2,((n i+1).ascFactorial (2*v i):ℝ)

def mixed (v : Fin 2 → ℕ) : Module.End ℝ Poly :=
  D 0^(2*v 0)*D 1^(2*v 1)

theorem coeff_mixed (n : Fin 2 →₀ ℕ) (v : Fin 2 → ℕ) (p : Poly) :
    ((mixed v p)).coeff n=ascWeight n v*(p).coeff (n+shift v) := by
  simp only [mixed,Module.End.mul_apply,Module.End.pow_apply]
  change (((pderiv 0)^[2*v 0] ((pderiv 1)^[2*v 1] p))).coeff n=_
  rw [coeff_iterated_partial,coeff_iterated_partial]
  simp only [Finsupp.add_apply,Finsupp.single_apply,
    if_neg (by decide : (0:Fin 2)≠1),Nat.add_zero]
  change ((n 0+1).ascFactorial (2*v 0):ℝ)*(((n 1+1).ascFactorial (2*v 1):ℝ)*
    (p).coeff (n+Finsupp.single 0 (2*v 0)+Finsupp.single 1 (2*v 1)))=_
  have he : n+Finsupp.single 0 (2*v 0)+Finsupp.single 1 (2*v 1)=n+shift v := by
    unfold shift
    abel
  rw [he]
  simp only [ascWeight,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change ((n 0+1).ascFactorial (2*v 0):ℝ)*(((n 1+1).ascFactorial (2*v 1):ℝ)*
    (p).coeff (n+shift v))=
      (((n 0+1).ascFactorial (2*v 0):ℝ)*((n 1+1).ascFactorial (2*v 1):ℝ))*
        (p).coeff (n+shift v)
  ring

def laplaceMap : Module.End ℝ Poly := ∑ i : Fin 2,D i^2

theorem laplaceMap_apply (p : Poly) : laplaceMap p=laplacian p := by
  simp only [laplaceMap,LinearMap.sum_apply,pow_two,Module.End.mul_apply,D,laplacian]
  rfl

theorem laplaceMap_power (k : ℕ) (p : Poly) :
    (laplaceMap^k) p=laplacian^[k] p := by
  rw [Module.End.pow_apply]
  have he : (laplaceMap : Poly → Poly)=laplacian := funext laplaceMap_apply
  rw [he]

theorem square_commute (i j : Fin 2) : Commute (D i^2) (D j^2) :=
  (D_commute i j).pow_pow 2 2

theorem mixed_noncommProd (v : Fin 2 → ℕ)
    (hc : (↑(univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      (Commute on (fun i => (D i^2)^v i))) :
    (univ : Finset (Fin 2)).noncommProd (fun i => (D i^2)^v i) hc=mixed v := by
  have hs : (univ : Finset (Fin 2))=([0,1] : List (Fin 2)).toFinset := by decide
  revert hc
  rw [hs]
  intro hc
  rw [Finset.noncommProd_toFinset _ _ _ (by decide)]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←pow_mul,mixed]

theorem laplaceMap_multinomial (k : ℕ) :
    laplaceMap^k=∑ v ∈ piAntidiag (univ : Finset (Fin 2)) k,
      (Nat.multinomial univ v : Module.End ℝ Poly)*mixed v := by
  have hc : (↑(univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      (Commute on (fun i => D i^2)) := by
    intro i hi j hj hij
    exact square_commute i j
  rw [laplaceMap,Finset.sum_pow_eq_sum_piAntidiag_of_commute _ _ hc]
  apply sum_congr rfl
  intro v hv
  rw [mixed_noncommProd]

theorem coeff_nat_mul (t : ℕ) (n : Fin 2 →₀ ℕ) (p : Poly) :
    (((t:Poly)*p)).coeff n=(t:ℝ)*(p).coeff n := by
  rw [←map_natCast C t,coeff_C_mul]

theorem coeff_laplacian_power (k : ℕ) (n : Fin 2 →₀ ℕ) (p : Poly) :
    ((laplacian^[k] p)).coeff n=
      ∑ v ∈ piAntidiag (univ : Finset (Fin 2)) k,
        (Nat.multinomial univ v:ℝ)*ascWeight n v*(p).coeff (n+shift v) := by
  rw [←laplaceMap_power,laplaceMap_multinomial]
  simp only [LinearMap.sum_apply,Module.End.mul_apply,Module.End.natCast_apply,
    coeff_sum,nsmul_eq_mul,coeff_nat_mul,coeff_mixed]
  apply sum_congr rfl
  intro v hv
  ring

end Strichartz.SpectralNextIdentificationTwo
