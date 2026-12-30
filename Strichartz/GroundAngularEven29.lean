module

public import Strichartz.GroundRadialFourMass29
import all Strichartz.GroundRadialFourMass29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The entire even coefficient mass is invariant under the physical
Cartesian-to-angular basis change, by an exact sum of homogeneous shells. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Signed SpectralNextIdentificationTwo

theorem evenMass_shell_hasSum (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    HasSum (fun n : ℕ => if n%2=0 then
      ∑ i : Fin (n+1),‖b.repr g (n-i.val,i.val)‖^2 else 0) (evenMass b g) := by
  have hs := Angular.cart.hasSum_iff.mpr (even_square_summable b g).hasSum
  change HasSum (fun e : Angular.Energy => if pairDegree (Angular.cart e)%2=0 then
    ‖b.repr g (Angular.cart e)‖^2 else 0) (evenMass b g) at hs
  have he (e : Angular.Energy) : pairDegree (Angular.cart e)=e.1 := by
    change e.1-e.2.val+e.2.val=e.1
    have hi := e.2.isLt
    omega
  simp only [he] at hs
  have ht : HasSum (fun n : ℕ => ∑ i : Fin (n+1),
      if n%2=0 then ‖b.repr g (Angular.cart ⟨n,i⟩)‖^2 else 0) (evenMass b g) := by
    apply hs.sigma
    intro n
    exact hasSum_fintype _
  refine ht.congr_fun fun n => ?_
  by_cases hn : n%2=0
  · simp only [hn,if_true]
    rfl
  · simp [hn]

theorem evenMass_eq_shell_tsum (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    evenMass b g=∑' n : ℕ,if n%2=0 then
      ∑ i : Fin (n+1),‖b.repr g (n-i.val,i.val)‖^2 else 0 :=
  (evenMass_shell_hasSum b g).tsum_eq.symm

/-- Reindexing by half the even total degree gives an ordinary nonnegative
shell series, directly suited to weighted radial coefficient estimates. -/
theorem evenMass_even_shell_hasSum (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    HasSum (fun n : ℕ => ∑ i : Fin (2*n+1),‖b.repr g (2*n-i.val,i.val)‖^2)
      (evenMass b g) := by
  have hi : Function.Injective (fun n : ℕ => 2*n) := by intro i j hij; change 2*i=2*j at hij; omega
  have hz : ∀ k : ℕ,k∉Set.range (fun n : ℕ => 2*n) →
      (if k%2=0 then ∑ i : Fin (k+1),‖b.repr g (k-i.val,i.val)‖^2 else 0)=0 := by
    intro k hk
    have hn : k%2≠0 := by
      intro he
      apply hk
      refine ⟨k/2,?_⟩
      change 2*(k/2)=k
      omega
    rw [if_neg hn]
  have ht := (hi.hasSum_iff hz).mpr (evenMass_shell_hasSum b g)
  change HasSum (fun n : ℕ => if (2*n)%2=0 then
    ∑ i : Fin (2*n+1),‖b.repr g (2*n-i.val,i.val)‖^2 else 0) (evenMass b g) at ht
  simpa using ht

theorem evenMass_eq_even_shell_tsum (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    evenMass b g=∑' n : ℕ,∑ i : Fin (2*n+1),‖b.repr g (2*n-i.val,i.val)‖^2 :=
  (evenMass_even_shell_hasSum b g).tsum_eq.symm

/-- The actual angular and Cartesian bases have exactly the same even mass. -/
theorem angular_evenMass {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    evenMass (angularBasis ha c d) g=evenMass (shiftedBasis ha c d) g := by
  rw [evenMass_eq_shell_tsum,evenMass_eq_shell_tsum]
  apply tsum_congr
  intro n
  rw [angular_shell_mass]

end Strichartz.SpectralNextPlaneLimit
