module

public import Strichartz.Finite30TraceBatch
import all Strichartz.Finite30TraceBatch

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 0, bidegree (7,0). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_0_7_0
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 7 0
def ordering : List Index := [(0, 0), (2, 0), (3, 0)]
def rep (k : Fin 3) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 3, ordering.getD k.val (0,0) ∈ reps 7 0 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def denominator : ℕ := 14154423500000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 93 214626896568415579294595514973666147621191908107038527350673035977873458261884134111283018366798730545048282525537794395843376356492274421318538316929384400042775540500 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 182 20770596302836626149034666515593869753554545835426029755095223327271774225938067076223918499724377270935057495817381291216019445621558257932592269471134104269019322 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 258 370430487563489742939181275678030889831128756756470656271861594960138782018394 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 3, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 0).matrix (row 0) 7 0 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 0).matrix (row 0) 7 0 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 0).matrix (row 0) 7 0 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 0).matrix (row 0) 7 0 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k

theorem matrix_eq : (data 0).matrix (row 0) 7 0 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩] = true := by
  apply Bareiss.Finite30.run_of_trace (ms := [state01,state02,state03])
  decide +kernel

theorem pivot_order : pivots 7 0 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩] := by decide +kernel

theorem checked : cachedAt 0 7 0 = true := by
  have hc : Bareiss.common ((data 0).matrix (row 0) 7 0) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 0).matrix (row 0) 7 0) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 0 7 0 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_0_7_0
