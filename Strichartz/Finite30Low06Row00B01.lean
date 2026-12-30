module

public import Strichartz.Finite30Trace
import all Strichartz.Finite30Trace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 0, bidegree (5,1). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_0_5_1
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 5 1
def ordering : List Index := [(0, 0), (2, 0), (2, 1)]
def rep (k : Fin 3) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 3, ordering.getD k.val (0,0) ∈ reps 5 1 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def denominator : ℕ := 99080964500000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 88 704185174449848027155190026336317397198695682450061662111238266252912894370986210644490766410083352909392807360181695618359589080561481670653379851498209502916 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 171 13731600789111810990462437836685780982764194189260093825571590963675703978933728716977942484220119075066732799139534483208547081582123691104113401398007180 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 250 1032222723413424262954913827718517022396349809489200979320847386560568257576 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 3, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 0).matrix (row 0) 5 1 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 0).matrix (row 0) 5 1 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 0).matrix (row 0) 5 1 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 0).matrix (row 0) 5 1 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k

theorem matrix_eq : (data 0).matrix (row 0) 5 1 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem step00 : Bareiss.FiniteNext.Step state00 state01 (rep ⟨0,by decide⟩) 1 := by decide +kernel

theorem pivot00 : state00 (rep ⟨0,by decide⟩) (rep ⟨0,by decide⟩) = 35624498779008435256079202 := by decide +kernel

theorem step01 : Bareiss.FiniteNext.Step state01 state02 (rep ⟨1,by decide⟩) 35624498779008435256079202 := by decide +kernel

theorem pivot01 : state01 (rep ⟨1,by decide⟩) (rep ⟨1,by decide⟩) = 1029693485280807314534978657508761781146825820850886 := by decide +kernel

theorem step02 : Bareiss.FiniteNext.Step state02 state03 (rep ⟨2,by decide⟩) 1029693485280807314534978657508761781146825820850886 := by decide +kernel

theorem pivot02 : state02 (rep ⟨2,by decide⟩) (rep ⟨2,by decide⟩) = 516111361706712131477456913859258511198174904744600489660423693280284128788 := by decide +kernel

theorem run03 : Bareiss.run state03 516111361706712131477456913859258511198174904744600489660423693280284128788 [] = true := Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

theorem run02 : Bareiss.run state02 1029693485280807314534978657508761781146825820850886 [rep ⟨2,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step02
  simpa only [pivot02] using run03

theorem run01 : Bareiss.run state01 35624498779008435256079202 [rep ⟨1,by decide⟩,rep ⟨2,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step01
  simpa only [pivot01] using run02

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  simpa only [pivot00] using run01

theorem pivot_order : pivots 5 1 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩] := by decide +kernel

theorem checked : cachedAt 0 5 1 = true := by
  have hc : Bareiss.common ((data 0).matrix (row 0) 5 1) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 0).matrix (row 0) 5 1) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 0 5 1 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_0_5_1
