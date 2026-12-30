module

public import Strichartz.Finite31MatrixReindex
import all Strichartz.Finite31MatrixReindex
public import Strichartz.Finite31StoreAVectors
import all Strichartz.Finite31StoreAVectors
public import Strichartz.Finite31LowKq
import all Strichartz.Finite31LowKq
public import Strichartz.Finite31TriangularTrace
import all Strichartz.Finite31TriangularTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_11_0
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 11 0
def ordering : List Index := [(0, 0), (2, 0), (3, 0), (4, 0), (5, 0)]
def rep (k : Fin 5) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 5, ordering.getD k.val (0,0) ∈ reps 11 0 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 5 := ⟨loc i, by
  have h : ∀ i : X, loc i < 5 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 2022060500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 4564323078353280000000000000000)],#[(Int.negSucc 346828212985623568286880586914),(Int.ofNat 1549104371258228024110191992878)],#[(Int.ofNat 929534256729565744727839145078),(Int.negSucc 823823325382309859673728785757),(Int.ofNat 591532535008988605533849830343)],#[(Int.negSucc 157644891731249999999999999999),(Int.negSucc 147360935240035864405375178032),(Int.ofNat 69561518243623952130368410817),(Int.ofNat 41892719445482894923215411004)],#[(Int.negSucc 157644891731249999999999999999),(Int.ofNat 128447902221679263356339145847),(Int.negSucc 87976637254064841549831692721),(Int.negSucc 10534392291757825837638714861),(Int.ofNat 26590162535780308675295382532)]]
noncomputable def state00 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 6950323023189076595351145312064472414355446543411305130782775)],#[(Int.ofNat 0),(Int.negSucc 3437807111357785244103711463525274571638136680816311526545629),(Int.ofNat 1835911666704560003655542845088141888569515202828126068373916)],#[(Int.ofNat 0),(Int.negSucc 727278613649280379390086123685524118916091989999999999999999),(Int.ofNat 464037570347285857765764249466421358235717260000000000000000),(Int.ofNat 166359994291039265455754773029285890711493120000000000000000)],#[(Int.ofNat 0),(Int.ofNat 531602028391014665812899769978784820064234410000000000000000),(Int.negSucc 255017468512022758464977131805966907384540659999999999999999),(Int.negSucc 72934281742654678388897834482809190422447359999999999999999),(Int.ofNat 96514180630269301623028227906454026236904960000000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 206309100949030003503517256329571318382565565091682123138533565380609674849760185287436993)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 158833502016051117602287727685755951295608783061301564261862445043013550100683957239131385),(Int.ofNat 137440208727143796790356181421365015631260550574731341767035464275272937466523593868656100)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 12070015630931682230989378574949701677844972374830252581338247625866234601708693540035060),(Int.negSucc 26355284078130765652355487017565360331475986271653955734191819284305332915405487086102049),(Int.ofNat 85051826622537274809335730609025166576191373430729137737438915155162574080028332221486300)]]
noncomputable def state02 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 449919309308061839880897483047437695744540191157379371426616625994223073998750785493230652491663532934790585291327333)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1058146188447265849935786145868853854684978864748484553832034311067944896866914212704875008942526669326711591639832249),(Int.ofNat 2503665016601361580718250024505701661930131208538973148334019501695768746687519569169626402743872234817143216251972372)]]
noncomputable def state03 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 32833640646025889085424433508912523994337865675837221704558622592653534486613334663173792143084433809055967615759797612555109679110670313143232)]]
noncomputable def state04 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state05 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 5 table05

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 11 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 11 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 11 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 11 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 11 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 11 0 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  obtain ⟨w,rfl⟩ := covered k
  fin_cases v
  · exact baseRow00 w
  · exact baseRow01 w
  · exact baseRow02 w
  · exact baseRow03 w
  · exact baseRow04 w

theorem step00 : Bareiss.FiniteNext.Step state00 state01 ⟨0,by decide⟩ 1 := by
  exact Bareiss.Finite31.step_tables ⟨0,by decide⟩ table00 table01 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step01 : Bareiss.FiniteNext.Step state01 state02 ⟨1,by decide⟩ (state00 ⟨0,by decide⟩ ⟨0,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨1,by decide⟩ table01 table02 (state00 ⟨0,by decide⟩ ⟨0,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step02 : Bareiss.FiniteNext.Step state02 state03 ⟨2,by decide⟩ (state01 ⟨1,by decide⟩ ⟨1,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨2,by decide⟩ table02 table03 (state01 ⟨1,by decide⟩ ⟨1,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step03 : Bareiss.FiniteNext.Step state03 state04 ⟨3,by decide⟩ (state02 ⟨2,by decide⟩ ⟨2,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨3,by decide⟩ table03 table04 (state02 ⟨2,by decide⟩ ⟨2,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step04 : Bareiss.FiniteNext.Step state04 state05 ⟨4,by decide⟩ (state03 ⟨3,by decide⟩ ⟨3,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨4,by decide⟩ table04 table05 (state03 ⟨3,by decide⟩ ⟨3,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 5),(⟨1,by decide⟩ : Fin 5),(⟨2,by decide⟩ : Fin 5),(⟨3,by decide⟩ : Fin 5),(⟨4,by decide⟩ : Fin 5)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 0 11 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_11_0
