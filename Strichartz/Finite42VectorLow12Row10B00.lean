module

public import Strichartz.Finite31MatrixReindex
import all Strichartz.Finite31MatrixReindex
public import Strichartz.Finite37StoreCVectors
import all Strichartz.Finite37StoreCVectors
public import Strichartz.Finite31LowKq
import all Strichartz.Finite31LowKq
public import Strichartz.Finite31TriangularTrace
import all Strichartz.Finite31TriangularTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_12_0
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 12 0
def ordering : List Index := [(0, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
def rep (k : Fin 6) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 6, ordering.getD k.val (0,0) ∈ reps 12 0 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 6 := ⟨loc i, by
  have h : ∀ i : X, loc i < 6 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 2257812500000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 150353263757812500000000000)],#[(Int.negSucc 1056148242187499999999999),(Int.ofNat 83053373159519365836324420)],#[(Int.negSucc 1056148242187499999999999),(Int.negSucc 1056148242187499999999999),(Int.ofNat 29554773321413632488299082)],#[(Int.negSucc 1056148242187499999999999),(Int.negSucc 1056148242187499999999999),(Int.negSucc 1056148242187499999999999),(Int.ofNat 13680225774495690769016280)],#[(Int.negSucc 1056148242187499999999999),(Int.negSucc 1056148242187499999999999),(Int.negSucc 1056148242187499999999999),(Int.negSucc 1056148242187499999999999),(Int.ofNat 8431591471545151025266185)],#[(Int.negSucc 528074121093749999999999),(Int.negSucc 528074121093749999999999),(Int.negSucc 528074121093749999999999),(Int.negSucc 528074121093749999999999),(Int.negSucc 528074121093749999999999),(Int.ofNat 3646892123776143913462200)]]
noncomputable def state00 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 12486230271519764766475584740172059531250000000000000)],#[(Int.ofNat 0),(Int.negSucc 159910784334442968749999999999999999999999999999999),(Int.ofNat 4442541179387388328777559512393714078125000000000000)],#[(Int.ofNat 0),(Int.negSucc 159910784334442968749999999999999999999999999999999),(Int.negSucc 159910784334442968749999999999999999999999999999999),(Int.ofNat 2055751145029699635140807502766789687500000000000000)],#[(Int.ofNat 0),(Int.negSucc 159910784334442968749999999999999999999999999999999),(Int.negSucc 159910784334442968749999999999999999999999999999999),(Int.negSucc 159910784334442968749999999999999999999999999999999),(Int.ofNat 1266601847309874774352090963396185820312500000000000)],#[(Int.ofNat 0),(Int.negSucc 79955392167221484374999999999999999999999999999999),(Int.negSucc 79955392167221484374999999999999999999999999999999),(Int.negSucc 79955392167221484374999999999999999999999999999999),(Int.negSucc 79955392167221484374999999999999999999999999999999),(Int.ofNat 548043271105034619957044167516673437500000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 368764995929212028851591175685175960354339936873114566158725312500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 13450019537341561891797959208103570612921874999999999999999999999999999999999),(Int.ofNat 170551739802205401704639098373701980761356802063038468160418750000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 13450019537341561891797959208103570612921874999999999999999999999999999999999),(Int.negSucc 13450019537341561891797959208103570612921874999999999999999999999999999999999),(Int.ofNat 105016083284567332557649248344865376436444636147244031697575781250000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 6725009768670780945898979604051785306460937499999999999999999999999999999999),(Int.negSucc 6725009768670780945898979604051785306460937499999999999999999999999999999999),(Int.negSucc 6725009768670780945898979604051785306460937499999999999999999999999999999999),(Int.ofNat 45470257486728790120619964286157149647795297619663190446593750000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 5022541411187057414156503628198992675535018692890997391552446976639105227443704360587500000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 411717493086465344321890623111821677038195876271998068774428900218749999999999999999999999999999999999),(Int.ofNat 3087028803825579010960470488498647419055148736459689123523917766581025726189530609807812500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 205858746543232672160945311555910838519097938135999034387214450109374999999999999999999999999999999999),(Int.negSucc 205858746543232672160945311555910838519097938135999034387214450109374999999999999999999999999999999999),(Int.ofNat 1339284411464698253987011953670717859890889081434860254689068380748894088387898151937500000000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 41585342643452948082183017815958940327598751626225761037014848252484769382130791149009152865936003922410483687500000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3033611483666664566034399660642833959037214277241939214537376026530634656217959891607155624999999999999999999999999999999999999),(Int.ofNat 18125998042649050510551592918443991385318071020091823268466268379044451340807202311550212910474814446851042500000000000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 148246272109542871971496788526676489825395218030892536179322769261072424353089317546917291944588124099002037277695765293478607247862500000000000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state06 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 6 table06

theorem covered : ∀ i : X, ∃ k : Fin 6, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 12 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 12 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 12 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 12 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 12 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 12 0 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 12 0 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  obtain ⟨w,rfl⟩ := covered k
  fin_cases v
  · exact baseRow00 w
  · exact baseRow01 w
  · exact baseRow02 w
  · exact baseRow03 w
  · exact baseRow04 w
  · exact baseRow05 w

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

theorem step05 : Bareiss.FiniteNext.Step state05 state06 ⟨5,by decide⟩ (state04 ⟨4,by decide⟩ ⟨4,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨5,by decide⟩ table05 table06 (state04 ⟨4,by decide⟩ ⟨4,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 6),(⟨1,by decide⟩ : Fin 6),(⟨2,by decide⟩ : Fin 6),(⟨3,by decide⟩ : Fin 6),(⟨4,by decide⟩ : Fin 6),(⟨5,by decide⟩ : Fin 6)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  apply Bareiss.FiniteNext.run_cons_of_step step05
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 10 12 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_12_0
