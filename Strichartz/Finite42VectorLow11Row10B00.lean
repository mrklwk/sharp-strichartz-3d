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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_11_0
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
def denominator : ℤ := 2257812500000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 12441426292968750000000000)],#[(Int.negSucc 176024707031249999999999),(Int.ofNat 8234927433139436583632442)],#[(Int.negSucc 176024707031249999999999),(Int.negSucc 176024707031249999999999),(Int.ofNat 3225188800035542498699898)],#[(Int.negSucc 176024707031249999999999),(Int.negSucc 176024707031249999999999),(Int.negSucc 176024707031249999999999),(Int.ofNat 1666022045054148846127035)],#[(Int.negSucc 176024707031249999999999),(Int.negSucc 176024707031249999999999),(Int.negSucc 176024707031249999999999),(Int.negSucc 176024707031249999999999),(Int.ofNat 1179366680644843003609455)]]
noncomputable def state00 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 102423257989865206971336673390858992187500000000000)],#[(Int.ofNat 0),(Int.negSucc 2220983115756152343749999999999999999999999999999),(Int.ofNat 40094964039065093234654242028033742187500000000000)],#[(Int.ofNat 0),(Int.negSucc 2220983115756152343749999999999999999999999999999),(Int.negSucc 2220983115756152343749999999999999999999999999999),(Int.ofNat 20696705778516817480844085753189785156250000000000)],#[(Int.ofNat 0),(Int.negSucc 2220983115756152343749999999999999999999999999999),(Int.negSucc 2220983115756152343749999999999999999999999999999),(Int.negSucc 2220983115756152343749999999999999999999999999999),(Int.ofNat 14642018932140591338005139434037519531250000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 329682785822164147092224412425453182597306736549381036289046875000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 18680582690752169294163832233477181406835937499999999999999999999999999999),(Int.ofNat 169987847027483912174100751034285285194803831685743287697539062500000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 18680582690752169294163832233477181406835937499999999999999999999999999999),(Int.negSucc 18680582690752169294163832233477181406835937499999999999999999999999999999),(Int.ofNat 120143019086437713659592328802406027287173892621526381146132812500000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 543754454674519241271295371631030592013461098279095997213146419076044345509885319765625000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 63536650167664404987946083813552727937993190782715751354078533984374999999999999999999999999999999),(Int.ofNat 383312558400758818585895583858805066538861434466268426038872502569507322198056688203125000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 619962624796621421226651341732542692809117534960956580220306045736782121298605369927052444165558819979633984375000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state05 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 5 table05

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 11 0 i k := by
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
theorem good : Good 10 11 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_11_0
