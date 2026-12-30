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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_13_0
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 13 0
def ordering : List Index := [(0, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
def rep (k : Fin 6) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 6, ordering.getD k.val (0,0) ∈ reps 13 0 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 6 := ⟨loc i, by
  have h : ∀ i : X, loc i < 6 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 112890625000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 98072869621289062500000000)],#[(Int.negSucc 343248178710937499999999),(Int.ofNat 45916988592227838709978431)],#[(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.ofNat 14962212603089628744149541)],#[(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.ofNat 6288120128796498346057326)],#[(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.ofNat 3451847706782122910106474)],#[(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.negSucc 343248178710937499999999),(Int.ofNat 2394402250315175739423540)]]
noncomputable def state00 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 4503093016295589663557673172683341541210937500000000)],#[(Int.ofNat 0),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.ofNat 1467269306556628820495253314699943437695312500000000)],#[(Int.ofNat 0),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.ofNat 616576166242273993971353327864144391796875000000000)],#[(Int.ofNat 0),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.ofNat 338414790787600401656611853104822756640625000000000)],#[(Int.ofNat 0),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.negSucc 33781153190651077148437499999999999999999999999999),(Int.ofNat 234708080403892992663069656476549207031250000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 67359189412717293039659464334098639743555982945862338523507974804687500000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1562724144994872722303275385491533610588860351562499999999999999999999999999),(Int.ofNat 28298944169025765931088659995753319861879067665063873671957083203125000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1562724144994872722303275385491533610588860351562499999999999999999999999999),(Int.negSucc 1562724144994872722303275385491533610588860351562499999999999999999999999999),(Int.ofNat 15526945633141054442875286978856475287517215345547470347493268359375000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1562724144994872722303275385491533610588860351562499999999999999999999999999),(Int.negSucc 1562724144994872722303275385491533610588860351562499999999999999999999999999),(Int.negSucc 1562724144994872722303275385491533610588860351562499999999999999999999999999),(Int.ofNat 10765170383011242657024351885599052596806169139347259536716042968750000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 422765380776892020986707508116019131833861749458384712538265797886045359227524404491778515625000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 23918213113991846096699833386402390550437691687176387807864478922083007812499999999999999999999999999),(Int.ofNat 231716369476359268942724991562993925128484828555704777276472884188007585475858376781229296875000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 23918213113991846096699833386402390550437691687176387807864478922083007812499999999999999999999999999),(Int.negSucc 23918213113991846096699833386402390550437691687176387807864478922083007812499999999999999999999999999),(Int.ofNat 160487700680584875889552480558192896236610458163342840995491283210744723496164850656589843750000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1445824676698955618790906508539059047571226294730738232794949855120116319251498720179515543341099918112111531922656250000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 158610480416334265169754814756922671777036350226671515620077619687137651353695896707747877380859374999999999999999999999999999),(Int.ofNat 998773345644912302979393034529881841811380970210374793560826146729684012023176491124143954492957250317028731882812500000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3356220564837329514530489847377371350269092498924889391104577516256500736176634179263972772082094637053531147289045163083237420401615578125000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state06 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 6 table06

theorem covered : ∀ i : X, ∃ k : Fin 6, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 13 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 13 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 13 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 13 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 13 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 13 0 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 13 0 i k := by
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
theorem good : Good 10 13 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_13_0
