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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_13_0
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
def denominator : ℤ := 14154423500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 844054364032513920000000000000000)],#[(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 3875646918678931671930812575494349)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 756183566071036977746668361871983),(Int.ofNat 904532638521766053873087977132856)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 67628134232953227462226866544488),(Int.ofNat 298370558142502355392410999966523)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 79768236921137399944384736018693),(Int.ofNat 30857644092907725906621109718501)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 15219566258886861369256440210739),(Int.ofNat 14738653362068354548541574486393)]]
noncomputable def state00 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 3269404507018945750315332027002146916403653223838080000000000000000)],#[(Int.ofNat 0),(Int.negSucc 640112227093099703142854651386838759922612738017279999999999999999),(Int.ofNat 761622532812968932507064705512702087225043509355520000000000000000)],#[(Int.ofNat 0),(Int.negSucc 38177802602634277680832200528562499999999999999999999999999999999),(Int.ofNat 55229633689528703895716810989806843906310159272960000000000000000),(Int.ofNat 249988783557823927309184183709825511916403531500160000000000000000)],#[(Int.ofNat 0),(Int.negSucc 38177802602634277680832200528562499999999999999999999999999999999),(Int.negSucc 38177802602634277680832200528562499999999999999999999999999999999),(Int.negSucc 69180916625637640438326124938928886036748935220479999999999999999),(Int.ofNat 24193341019208774374364755043370886820062564033920000000000000000)],#[(Int.ofNat 0),(Int.negSucc 38177802602634277680832200528562499999999999999999999999999999999),(Int.negSucc 38177802602634277680832200528562499999999999999999999999999999999),(Int.negSucc 38177802602634277680832200528562499999999999999999999999999999999),(Int.ofNat 10993953178323340782900137018027926971492750986880000000000000000),(Int.ofNat 10588036549044162021457863818431487138576623090560000000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2464661717064093832234254195796329890793828709569018015882297887593776802445052072960000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 184976159959814252395486467465694905565466641953972241593010413995924546398428503040000000000000000),(Int.ofNat 966592847359699021701628291665744168137266966044638101509678936264979711905572595840000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 176833109935648141130950455464200776897712313036577220279292386312499999999999999999999999999999999),(Int.negSucc 269695833500078269416685216132945425280909618940941108009062757351543980913309067519999999999999999),(Int.ofNat 91984920480182485662081235145735508781516259772126600378959024885946571011604318080000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 176833109935648141130950455464200776897712313036577220279292386312499999999999999999999999999999999),(Int.negSucc 149606743226119439368217035051312138344654902685211839172531843312499999999999999999999999999999999),(Int.ofNat 40857718328521598093529627178365035390172494115816474587694239599342033973613141120000000000000000),(Int.ofNat 39285419536179634677207657753124590608777213645850025076896096672456826840195245440000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 718206695464233540024419597970741163590022678981092610214215250798376802571843388474443956630101815002215340350274560000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 193307094638450209109838632890525146367248862919996305734778571157920120071268550984645336424022351013490142011914239999999999999999),(Int.ofNat 59779009561402404994412622476637037207698387217133615125828169151674605815078310680860114619533364283316472113832960000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 102777157825842400809402576742700337922626093574678282597179404967278663798794166197300461596792999999999999999999999999999999999999),(Int.ofNat 21236437795422595652767062949537222560982730354302626209148128841317420953480715189865956378288032206297691203517440000000000000000),(Int.ofNat 20051150189391627244119776251396106084268543974840209754889257024944779616168523002535220748273400725097451963233280000000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2258343219730446533904654385590201068885261255299005795575726983146440689892674473049868768437625823491735771460325499626855713529011186888296832000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1872631010606479575902684727568499290078164372778402850134548753564395525364981002412130251565464482921514873894671726576224745061244341757089500159999999999999999),(Int.ofNat 1557100562909454524098231667220371487081155957057047677095346070301333131836541908351436465598912699404324161337031146762888961832084513548534062080000000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 13534539376161114141752609011553488823142503479577223971735288074846434356825251974587391113115996789530398781755935499383515317846750726964260167065742657555316661243581194240000000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state06 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 6 table06

theorem covered : ∀ i : X, ∃ k : Fin 6, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 13 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 13 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 13 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 13 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 13 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 13 0 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 13 0 i k := by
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
theorem good : Good 0 13 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_13_0
