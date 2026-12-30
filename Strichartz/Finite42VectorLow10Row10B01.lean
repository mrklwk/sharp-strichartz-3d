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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_9_1
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 9 1
def ordering : List Index := [(0, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)]
def rep (k : Fin 7) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 7, ordering.getD k.val (0,0) ∈ reps 9 1 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 7 := ⟨loc i, by
  have h : ∀ i : X, loc i < 7 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 1445000000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 52927749000000000000000000)],#[(Int.negSucc 12289724999999999999999999),(Int.ofNat 25059973511021000134400145)],#[(Int.ofNat 8193150000000000000000000),(Int.ofNat 3641400000000000000000000),(Int.ofNat 49690769605428248604496980)],#[(Int.negSucc 8193149999999999999999999),(Int.negSucc 5462099999999999999999999),(Int.negSucc 2214634119906441022890308),(Int.ofNat 27166534516415705796133254)],#[(Int.ofNat 4096575000000000000000000),(Int.ofNat 1365525000000000000000000),(Int.negSucc 5462099999999999999999999),(Int.ofNat 0),(Int.ofNat 7698580496801207826708663)],#[(Int.negSucc 4096574999999999999999999),(Int.negSucc 3186224999999999999999999),(Int.negSucc 910349999999999999999999),(Int.negSucc 2731049999999999999999999),(Int.negSucc 2534391698137732631979908),(Int.ofNat 9086866299107314678129527)],#[(Int.ofNat 0),(Int.negSucc 910349999999999999999999),(Int.negSucc 3186224999999999999999999),(Int.negSucc 1365524999999999999999999),(Int.negSucc 2731049999999999999999999),(Int.negSucc 1820699999999999999999999),(Int.ofNat 12204035790724142176787307)]]
noncomputable def state00 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 1175330647362343228842497140123605000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 293422665592350000000000000000000000000000000000000),(Int.ofNat 2562892874370435379648416428698020000000000000000000)],#[(Int.ofNat 0),(Int.negSucc 389788218196649999999999999999999999999999999999999),(Int.negSucc 50087891902744013942841529284440999999999999999999),(Int.ofNat 1370735813162186856035586038265246000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 122619944645100000000000000000000000000000000000000),(Int.negSucc 322660511274149999999999999999999999999999999999999),(Int.ofNat 33563853461250000000000000000000000000000000000000),(Int.ofNat 390686609460364630748871611389587000000000000000000)],#[(Int.ofNat 0),(Int.negSucc 218985497249399999999999999999999999999999999999999),(Int.negSucc 14618922840899999999999999999999999999999999999999),(Int.negSucc 178112182367699999999999999999999999999999999999999),(Int.negSucc 117357720936092680174541996594840999999999999999999),(Int.ofNat 464165451945085875348055394544723000000000000000000)],#[(Int.ofNat 0),(Int.negSucc 48182776302149999999999999999999999999999999999999),(Int.negSucc 168639717057524999999999999999999999999999999999999),(Int.negSucc 72274164453224999999999999999999999999999999999999),(Int.negSucc 144548328906449999999999999999999999999999999999999),(Int.negSucc 96365552604299999999999999999999999999999999999999),(Int.ofNat 645932143118463925373312211281943000000000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 55285738308478230486134925773898742788528095457396049212900000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1048653393226422621152175546234550829767752491149383356055000000000000000000),(Int.ofNat 27568392443852879586705314943352502093229164868824610860670000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 7844887917048257819393026651019894751749999999999999999999999999999999999999),(Int.ofNat 1648368521305736439132423021950751881250000000000000000000000000000000000000),(Int.ofNat 8391633938335105497995570623114446411213941484144144290115000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 889386780508085355755655750439228069500000000000000000000000000000000000000),(Int.negSucc 5567942694655304569262724836485323316499999999999999999999999999999999999999),(Int.negSucc 2098750441285268048446593213102329871957312311936136651944999999999999999999),(Int.ofNat 9401367761026175965890978996307306152973462677842980184835000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3477750568270086231818685450290333341124999999999999999999999999999999999999),(Int.negSucc 1959787086674784065065150907267285717624999999999999999999999999999999999999),(Int.negSucc 3098259697871260690130301814534571435249999999999999999999999999999999999999),(Int.negSucc 2339277957073609606753534543023047623499999999999999999999999999999999999999),(Int.ofNat 14299914095938350103983797303216896644616134129563775081735000000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1295838970688913860130927670772062978535955171942184556596256495710903621544771747595000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 84536074390226218066117301070821600181508939985593193179907834250000000000000000000000000000000000000),(Int.ofNat 342367836971951915920555566130979145270999326468976215807503729020381276578761352700000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 262700953039471703945039906906968912704218675722289785415505694499999999999999999999999999999999999999),(Int.negSucc 92785658494013514872695512741447483961664100294210268702631465762859701328063626099999999999999999999),(Int.ofNat 441552809073071723383373653897059082997093903919341261531108071917164655012599298300000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 89082439324622742939461302918073656261354867868348296117798930124999999999999999999999999999999999999),(Int.negSucc 168950021617642001991879065715015929269194998848921480202890544999999999999999999999999999999999999999),(Int.negSucc 107404366479794524583452487159632154950634665899280986801927029999999999999999999999999999999999999999),(Int.ofNat 662355364657366749692621114515293817149984774870417745169095109312108604588060660300000000000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 7895476318862409199178151503015654624268444698225518541639346192994568130929809272786531958831593259435915485000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1773107638394595354965474166661139365900962977225224525538621782187544579567367303894525645285043010859068854999999999999999999),(Int.ofNat 9101253999334553886365569991123369716009817234527443971107819093434776440828483805069837681969484349560737565000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3823795229317699431949236727581987207395484920544645159423154364572773335619848881269324749999999999999999999999999999999999999),(Int.negSucc 2940736804656163584828746199099150714609712357656584196664110936237502223746565920846216499999999999999999999999999999999999999),(Int.ofNat 15381366677732337681301872323629339705349310615039937199076742385010258119531366823330602317344315677003776665000000000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 53027286785358269624067158277076783233007655096410880325737643541741661627688184238984548229167309675501561820483137401685737847391400000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 23149881280373596375340578391858866760589870071372468568675456164601735352765933676994800869170398562261631319987249999999999999999999999999999999999999),(Int.ofNat 82434475900375176738604555136238028064821361662501703440176556063343252919568850686219431075235642906170266267701889716166707672748895000000000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 485766714556761692454494650395363320633559983451418263871529042919906938554291906043784899478115934418574838549135600775933639643685017469490557527102580959800000000000000000000)]]
noncomputable def state06 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state07 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 7 table07

theorem covered : ∀ i : X, ∃ k : Fin 7, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 9 1 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 9 1 i k := by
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
  · exact baseRow06 w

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

theorem step06 : Bareiss.FiniteNext.Step state06 state07 ⟨6,by decide⟩ (state05 ⟨5,by decide⟩ ⟨5,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨6,by decide⟩ table06 table07 (state05 ⟨5,by decide⟩ ⟨5,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 7),(⟨1,by decide⟩ : Fin 7),(⟨2,by decide⟩ : Fin 7),(⟨3,by decide⟩ : Fin 7),(⟨4,by decide⟩ : Fin 7),(⟨5,by decide⟩ : Fin 7),(⟨6,by decide⟩ : Fin 7)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  apply Bareiss.FiniteNext.run_cons_of_step step05
  apply Bareiss.FiniteNext.run_cons_of_step step06
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 10 9 1 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_9_1
