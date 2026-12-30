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

namespace Strichartz.Free.Stability.Hermite.Finite31.VectorLow_0_12_0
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
def denominator : ℤ := 14154423500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 105335854391750400000000000000000)],#[(Int.ofNat 121866279337164063303131818823269),(Int.ofNat 234844343386664085060323369715214)],#[(Int.negSucc 6621085452712499999999999999999),(Int.ofNat 24448640317126567330861682360310),(Int.ofNat 77732772873880079382720248380012)],#[(Int.negSucc 6621085452712499999999999999999),(Int.negSucc 18625637367097855973786348000370),(Int.negSucc 3628140128229570897485434425042),(Int.ofNat 4483000536370730040192623792996)],#[(Int.negSucc 6621085452712499999999999999999),(Int.negSucc 6621085452712499999999999999999),(Int.negSucc 5161905493507821814289789537953),(Int.negSucc 4063461738411472234115152917951),(Int.ofNat 13010185758169034287127612631035)],#[(Int.negSucc 3310542726356249999999999999999),(Int.negSucc 3310542726356249999999999999999),(Int.negSucc 3310542726356249999999999999999),(Int.ofNat 1562180255926647725262304388699),(Int.negSucc 2799396532625981950337041470432),(Int.ofNat 1268859333219060552829285104000)]]
noncomputable def state00 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 9886139520220178342194960457059323995981561038602817976144153639)],#[(Int.ofNat 0),(Int.ofNat 3382205465816617326076578016544513519958553786500000000000000000),(Int.ofNat 8144209272337916230744693200163090941217053004800000000000000000)],#[(Int.ofNat 0),(Int.negSucc 1155060376358670142882015950280935389624372235899999999999999999),(Int.negSucc 426012012832177796103768034891181321906365267199999999999999999),(Int.ofNat 428381919165165071636984737023429326539700198400000000000000000)],#[(Int.ofNat 0),(Int.ofNat 109449356133234227991999586752527555894167162500000000000000000),(Int.negSucc 587572498020237499405538639587400770125294681599999999999999999),(Int.negSucc 471866986575880883658804835506570652676863180799999999999999999),(Int.ofNat 1326600260059997086753283076817215728143013664000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 54724678066617113995999793376263777947083581250000000000000000),(Int.negSucc 370638232867190884791455308124999999999999999999999999999999999),(Int.ofNat 142634205685896194092224995697154963140588729600000000000000000),(Int.negSucc 316796211831521928278983158683791935640715923199999999999999999),(Int.ofNat 122696688824546190973883207771912387206041600000000000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 655764134008044703792641961776288922512132045439152328503292140547713345033550110218674584663668)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 2895146003620673907526126938440020636300774807367176433111040809801402482083666294833821181476),(Int.ofNat 27539330881431194718997483965248134518747366045080711615680275955072910321020274676814356112444)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 58660025495556416183648325433689316712664897251069350370834490743372426152855860823544197714605),(Int.negSucc 43086205319116837042621144920110733445554926682559331842195185416158182371713977943316249227327),(Int.ofNat 124392365473438559185808229511055394870652284843649726760784975013352536183887769703306059586365)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 36542841078681526394330866211695664702124732844489531383507699530091582308081249999999999999999),(Int.ofNat 13986804146771808007585123430331530600444713673849629668761667053238892905564831860380631325661),(Int.negSucc 29789297751862083351874228085560351903854595639604043025864906416898987170577886708064827855686),(Int.ofNat 11487083870786665029995111028171855255826513846806703346089721740820809834771922697510093456000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1825881938983441478634308128117102406185799291408838060407262202075630803849393985466108798171983704548342205595130698657540817)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 2875158437632100242591371037923006644458680360232586641306905312125323109146905301981213244576268965114391366336945516932645993),(Int.ofNat 7903090288272830122170636601924038769731323598691326081421070930249164883413419700552542604424751616994515131928435238556580256)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 917066528344537753859912529644177207178791967911427728578708657979765958128932710148092069871353361340391333749511155255087932),(Int.negSucc 2192803064125717394013934295383323703790708384319862304488419179659917775099556291527730926208049361706661052483968213471328243),(Int.ofNat 626881540567656860000320668565036872237726334973941784551736244171981154166934598772259230665392989680142862109702722401472000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 9399071187919112592132404573010554057931072048869853659385396954812201590716187502423937649355331294739050488160286733932402233835732553254967210337024366587)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 2084725090619473101593295024989699159788855785805103662332234628365248600469541981483456741859376957004186467906440923135127180211348916509759415052654941954),(Int.ofNat 462972354921400586797114557417195789877912685803162855670331691296617064812361063341495772268238920036660671306857740981554455695131194738590559397337887532)]]
noncomputable def state04 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2974682190816362129888936610354960108335316383302652399484413046510874955340040584390753558859764506101929075067596326040185687549812098138842583113868370511108932960667699394533987627)]]
noncomputable def state05 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state06 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 6 table06

theorem covered : ∀ i : X, ∃ k : Fin 6, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 12 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 12 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 12 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 12 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 12 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 12 0 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 12 0 i k := by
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
theorem good : Good 0 12 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite31.VectorLow_0_12_0
