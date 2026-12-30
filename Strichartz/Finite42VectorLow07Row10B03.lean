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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_4_3
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 4 3
def ordering : List Index := [(0, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1)]
def rep (k : Fin 7) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 7, ordering.getD k.val (0,0) ∈ reps 4 3 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 7 := ⟨loc i, by
  have h : ∀ i : X, loc i < 7 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 1573605000000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 57628235000160000000000000)],#[(Int.ofNat 35629973718169482607655106),(Int.ofNat 96485023266650389923539922)],#[(Int.negSucc 16788327160688522454776507),(Int.ofNat 79699393760529528314109693),(Int.ofNat 430533050647749259261097079)],#[(Int.ofNat 18330084357035268807926145),(Int.negSucc 6790584802819331978025308),(Int.negSucc 34036604139291929737624358),(Int.ofNat 24558222691095918126813186)],#[(Int.negSucc 1593547281511299947329298),(Int.negSucc 17737685855673161722675847),(Int.negSucc 54686412988719261874625159),(Int.negSucc 4975391122008758339077133),(Int.ofNat 50683656483676087940399562)],#[(Int.ofNat 34090258901013836589284964),(Int.ofNat 36365642727590188550849454),(Int.ofNat 25338633862868770837364433),(Int.negSucc 6203130757403726913341651),(Int.negSucc 899731499339896474795928),(Int.ofNat 47620764826358063743547616)],#[(Int.negSucc 21243667387774918317514964),(Int.negSucc 12481925570278554244578569),(Int.ofNat 3349419234835822298462763),(Int.negSucc 6795575510287686598357694),(Int.ofNat 684885774932816057411085),(Int.negSucc 11893478749231308533296145),(Int.ofNat 7932372289174346587020586)]]
noncomputable def state00 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 4290766567648985871841206930154130596925088152128764)],#[(Int.ofNat 0),(Int.ofNat 5191103048509444232439652284669472872249455175049848),(Int.ofNat 24529011889209969875822006002763894504135975771325936)],#[(Int.ofNat 0),(Int.negSucc 1044429840698383805861950576942469211565745280146369),(Int.negSucc 1653737968877606902101817894968690990922335054998339),(Int.ofNat 1079255035892708229085410050766560048451624225438975)],#[(Int.ofNat 0),(Int.negSucc 965413481090839033692226355182110379734702399249305),(Int.negSucc 3178234452137753314254357970438937881793080525307891),(Int.negSucc 257513152699804103205799602531869848338404413377644),(Int.ofNat 2918270273570256590504454604001222947988397256168599)],#[(Int.ofNat 0),(Int.ofNat 881052776348710605134324674053418186242718736373816),(Int.ofNat 2032539166255207734485030603615673475020854144825712),(Int.negSucc 982352798433138525658200917418939301671301270983779),(Int.ofNat 2474501116721139055658152285313553596111857360236),(Int.ofNat 1582154874362562900307296396832595449779423203518704)],#[(Int.ofNat 0),(Int.ofNat 37599970685435838739626932472007464469027713661290),(Int.negSucc 163624519419639794263378448170461639076421020442219),(Int.negSucc 2218807197477690864573728227727724454628347740074),(Int.ofNat 5615969970976034950925218790798984996753784540465),(Int.ofNat 38801932926160393544590869747073999535486719486260),(Int.ofNat 5835210306884758906174531190920159648507001048775)]]
noncomputable def state01 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1358721350588391058942127807573852108346383802411808586452290578389726652344020)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 29049313387847354965466819697749098418468136722487841876772283575722708324313),(Int.ofNat 61428182449525980727045630635383340904931335208975285747071624556319463385394)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 149674916585526967239937744225887470647454126712732674301394054606889873972501),(Int.negSucc 36670140506508963661629793804347816762624546675824927011357182765915688483379),(Int.ofNat 201109635505842015181707897210906567557303688055654824900639031978934418587670)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 71970195665232029399421485218435505375212331802073756368772758458600503343796),(Int.negSucc 57174208689463305480238107139868443763635745979870841610386079670405785452163),(Int.ofNat 14944024131580695791315581670802700361668001731768507004901531051447793114728),(Int.ofNat 104330858736681810274619084109218396247490547827494385491566232678840847934784)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 15569797340140006476323677064078696831917804167620314516365151320201234418517),(Int.ofNat 516242561483530390775850890808946897148959696254907396486966198994796284580),(Int.ofNat 1048033742219539518752311722889535271061408297727792893224479948247853444170),(Int.ofNat 2314186405263387916060094018627925804462462680051487174049463030541868815636),(Int.ofNat 409933906606209241752947435465454200759817215822491784100773765758317541854)]]
noncomputable def state02 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 19255282036695394793334531254093862958494729405743294714737350685057574263244193295514104790855896084431)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 12625356224667612528385651899925049287874251222531209962588804595144377016921366621554699413211551177676),(Int.ofNat 58462601253416275463166785344920109659108781457957706120900805646138165195859803266897431419759950656939)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 17617628945572162058558722122200596143384450396321443120137456588111410528096830509478760128169047835773),(Int.ofNat 7242737910385152571330874399285067566899839093837445655107239504075465575256343176343200303148288782618),(Int.ofNat 31830409339068964335583268118558741138276647224810167752344900406426375754019890383984116692661149119076)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 58063719879224825982173849050500596153725283731626658942733774717351232243967784085713372972315834907),(Int.negSucc 211249501029119666487160691073197479729625493557990053409884278843236179632776140134753322176417297848),(Int.ofNat 993970604522419529802883771848704875422598547654789377519341645679095774342614600528403294860239909182),(Int.ofNat 73312625393017402549455158198540890517059715554539144027136614826308991235822507033866697887370482179)]]
noncomputable def state03 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 711193840823343766401993415477982540018293367251161336682970074752811485274907771872869410238112178244406705848031340187147078219)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 61063204794421454538894221884694457961167690541026004005149491935910415128252033147928909738670014206525694013491715867979449431),(Int.ofNat 222652466138378668900302825099686210998527184937354829732882429072837458053120759301256554342227351404973548266865997922401941534)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 2454214452270369960571286960519455508251467669504719247237428780903583224632937018873985938667330173318969254421169158736329093),(Int.ofNat 14839046570928225897754017465062467380804221797189662163975510158263870488012920112898026961154539790196368981219446732851079823),(Int.ofNat 1036477334088464544047774431185678553361129628295046389988234208047148456340922082584620290626608030748739626704479399422667825)]]
noncomputable def state04 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 8030022478367894929984590398356994096803862873653288403334660160416941616430227370526241503445450661509257976539607738337307235898561955938393366706872662)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 540297270400925715449398741950917813790506666943086779735813318068611783978302436158347942396368177419798680829505440036957160496993190107695562826943259),(Int.ofNat 37969484227012472992140744751262341556855238570666449030155113712189266434274676869724516090572643568171577923197745794133898750423770284053317625254169)]]
noncomputable def state05 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 18243509276224432418697799364543335890897651830639114438539933584284766436222164504345729961237407974084119077528159915047575759392299960334427289285467655130780340346199261063)]]
noncomputable def state06 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state07 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 7 table07

theorem covered : ∀ i : X, ∃ k : Fin 7, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 4 3 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 4 3 i k := by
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
theorem good : Good 10 4 3 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_4_3
