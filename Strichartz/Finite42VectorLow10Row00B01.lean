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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_9_1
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
def denominator : ℤ := 14154423500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 249057924599014065034111225703)],#[(Int.negSucc 122552137823186413054628104538),(Int.ofNat 122755430156192123670023877590)],#[(Int.ofNat 39835170249192214072761071060),(Int.ofNat 64685518874868762538192252462),(Int.ofNat 198407321271265552366815848912)],#[(Int.negSucc 10663765023322482323006159369),(Int.negSucc 14844166220917548670308460292),(Int.ofNat 1881588497070122431537631643),(Int.ofNat 21427690015983074883600677542)],#[(Int.ofNat 20301799305494230551468674331),(Int.negSucc 8086352968164676114285063953),(Int.ofNat 5312219569321399834358731871),(Int.ofNat 1121814526255839674986506548),(Int.ofNat 6197505396523069025460781403)],#[(Int.ofNat 6316339639228440967253046141),(Int.negSucc 11060646012139213277217223576),(Int.negSucc 5665130857463298464770822609),(Int.ofNat 3915367013711447132848340947),(Int.ofNat 552897177047473031459449351),(Int.ofNat 4189504988491367083541494184)],#[(Int.ofNat 0),(Int.negSucc 5161070104063761369152275667),(Int.negSucc 68293859029902043563337726294),(Int.negSucc 23540753932032924718250664565),(Int.negSucc 4565695597185313015561222890),(Int.negSucc 2796140750733432519996634579),(Int.ofNat 58641093159699648301992169231)]]
noncomputable def state00 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 15554186182927157473224360547113471257906289514347821293249)],#[(Int.ofNat 0),(Int.ofNat 20992326357174264649518316678246080022804631633572526972126),(Int.ofNat 47828074872289086889795686130449742410236741407876409461536)],#[(Int.ofNat 0),(Int.negSucc 5003924432236805925065213054543208134594200317490190891408),(Int.ofNat 893417421231095014248335822774978146073072328050702552229),(Int.ofNat 5223020119859123208448666085402713964045189724001046465126)],#[(Int.ofNat 0),(Int.ofNat 474058618719427658180711770041980210551279215320930278747),(Int.ofNat 514324749250161243458398229136596638828189097758651519453),(Int.ofNat 495890415038747640800090534097268621913667658859929534714),(Int.ofNat 1131374776708659268274213045879458147404255134621939703748)],#[(Int.ofNat 0),(Int.negSucc 1980660614502974344485367990890363061234249612937321465631),(Int.negSucc 1662558198822028360007848393797114273891920771485445324289),(Int.ofNat 1042509144198642064299890251171158766005577873250023251911),(Int.ofNat 9470363731143626641997924739035517243845543305212562082),(Int.ofNat 1003533271092787719591364255847464409888051375632810819471)],#[(Int.ofNat 0),(Int.negSucc 1285405408828137953193720561862388145455555997087223094603),(Int.negSucc 17009126792845039007610623528092781209795290732663582960384),(Int.negSucc 5863011317808200036770575348340991071322576892340570539897),(Int.negSucc 1137122669785830182324176248889256248099474340249591167372),(Int.negSucc 696401012264397818328815228933413765562892962958794609739),(Int.ofNat 14605028958572234461259994805617377460148209604177212944393)]]
noncomputable def state01 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1217584286613988807570510639118889552465714266982541165825141518425404143950887442817796)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 477561177178149998222240362793814608026005602945970563948588967889494916107383975987685),(Int.ofNat 225652597677469598517652386244593237549294256974631882914789393231054928910025676454131)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 7836290820327744912648995612547997012767569535654171983755943345479142062950225855274),(Int.ofNat 40493894593403364855125041753872258056528038232832078154268606956171515820043088724403),(Int.ofNat 69754384943111051722887537593967531409661859869325859775946359569852747117460215385181)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 63113567991564859987540794841894808662710591152083882028853672275753020808548404697874),(Int.ofNat 25312606677900870774180604301920722499104623254664679358362388354557216918211927698817),(Int.ofNat 4361447392233676329062830994805256695101481319260201661817279195716898103458068118574),(Int.ofNat 46921321167799105585388102783594167037420548663045591368677129509236368721535837405785)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 953912530524915629910296505048111537824140615067114778072660743233616268461255589252286),(Int.negSucc 391982874335526280736318884430724579558873693996893717651153410218962165106657640251145),(Int.negSucc 68569029608544553116169856883550797692861409185717242387719946796129470764262936934862),(Int.negSucc 53714022114385384602199895451390093132243336638461321992719497197368451451261125792595),(Int.ofNat 905480413549239756977169335587077155217774731110206909857829485582473896435125434526047)]]
noncomputable def state02 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3001531463547707053195309060400528128760924154381013520978038795169850134774299352387397570856450903564298564875699)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3410466957623505127812027277780163182091941744083904626963109653211010455901648345713990069375883803634134038723587),(Int.ofNat 5456436908829827907370276539090004540379869711044990987836253926784440896293849139339494859164731148056180545026299)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 43695138420902952510860731830721575998813129938055706423338251283872805032868760247388375001167506276552660042858),(Int.ofNat 373211816863777797706096428131206774047140147040082331251912502583279702293298229587324290821206930325627096861246),(Int.ofNat 3416915566742482944097496052793788230261094763158672951604453716052103585196393671111958826785937458132479645962016)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1396447049997206378089780497045940753278297843299844006867319424188693441518914021384692892753360248658941564095628),(Int.negSucc 5848181829398846304345224042826593007428616879430065545643089658024114964097474470958251187203506164057359820319376),(Int.negSucc 334091792582879793723876554945117917440333703726285811217493715308677520871126338848897220500209502779004473325921),(Int.ofNat 12379278813904904849099306857184674801934843940985316042879648383938968638784074899721564228292805023867376145675707)]]
noncomputable def state03 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3898195996659359091161022610953399525616428866133464709503163007170374475986247607390135583747936374159021012658002998524358448787635611296542)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 797633638811121156345259421637147381117604366489009096216340195701056492437419796200390694205490480065595544115416540337503622259451364510023),(Int.ofNat 8421651321780516317641008828262088875234565242155312305565342362878472462060796458428532082627128829549284152042332635927284415195584660942495)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 10505199010881666544081559633846104224178941131026103556795074825390920465419239081749622785275559469847639909791945011301830396388545200024174),(Int.negSucc 773473418109286133539215585673469344043036956375640769981866021743218216594927051602835468643335674130305103520534755868129763912933406229000),(Int.ofNat 28915230657605237780229676637649952511516877651684609211523699182292252144261622051432165199318507505013306475258269331898981248377943653256262)]]
noncomputable def state04 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 10725534093856102919387100770586940567136667787484358780910953597262352530467614996196336362798034816200709347624512792846427307175755228419037424310885552907276608110539)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1787137398569277252315087665047949602531300765567334583712743271898959476603422712592800952190773469006311130993061304552208642505662225325921596600422441948368712275417),(Int.ofNat 785609000727398461066302411774453673435641863823818432865410897233154205669455056179848086990926946260943707887619801068401533890696025765619530067447482618713927884321)]]
noncomputable def state05 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1342214718003104463854250532086097559378650263001023067330567576160713379903392941288280071210338328365500486973493715581081108554570837505016030868963625634494634486180071476645291228581269898515)]]
noncomputable def state06 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state07 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 7 table07

theorem covered : ∀ i : X, ∃ k : Fin 7, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 9 1 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 9 1 i k := by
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
theorem good : Good 0 9 1 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_9_1
