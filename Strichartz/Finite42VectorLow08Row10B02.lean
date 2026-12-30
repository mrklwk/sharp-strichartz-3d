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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_6_2
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 6 2
def ordering : List Index := [(0, 0), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]
def rep (k : Fin 8) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 8, ordering.getD k.val (0,0) ∈ reps 6 2 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 8 := ⟨loc i, by
  have h : ∀ i : X, loc i < 8 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 1445000000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 225529588800000000000000)],#[(Int.ofNat 260779451648823120108402),(Int.ofNat 9770088394341428045320260)],#[(Int.ofNat 65025000000000000000000),(Int.negSucc 297646121638716765713405),(Int.ofNat 267333466129934408072262)],#[(Int.negSucc 110175294226646416150367),(Int.ofNat 80813448319713181555608),(Int.ofNat 49238306225362826503902),(Int.ofNat 244211496225746012190522)],#[(Int.negSucc 65024999999999999999999),(Int.negSucc 182741661316772925419663),(Int.negSucc 42331602948658593299834),(Int.negSucc 39205529743518007087460),(Int.ofNat 69855927038192139896049)],#[(Int.ofNat 130050000000000000000000),(Int.ofNat 363786004515695176197648),(Int.ofNat 27657341091900251747490),(Int.ofNat 6478805204234778952470),(Int.negSucc 57506520562574811407708),(Int.ofNat 157917361584732419399517)],#[(Int.ofNat 65025000000000000000000),(Int.ofNat 166730031746355585368340),(Int.ofNat 12807354395124007870689),(Int.negSucc 77890614894416616758846),(Int.ofNat 7359725361236978917116),(Int.negSucc 2503736164907442951218),(Int.ofNat 137628964291112527875777)],#[(Int.negSucc 65024999999999999999999),(Int.negSucc 81319887345687581537990),(Int.negSucc 27986728529815466925203),(Int.ofNat 13301419678914990549969),(Int.ofNat 16163357100098789642787),(Int.negSucc 32374419735018740616737),(Int.negSucc 20608703817229986210224),(Int.ofNat 28885675651340661027684)]]
noncomputable def state00 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 2135438095713213638328942292827282152279769006396)],#[(Int.ofNat 0),(Int.negSucc 84085191264559297716059233877452799999999999999),(Int.ofNat 56063356063762834423508649545865600000000000000)],#[(Int.ofNat 0),(Int.ofNat 46957276582727564903980454170215479711692191936),(Int.ofNat 18268843463302241602408438855497600000000000000),(Int.ofNat 42938322866097142984373330747163807415213464576)],#[(Int.ofNat 0),(Int.negSucc 24256467889935941027821049304163199999999999999),(Int.negSucc 5318778381255840058498222657847999999999999999),(Int.negSucc 16006155508829468814008244166036799999999999999),(Int.ofNat 11526327875166275206148005714651200000000000000)],#[(Int.ofNat 0),(Int.ofNat 48130140322690229463901420867142400000000000000),(Int.negSucc 2218952486242393212772098867887999999999999999),(Int.ofNat 15789459287801736136164812244336000000000000000),(Int.negSucc 4512920685796241886018159920059199999999999999),(Int.ofNat 18702035122585618905202211928609600000000000000)],#[(Int.ofNat 0),(Int.ofNat 20645371656901797681656176688592000000000000000),(Int.negSucc 1339813254651809779915546257316799999999999999),(Int.negSucc 10402489841429251783332273472113599999999999999),(Int.ofNat 5888086459400707314531440761900800000000000000),(Int.negSucc 9021167837735264598847879528747199999999999999),(Int.ofNat 26811153098544491906352524290497600000000000000)],#[(Int.ofNat 0),(Int.negSucc 1382856910870520332480741758100799999999999999),(Int.negSucc 2083584752186510795521258476115199999999999999),(Int.negSucc 4164284796445757361287284777252799999999999999),(Int.negSucc 582935344587159532484549004014399999999999999),(Int.ofNat 1155111679522618468413220462665600000000000000),(Int.negSucc 419621872600869145021714605479999999999999999),(Int.ofNat 2286323926857031450293757936339200000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 499488814401172874393818621168973214123922627134461155410053141508187752)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 190486738824215815013722856226506827255106211154588616467015283877251208),(Int.ofNat 396786714623012011801198736959150293691823914282328160396852373887334296)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 59404762768394161023839883832370266993552771492973530352641900860744659),(Int.negSucc 146504663727904570623336771327464485776658234386787598747509325003771051),(Int.ofNat 106528742155963658687722138317440595571642201069543813975502659456129404)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3065689166352399013741649524960733064832819765395526032182460013053959),(Int.ofNat 139482152786094204158972531906499264168990013071011738218161386522231592),(Int.negSucc 37554254398153056407100375612316126351172099302368300687119832984706763),(Int.ofNat 166809721335571468384052530643830794453783938540994859384316026052310732)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4988783275015151793751648357239808585144002343399514736084054818073155),(Int.negSucc 102795041874807308227388438717856882913643107026914283582768811670291651),(Int.ofNat 57972117984586317247610394368210110822002534133487338966766343357873936),(Int.negSucc 89823291973223593669828991502500546542186936772888403877055593526996723),(Int.ofNat 251972819389894941534705310022560398035932410673372924369337983806469692)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 20244102193424990146420336792718040881225492333327856526705124329604783),(Int.negSucc 39141813933425361334815658619144661398368070172884455264680902433557699),(Int.negSucc 5668283142916973808331929177310731212269571800669553201771265241734347),(Int.ofNat 11232346921311250910188427623532107525197011990912740389439961493343752),(Int.negSucc 3846621378104404759838164069238821225178341661873849359251429825599099),(Int.ofNat 21639692358252522232363139000874523778671301039858000464196992929066864)]]
noncomputable def state02 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 75818319582439183491417331980497322809402125375367096567262415494684473047960429297323727927968)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 28969053883369467207159219985605123042827041647536383478491096444822806567034517722413759808943),(Int.ofNat 23265010294278008961670862973945214610094456896387060962094659783626192364364955625306899860748)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 32898986113354242491239936958533625426707068848183246613718094065342840794278084307627321833184),(Int.negSucc 8869396205267438626930233903213384051926932420708074515256222688473239267602403829768906276767),(Int.ofNat 39013161588561627095018092728529079282393320170524958885742603083221653631096196304760398676184)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 23599221460351772664803989834200463891049446107062797134912896804407266231163939213231064399135),(Int.ofNat 13421164982972061104518002076900363538100739744613302856191195602506359391460821798110101633972),(Int.negSucc 21017244078510995029400609660816922581232295633497427608671054421833555038596040541603569891247),(Int.ofNat 58925949252482370177779789915039323185655636589060900815215681151057363550710512809134839007788)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 7349623133245831989735743989784607023563974657058860815391218701418871142365971785044091870967),(Int.negSucc 1888998853726093553251768636208735064114762825593683079713758325321121419289072558420153865815),(Int.ofNat 2598234775819343353303785968376900812436151146046412229790437218248813464376098619587886199184),(Int.negSucc 947036485908710764641384376541377233940402566991583582197212886786866608803976148021494388023),(Int.ofNat 4869708294184335116235009521131785098499929881531978459832021094241487049089149588259733150432)]]
noncomputable def state03 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1851308529884413357417985053252002045426140184598652410598573351053886984677188292746003220066425673078317863853544464)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 561753891862696335828685569882197579419898470905786996537996052212247866159681652414976311468991458698979208503283136),(Int.ofNat 3754977112359989562233174101406884670409115140060885634582777992885546385348321256433665413962343922676495396412252128)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 668529600922999129607523293919141018134929611496245673134067811009012880720048494206032761849224160078958736770746256),(Int.negSucc 1635875810664942637459642706916161683759688964234403346216426694445188071783969875401021867698484325606687713227507519),(Int.ofNat 7829491043312122246166351423042591890088736304131031935141405712044993486222196520754353278172709005315347970089716144)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 712993638864732979636647276211067270326446871602674810257080293809531766348197027855200367972967008320273642049209839),(Int.ofNat 878476016541782209942112535589077157064111984734582613209035180724988670752565400363629536454693118205634424838726112),(Int.negSucc 490998180230467620039609847658551984943666670331969843445822228974287371733575570159335695209085890300749012119589439),(Int.ofNat 631037433538652390407022217571012676609104170798706993072620993325328318768019814014895203836960682847716792805215576)]]
noncomputable def state04 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 87525729390432563147150377114063668374352672455861149916439351111670105592004561277124249898408837379361051460690009102920130102616307543472)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 44897591584817137533974371667068695551592944948213825217977388816551185057703155826835414619971591911270283114012898593375260642480321215871),(Int.ofNat 185283343170808141951246531799638845687769256654886754427432632721146545817020287505392396767194038791484184218860594467881489343463839570960)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 26733078567171866922509613973740682770603294107574158315544938743198187370464823027720160541298880819287489646273790615596624378724828527056),(Int.negSucc 5702207180909978287465858473261957144898802950019595060756981515253058514179858815286997106956265882359736134677830272753466293433490656839),(Int.ofNat 8703504086599976876543680635278870362099422299461001937265547562850161185931505243750380374242248991495901584320919519498091938338533724948)]]
noncomputable def state05 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 7670934258425536244288487512752358200619998076227479184106999757060376369289026190003725657728560366349883634870485518525172041468257601699722165481637099123925424)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 378738059783573705806118150648718117440543505702496544789436043021499366528531242463466173217008671082321604670879980987536536493186612239803641412308989732449768),(Int.ofNat 25453917050029371297643145831528709618525204902737052712090837630654010041226941576377828014246286279044698401307039949663662685623892664734201696525250261194380)]]
noncomputable def state06 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 591972289090457731127717105534222282312687512503370997252142246237377970120239543316874864869785016603425630623507087622446895919045831952375755065978914294158041353687115548048755168)]]
noncomputable def state07 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 7 table07

noncomputable def table08 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state08 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 8 table08

theorem covered : ∀ i : X, ∃ k : Fin 8, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base07")
theorem baseRow07 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨7,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 6 2 (rep ⟨7,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 6 2 i k := by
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
  · exact baseRow07 w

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

theorem step07 : Bareiss.FiniteNext.Step state07 state08 ⟨7,by decide⟩ (state06 ⟨6,by decide⟩ ⟨6,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨7,by decide⟩ table07 table08 (state06 ⟨6,by decide⟩ ⟨6,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 8),(⟨1,by decide⟩ : Fin 8),(⟨2,by decide⟩ : Fin 8),(⟨3,by decide⟩ : Fin 8),(⟨4,by decide⟩ : Fin 8),(⟨5,by decide⟩ : Fin 8),(⟨6,by decide⟩ : Fin 8),(⟨7,by decide⟩ : Fin 8)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  apply Bareiss.FiniteNext.run_cons_of_step step05
  apply Bareiss.FiniteNext.run_cons_of_step step06
  apply Bareiss.FiniteNext.run_cons_of_step step07
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 10 6 2 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_6_2
