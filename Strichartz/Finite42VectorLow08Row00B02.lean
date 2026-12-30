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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_6_2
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
def denominator : ℤ := 99080964500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 185260165221275079180338369)],#[(Int.ofNat 1663770374840835504975652004),(Int.ofNat 128515009503034314636063970256)],#[(Int.negSucc 2234455476358760535548014675),(Int.negSucc 11290912786542500258915520017),(Int.ofNat 31238297247179705150237021420)],#[(Int.negSucc 908282097785169127260266697),(Int.ofNat 789106841207461715857003799),(Int.ofNat 11423675099444961344605340706),(Int.ofNat 5521954237561627865194666289)],#[(Int.ofNat 163273619077089594432646182),(Int.negSucc 7683513573379280353820076707),(Int.negSucc 2447412695409498770843131010),(Int.negSucc 1540445891467696165782127738),(Int.ofNat 1137810271491289173358567959)],#[(Int.ofNat 28794324449908945497292548),(Int.ofNat 4603642013622905406134237564),(Int.negSucc 243174881636824047904649053),(Int.ofNat 222593624620089846272706704),(Int.negSucc 367068443861414965709856830),(Int.ofNat 704592362226297003677572172)],#[(Int.ofNat 624131866004095489622977633),(Int.ofNat 19308082882592043947320588066),(Int.negSucc 4790655127280758403275180628),(Int.negSucc 1842152314012391582747189258),(Int.negSucc 558289021847247771984121406),(Int.ofNat 544938195947250052749820606),(Int.ofNat 4934650944558104956487699181)],#[(Int.ofNat 180273249110599108673152041),(Int.negSucc 451161155111243139057628895),(Int.negSucc 2544463813303779524507433425),(Int.negSucc 1034836103983799580838203849),(Int.ofNat 314567394660245876636452014),(Int.negSucc 35865458019225494691992750),(Int.ofNat 204354022926319530892453658),(Int.ofNat 309273967434182019136024374)]]
noncomputable def state00 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 21040580033747859751906338859178753661974858334722336448)],#[(Int.ofNat 0),(Int.ofNat 1625864457132701674875171497836178237573456450027840062),(Int.ofNat 794420833414159195028278508286886106130293181189479004)],#[(Int.ofNat 0),(Int.ofNat 1657362910072584082347384162701952300472274648816626623),(Int.ofNat 86836028882645159457425580911832222998338613431288666),(Int.ofNat 198021785237959704689495467074071031491865770969719437)],#[(Int.ofNat 0),(Int.negSucc 1695098804497664305569269588180640290541819703466857979),(Int.negSucc 88580448024492881373793248703375850671724499125694026),(Int.negSucc 137084755119424223966658665894517256746051787609470654),(Int.ofNat 184132644200409531089095619153866153466193224102541747)],#[(Int.ofNat 0),(Int.ofNat 804964336080069313546913635536271781037414110319826924),(Int.ofNat 19289017205447963848562663368055279537966070653681522),(Int.ofNat 67391101089990412221878724945753833403718167622692280),(Int.negSucc 72704514119098633206537822199571591448116381355300374),(Int.ofNat 129703784319165656885085325425813202938918357081935164)],#[(Int.ofNat 0),(Int.ofNat 2538606516283331187009269659424030403784422621859677822),(Int.ofNat 507077305564681391984534273166831903375976080889487807),(Int.ofNat 225610358492082058619066304160254076668868933166387263),(Int.negSucc 205332984972470986383491013769188532165869395825212388),(Int.ofNat 82983884767322097985006220747801565284999195667052730),(Int.ofNat 524653663136401447649493061849091863913321732645893100)],#[(Int.ofNat 0),(Int.negSucc 383515481383847012467976445092751400455614009910250787),(Int.negSucc 68575237736048586182825310788022217339748585773568477),(Int.negSucc 27974942724255975496181430412594551771756835235490031),(Int.ofNat 28842941702909955815006099333868385568148397707367704),(Int.negSucc 11835287102908270359854750945815821150431881735453586),(Int.negSucc 74655619307057177555443489401634327660573889059495150),(Int.ofNat 24797701960603686811330491573806402263800444448940325)]]
noncomputable def state01 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 75956101389376855377798484578520471018850643694660419145439478565756554522477476092)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4682965879376587646872706714023418359970451106235199908461561858895379327617654081),(Int.ofNat 7662960914155695178235953554148130912039887715357535818142431087332740109338993663)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 4816021244559704108472762211894722773668339981013837945896287120725960127797050056),(Int.negSucc 404560116442980408173554385167445957709424304708622557680029249499021939163255099),(Int.ofNat 5402659977763976702309084044554661171436842787444998316474108441418161995649688624)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4873744940959120134083122716431061162997508023641452508631180125399239169691861927),(Int.ofNat 452497823241710574281617739757245956732297713707063100778807333306310022329449452),(Int.negSucc 891994586033583280506341223830353805060223022415789037024309429998740852604935919),(Int.ofNat 11233258211774283907937864278369918121600010275302456407539571445800991522857238384)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 35311263583009644268465936331301154701869668628972318535943713799410381856186604988),(Int.ofNat 2912555542062461807152624585405039393115871076833828115844632407933619453984735422),(Int.negSucc 92498206612844961595599757098649307261771646769374647399513103986537767004997047),(Int.negSucc 1605626550290040617618738036009102636701771908300261347778740811699067459276867751),(Int.ofNat 24800228042637122439545558401925735978755476096286133895361767803892411978422445564)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4422529727304765561620644475985691441935582566271232184680478648947306792876010951),(Int.ofNat 253779936441518438673888341773410479239744910819575529513665756085864051630354652),(Int.negSucc 233317349359357835903044443541233480937127578572597324531903697646177254966734191),(Int.ofNat 322222423078115558328201683395356412341713044657405409808229205683144141328508144),(Int.negSucc 3223589011427664148264197780970752275295261026985574797184893838110920718447187847),(Int.ofNat 2022420242616716793285596750446235366438418518407778467397641808197226841832450224)]]
noncomputable def state02 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 26620866240980017618464821749689943947398848866740284695185097947889887783836960901425926331646003332228290264)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 388560868897253119513829550852675683531542493515135432533001477461423414566423999185898470482026967325055545),(Int.ofNat 18401152810156335793931315112435105976114157438431443414197176244693580014848435604478771522921781086969361764)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 548767631824034362946682629297536141493622893930607008426966971063350275342238464876925494946846953297632356),(Int.negSucc 2104522402343208111297767062269980291414932765302747737827665064522046308057270858496111957420745500598075563),(Int.ofNat 39422920308594813112322396886499596436364071741536101505684312971776710755407802209906887359447638637400223728)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 18373438657676300669119163130285610934364909631444149000226538481293461995102164265466695933452171321782793330),(Int.negSucc 8416383885986398719683982804789424026300338945735635272185928941535881569609712670961512765994654107920834927),(Int.ofNat 2383059740693382985102696986210519910219130015939149141758613004799939547993660200409789537852550738811635160),(Int.ofNat 30267383258254757259748290978208549451396060488713002555188665562618115972932698770486969050090385247055899928)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 68174034568179457705696544668997390099344749660439780786700061180754580820234340033880262678407077196370459),(Int.ofNat 170010563958742977568813520248351601536256644964344467645611444023267700246313896821962623749284625651054776),(Int.ofNat 138802121798678421878894910612551467044037439496878184128257435727750278932657013970524370925821637035969004),(Int.negSucc 4215004564649788202412763649568298234497274055005686212666154702596405337017426133686514573012849890178439779),(Int.ofNat 6371325676203341826428215651224349752665527792969283737077834885960835062168653295032959391818887646801523148)]]
noncomputable def state03 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 6447193038249546840731995159954444652468120953736591619820922416271367717493980185506513492010424373199934196260112625622067409810314865)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 734779415019922389571112036751796005416832288823487882932919249071046815689736315575364797153397678813479452277315775240556128301859809),(Int.ofNat 13812861946030782852445956560118157989158646247474938720495766583233984698642792696732704543456908682261461009847739409935338364061957668)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 2855757818060730275612440287375046755816848329432564475048410205047131187585539049050829441481934963140397249814904024466153155779408660),(Int.ofNat 702463201831581283786396050809913163648065087372748847461959141570698031534484359694530584190347639338482570133931912987445708344704530),(Int.ofNat 6163569542295655882427804652128900514852398637566190596674777490265642981232997878564468819205873272259592102606392315633134177038508001)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 59236040795802414368937243203685476521214569261471339794841148421896197021805466473000633403163189974557202433524968511569959473461062),(Int.ofNat 49139494439491080234416184092073361992809971523219163262544020191190623077098561534974903729585840781196199449060689528864459218842748),(Int.negSucc 1460771146081958560938940092076860178655167425019578137308095866584697736920949567663464499572829218476365897384500999137083570336575109),(Int.ofNat 2232941894101245783058992315004005054049087939883050777670751429403962637031969093220425906094430441770539933180531645430055472361443516)]]
noncomputable def state04 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3324996481585423289301721472189441590162711746118680435579408026423076583842998868754916326549327513831017259837069057086903884402382177134760186269600896522210980)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 91302956991693495000148424136220515061030928353377672149539917170825310230690418937718422689149021228020211492381007722378845028216161511084030555453518314495735),(Int.ofNat 1186376492881467013518379251472429423735192965304767223633419501802455471914283307359594462620556654780666487478795184176562469409798613976519492679206150619950121)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 13535894234077326233501155281278822063895564621562499743479740854782223976906338579762026664277445003819091320865444973820751821549157442720163084255747186172035),(Int.negSucc 347423321734152440268642187030587272339202754415657697848224098947885796290077801684026211887884053335817438514325664715358353322934608428428515267345105709392886),(Int.ofNat 540654777934314713684555564989167716265678829009299970490811929842156475748855461264493713538462046729980583018807607539767938986827637148673703488041165072101089)]]
noncomputable def state05 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 610554300353297854840526107575613850660769090374724677630642099745360960359376250743836413956414751877263185529526506536065935544670962048730366557754167396070727647007822074747801044593827)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 179367545332542105126213291430859489226591287489477157938862298940950682868646124619520715260798593402272896762577852635990956207345179202859042607976133872710242048967234541195299399747888),(Int.ofNat 278802263758378009761500809413448602659265355106718524126038670962238708376925028093776010823406548238221698999943958868871469847012670379447626571758737641665668032477126572470401092108363)]]
noncomputable def state06 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 41519203262875345259855242251737101998569155699391165937000599495314477618660539717331385500781292102326567037062853182581221540947010179905875665696007363005282324280205313514880821918507710339343716228370279584856)]]
noncomputable def state07 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 7 table07

noncomputable def table08 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state08 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 8 table08

theorem covered : ∀ i : X, ∃ k : Fin 8, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base07")
theorem baseRow07 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨7,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 6 2 (rep ⟨7,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 6 2 i k := by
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
theorem good : Good 0 6 2 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_6_2
