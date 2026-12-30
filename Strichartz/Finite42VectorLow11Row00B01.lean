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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_10_1
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 10 1
def ordering : List Index := [(0, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1), (5, 0)]
def rep (k : Fin 8) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 8, ordering.getD k.val (0,0) ∈ reps 10 1 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 8 := ⟨loc i, by
  have h : ∀ i : X, loc i < 8 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 14154423500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 3185612994101760000000000000000)],#[(Int.ofNat 343068013445700427175798900652),(Int.ofNat 389378259045410202975056354341)],#[(Int.ofNat 599137329073051135172777171326),(Int.ofNat 656271398600371831793616205812),(Int.ofNat 1435336427329118258577481015426)],#[(Int.negSucc 468497295271693054267199580581),(Int.negSucc 197650947585221489788062132673),(Int.negSucc 310135429507716780157144735633),(Int.ofNat 358681376228492692740482860176)],#[(Int.ofNat 300958429668750000000000000000),(Int.ofNat 162072632265393895899118267107),(Int.ofNat 351013272728049919672585753160),(Int.negSucc 54471929963124466665325720840),(Int.ofNat 134197187899348660654817181898)],#[(Int.negSucc 300958429668749999999999999999),(Int.ofNat 45543061403175652679358343971),(Int.ofNat 40010718824965991677502956861),(Int.negSucc 148708632604311688667137800406),(Int.negSucc 29303507025987291366146581759),(Int.ofNat 166840981231507653361450403426)],#[(Int.ofNat 100319476556250000000000000000),(Int.negSucc 103340166156382948491422094104),(Int.negSucc 246758777319272441023383350571),(Int.negSucc 16094694835267315739954467509),(Int.negSucc 64132904764747016626044912336),(Int.ofNat 13233520875464725087719632186),(Int.ofNat 85231340259554864316632420898)],#[(Int.negSucc 100319476556249999999999999999),(Int.negSucc 89785785651153155769126841828),(Int.negSucc 124336771547350547429606891080),(Int.ofNat 187848473874326591285379455420),(Int.negSucc 8199156512337483843107087549),(Int.negSucc 112839362586796576269611863034),(Int.negSucc 15996628957734863539063266100),(Int.ofNat 130490613741977437235496320195)]]
noncomputable def state00 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 1122712779786200621210423990672477933415380949721548233974896)],#[(Int.ofNat 0),(Int.ofNat 1885081841772425549818954784298473059194823887001126942895448),(Int.ofNat 4213460834718446108911078748291323095100990299048586043401724)],#[(Int.ofNat 0),(Int.negSucc 468912990530463984756511858774755343256330067757008913660535),(Int.negSucc 707277236004082214360671933866576087827868622113548443208267),(Int.ofNat 923130337178896504810383548431579755192428789280803288541276)],#[(Int.ofNat 0),(Int.ofNat 413051472736719351004571443051547752699783320000000000000000),(Int.ofNat 937877012990906178326583152975523347103299100000000000000000),(Int.negSucc 32528277615304869446016149238762408114567659999999999999999),(Int.ofNat 336924329155400623124393320556964579041940480000000000000000)],#[(Int.ofNat 0),(Int.ofNat 248331778793326305327451515186959174775513960000000000000000),(Int.ofNat 307774095505918150139446423859057292902437860000000000000000),(Int.negSucc 614726362648425402293344337246492976319628819999999999999999),(Int.negSucc 2773656366057395695098466832758465599897599999999999999999),(Int.ofNat 440914821371098700774075840146468910496629760000000000000000)],#[(Int.ofNat 0),(Int.negSucc 363618179652473655848803617569388749505799799999999999999999),(Int.negSucc 846183110674855142828820692256003869048294219999999999999999),(Int.negSucc 4272065573654901299332191370368809823080099999999999999999),(Int.negSucc 234494606897628753753765555480204437257413119999999999999999),(Int.ofNat 72348868188157307190606928045548574655247360000000000000000),(Int.ofNat 261450067659026456248369410827206463762580480000000000000000)],#[(Int.ofNat 0),(Int.negSucc 251606361923883641863674708284388636610844039999999999999999),(Int.negSucc 335983691847983705138804535013969257024315059999999999999999),(Int.ofNat 551413135866564627568079141988260159132801700000000000000000),(Int.ofNat 4072652603183624067679729711349798070912000000000000000000),(Int.negSucc 389654531832219139814262205322039979972441599999999999999999),(Int.negSucc 40895071693064681700181804293160394352437759999999999999999),(Int.ofNat 405628597368237018807186077165460719373043200000000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 369465085139376800131798622237095441679461324478755047115757694853765675509934113495142028)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 28211264919165008477117692446189987528959850353233491768139295848017693068284553183367732),(Int.ofNat 256318277136204324854513757296080976631500558317045921459266293503270561354169259462514284)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 86115506775989757918471800366796172391611816184087408507249042224267717220453575854242424),(Int.ofNat 49335964108586531313025653171341067182632699210363779284226746544781693726299500474781816),(Int.ofNat 65186113761518178024931582887570775244117360742750579687127188575447653376280137597632608)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 38480448458014227992077516382096945418596056628342799055358962383099385181536737829182551),(Int.negSucc 180095682508011172471512736536870885546325030418562987107036283540941205346836047280354215),(Int.negSucc 33176605759238242248506024343828905184290220322503427778884602396820057451608868051496959),(Int.ofNat 136034111235164662764199619895915675290926732409116212733661866261587055254631998756393696)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 83051696826493977352030684603149372485694785359489524738868335044889679485456665983106471),(Int.negSucc 55029154819586408494796546640364872838195487580195543193113059961531879650254802604369239),(Int.negSucc 35496172179412519201014374817283775274473273890584524609270243207022450009066931378691951),(Int.ofNat 53843624002722301568026017947545582548210084206901116688419415340344184546335745877602656),(Int.ofNat 50638653207924548913857520205776909095121916566152758772137171512172493014291853837776608)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 30476206519564687196015425225912635503683383494778538431022269331955449891484499619791816),(Int.ofNat 157300049912199503926388260381359953960108202197612508169502079735609034476344372959775976),(Int.ofNat 34059001413134653587744990370866343311548980891296454254835464560085450429811473625855200),(Int.negSucc 117713064289876322248763374961093055094495939122890674289898731285090118762681793980369359),(Int.negSucc 43132065064470767571393336929042889530468955153224481730442375375683982704163971401800495),(Int.ofNat 123084206863005265595008036153957096192586778905750325364601755418844801260840886007824720)]]
noncomputable def state02 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 83640963483509276971204895668327080289071081825306276693327807053265174817357940877967352325183157156224520052574979768)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 14071710137222351097171395517718012829873495794774797191248303105253132031716580776281487386567005766177691589906690380),(Int.ofNat 14846283807950421360229204095745043903708944531568420602888808868083423662481094852527190173215250680159436664357736988)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 58299402771440423992714030795932524886757460417891613415061573831094686761124213276118094342865539561859329341165807903),(Int.negSucc 7966270904341563428095639526439881037265043761070401932084210296461562233154843835496038888876886287077164250441725491),(Int.ofNat 43447541039943211439510488474274128251480616905530012283151740201246767661896332865809104187039314002792534683411714204)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 16022226052181916163648886750423044707123032326355556632261503880610421245133368500553831293176040661575869586703003295),(Int.negSucc 5310848351351884895790923197841334907166107061260144686577948582145143318873987481195083082325484845700295901932198167),(Int.ofNat 14872434773990529789610538645218467857056101187899673460598185703350508287489461087149283007719463631622586285423851444),(Int.ofNat 10520615945334345396789560885136725568186550958513028529322908103414541867251022131952851344470911472290071439942102940)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 50998888610039619747421444819413520613431105921213517575751227242780608395484200291711252498992731089702811337117825596),(Int.ofNat 8870601695404627541381687332374763604333917562736101491694668674941292994398611959842609027700750570919459844964634196),(Int.negSucc 37692747412889403579995304655384200762558410266509591150136390422345997473710616657405812959520624914559298237677835887),(Int.negSucc 11939555395058383289031679113336881297704145279842666251154865960968908036799227361481822648201506224816103379109086415),(Int.ofNat 39677572577923972623079609902491975814389991222050717760192331761585155728590300804368092379152813696830450739951890824)]]
noncomputable def state03 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2825015130365697208377185298858635272145957984551643732134427658387147127115618402495599042476362581482157324751419342497071118106235413102460369228)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 416996705128421666604247287853913751059976114134073720565387871271420589591240033982476583859029883819310349709071638089893106794333530205640486488),(Int.ofNat 636525180653561869605270909061614937207643466188695838638189841114356632394769691305019094041937852438784964954251500239864215099156281842261534552)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 592056898096346870969993579943769656905680242732099572347082307199615688462160372467874160191089410018231213519517276029280559808253494537922698447),(Int.ofNat 838668053881478983533248521518588858542532438813921145322566533798704541452792130288302233738059603206298994672462626725824665761350464050969179336),(Int.ofNat 1686878548227112638322894410784463815724929696708403892183454221444619905899141747537540479933420064962478802002591459898557780833290913476574721368)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 65781844127321138646992511268613514707967669557690250614399183485123641523972123658899921594889007741741800095174468308507187161651759064116296716),(Int.negSucc 485710204292780094381460922739368651917050390527092800220714474283453649711845851195822082077100896152555456715020254107402221267816908450759614399),(Int.negSucc 491305409870698481804362977482336859022556063600220873435987882836058909363888920118152661514569284161513057690656623240677538900051782372141837823),(Int.ofNat 1942764792982868304264436218301398645523054564864407913126612884596729116385179048120280808316648073000118692365861596422368017207352412702662516772)]]
noncomputable def state04 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 19419994061132030673822776756511359341393067058171847319659529215400207976117977012199434135198989530912942217637061155882794931236465739737862746994785425360617594856629488484)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 31278163334883890966089091310048703535312418666884500424629555092602477305072611994599887460753921550753207044166630857962226129553153174212393916529610438784213509401462789124),(Int.ofNat 52784256270767339292430438148437198512627054864371245343424467979125415061010657778806742715383230512506776009859156168421132631306762666558210780055494130368852101914764923900)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 16733062725113421420016442518182552013181732236982867561673016360190143993507471361299984393418563948560414346580663408358473257621246897973495686735846842936468041431516389755),(Int.negSucc 16128444314204177411718781957932899137411526145790966786776460839823780266847510806425166812153043023506891099986937387400648980278572495567405961105814768907239234389477284727),(Int.ofNat 65566110856468384074797496000961300719952694944137123095066568556262542165271629864425236904769132106347161094917207912965432997299783935983861900431636871250040441391912109020)]]
noncomputable def state05 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 16547324364187245962818954585476472974477038661486138255960386826652256862626478412871685876093346009314386901576293648930887397741969578489541878397055068877326604003440948954614675459114528358958348808)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 74394354193991641217626141786278171652009690507835004116212604380259052392992388463712841734348561943405300537616427170693815365542391256518582172204408312450937775211334813446197564386836519909440821164),(Int.ofNat 351608062061238621447116072488830923500124340531540277393385248484099368175519944142721103840978760908180811735320604899274893639730066171603452959398013292683203480993591316292003183772124623095404449448)]]
noncomputable def state06 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 14606220535217748873390547999040755566083516660007977950934948145522390628780366668076725180393199189171601102768569828735833327949267763745771857387154738569849836839970350009483323936732080280052990707918565369932697514437689932)]]
noncomputable def state07 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 7 table07

noncomputable def table08 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state08 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 8 table08

theorem covered : ∀ i : X, ∃ k : Fin 8, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base07")
theorem baseRow07 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨7,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 1 (rep ⟨7,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 10 1 i k := by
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
theorem good : Good 0 10 1 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_10_1
