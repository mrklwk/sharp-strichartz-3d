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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_11_1
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 11 1
def ordering : List Index := [(0, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1), (5, 0), (5, 1)]
def rep (k : Fin 9) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 9, ordering.getD k.val (0,0) ∈ reps 11 1 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 9 := ⟨loc i, by
  have h : ∀ i : X, loc i < 9 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 2257812500000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 11561302757812500000000000)],#[(Int.negSucc 704098828124999999999999),(Int.ofNat 7930884757358186583632442)],#[(Int.ofNat 528074121093750000000000),(Int.ofNat 304042675781250000000000),(Int.ofNat 6145002474408041194886922)],#[(Int.negSucc 528074121093749999999999),(Int.negSucc 368051660156249999999999),(Int.ofNat 192026953125000000000000),(Int.ofNat 3113173077379292498699898)],#[(Int.ofNat 352049414062500000000000),(Int.ofNat 192026953125000000000000),(Int.negSucc 368051660156249999999999),(Int.ofNat 112015722656250000000000),(Int.ofNat 2543199694083997787826918)],#[(Int.negSucc 352049414062499999999999),(Int.negSucc 256035937499999999999999),(Int.ofNat 80011230468750000000000),(Int.negSucc 208029199218749999999999),(Int.ofNat 32004492187500000000000),(Int.ofNat 1671403366217898846127035)],#[(Int.ofNat 176024707031250000000000),(Int.ofNat 80011230468750000000000),(Int.negSucc 256035937499999999999999),(Int.ofNat 32004492187500000000000),(Int.negSucc 208029199218749999999999),(Int.negSucc 16002246093749999999999),(Int.ofNat 1369725937724834439421518)],#[(Int.negSucc 176024707031249999999999),(Int.negSucc 144020214843749999999999),(Int.negSucc 32004492187499999999999),(Int.negSucc 128017968749999999999999),(Int.negSucc 48006738281249999999999),(Int.negSucc 112015722656249999999999),(Int.negSucc 64008984374999999999999),(Int.ofNat 1208402954663593003609455)],#[(Int.ofNat 0),(Int.negSucc 32004492187499999999999),(Int.negSucc 144020214843749999999999),(Int.negSucc 48006738281249999999999),(Int.negSucc 128017968749999999999999),(Int.negSucc 64008984374999999999999),(Int.negSucc 112015722656249999999999),(Int.negSucc 80011230468749999999999),(Int.ofNat 1115772875428506304487400)]]
noncomputable def state00 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 91195604657371324160208064368443953125000000000000)],#[(Int.ofNat 0),(Int.ofNat 3886945795827706146240234375000000000000000000000),(Int.ofNat 70765371776769386581175990030189578125000000000000)],#[(Int.ofNat 0),(Int.negSucc 4626973043407170867919921874999999999999999999999),(Int.ofNat 2498944020107330703735351562500000000000000000000),(Int.ofNat 35713474207683905286602935755712453125000000000000)],#[(Int.ofNat 0),(Int.ofNat 2467959322621893310546875000000000000000000000000),(Int.negSucc 4441064858494546508789062499999999999999999999999),(Int.ofNat 1480955868176687622070312500000000000000000000000),(Int.ofNat 29278762846939480392674590064822296875000000000000)],#[(Int.ofNat 0),(Int.negSucc 3207986570201358032226562499999999999999999999999),(Int.ofNat 1110942244386955261230468750000000000000000000000),(Int.negSucc 2590996739545884704589843749999999999999999999999),(Int.ofNat 493952413731481933593750000000000000000000000000),(Int.ofNat 19199661557330340254773745080213710937500000000000)],#[(Int.ofNat 0),(Int.ofNat 1048972849416080474853515625000000000000000000000),(Int.negSucc 3053063082774171066284179687499999999999999999999),(Int.ofNat 462967716246044540405273437500000000000000000000),(Int.negSucc 2467057949604135131835937499999999999999999999999),(Int.negSucc 123037416923991394042968749999999999999999999999),(Int.ofNat 15804831563780003643065496958055109375000000000000)],#[(Int.ofNat 0),(Int.negSucc 1789000096995545196533203124999999999999999999999),(Int.negSucc 277059531333420181274414062499999999999999999999),(Int.negSucc 1573008587615241622924804687499999999999999999999),(Int.negSucc 493051040713723754882812499999999999999999999999),(Int.negSucc 1357017078234938049316406249999999999999999999999),(Int.negSucc 709042550094027328491210937499999999999999999999),(Int.ofNat 13939727714815533807631595795700117187500000000000)],#[(Int.ofNat 0),(Int.negSucc 370013623789732360839843749999999999999999999999),(Int.negSucc 1665061307053795623779296874999999999999999999999),(Int.negSucc 555020435684598541259765624999999999999999999999),(Int.negSucc 1480054495158929443359374999999999999999999999999),(Int.negSucc 740027247579464721679687499999999999999999999999),(Int.negSucc 1295047683264063262939453124999999999999999999999),(Int.negSucc 925034059474330902099609374999999999999999999999),(Int.ofNat 12899788021783972955747720464157812500000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 556890746245335707746908383221904708340724257786228454043531250000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 21267283582807247580193525356383949189438629150390625000000000000000000000),(Int.ofNat 279856263867354856301532092815194792046693661929355717154281250000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 35860873803879002422162682173408917529010009765624999999999999999999999999),(Int.ofNat 12669493239269409508135122162354102699444580078125000000000000000000000000),(Int.ofNat 230424175720864967490940793922914430091682650890894171205218750000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 9841652105469997579722283850425375845748901367187500000000000000000000000),(Int.negSucc 21721668134881942780098490613765283260531616210937499999999999999999999999),(Int.ofNat 4581098732078007519752154773060265994702148437500000000000000000000000000),(Int.ofNat 150556870931073068011678536047283944633059436682098371335234375000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 24435242326541752421691440667450344185320281982421874999999999999999999999),(Int.ofNat 4071702895731571436076718968324256209450531005859375000000000000000000000),(Int.negSucc 19684084789496198445396747394821244119525146484374999999999999999999999999),(Int.negSucc 679454641313982540217974304304843856344604492187499999999999999999999999),(Int.ofNat 124573402937206467244561339778420275246137630636118805108343750000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1583979371867252420748957655533197497940826416015624999999999999999999999),(Int.negSucc 13123877791344104708040087419735436770537567138671874999999999999999999999),(Int.negSucc 3507295775113394468630812616233570710040283203124999999999999999999999999),(Int.negSucc 11200561388097962660158232459035063558438110351562499999999999999999999999),(Int.negSucc 5430612178359536516512667576933943922139739990234374999999999999999999999),(Int.ofNat 109679800185822148063491784044495374756443540979439368826796875000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 13009610849204502421220199161491770841630554199218749999999999999999999999),(Int.negSucc 4526087447806266635981684225705590280543518066406249999999999999999999999),(Int.negSucc 11595690282304796457013780005527407414782714843749999999999999999999999999),(Int.negSucc 5940008014705972600188103381669953707391357421874999999999999999999999999),(Int.negSucc 10181769715405090492807360849563043987934875488281249999999999999999999999),(Int.negSucc 7353928581605678564394522537634317134239196777343749999999999999999999999),(Int.ofNat 101741739936864636784531208049807618080722907532922582753125000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1703997323767627064217568003379887753007577153543003479144580814060564793425471934812500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 85729865454095575404156680938367345114052075658661163723530086633300781250000000000000000000000000),(Int.ofNat 1392995741159471541583985955842730859255753162588534384848923226599650521801112524187500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 134939630367192409051327175340821453489963774940547549016094634222412109374999999999999999999999999),(Int.ofNat 31844755529801561406681139222152906089796958570514735867949703271484375000000000000000000000000000),(Int.ofNat 918321342389757657878635097822922217868131353417479332706570269346563259174357492343750000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 30562491498773579290285716868570145463048113008858985538623906419372558593750000000000000000000000),(Int.negSucc 129810574243080480585745485926490410982968392693924547698791446813964843749999999999999999999999999),(Int.negSucc 1512121649597232684920523690441965826155188131697721108859164227294921874999999999999999999999999),(Int.ofNat 754166766203965065520925299252058441242853675344097213968698588511435134257989955437500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 79772256411870412937456211271024253838959812290745370831188454008483886718749999999999999999999999),(Int.negSucc 22040354394492452590794402494061532934458158517631691987630680090332031249999999999999999999999999),(Int.negSucc 68225876008394820868123849515631709658059481536122635062476899224853515624999999999999999999999999),(Int.negSucc 33586734797968044660126764249454077115358489272254427756342234873962402343749999999999999999999999),(Int.ofNat 669737944195257326998208571426638009292151617100235610339975833068600940964694087968750000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 24604882456548416823585247201227054187955849640943192646282273794555664062499999999999999999999999),(Int.negSucc 75925464318786466588269944210275971958713275605778119843211063452148437499999999999999999999999999),(Int.negSucc 34868998828996026776522186603036837742107334833910178085668031726074218749999999999999999999999999),(Int.negSucc 65661347946338856635333004808466188404561790412811134403825305520629882812499999999999999999999999),(Int.negSucc 45133115201443636729459126004846621296258820026877163525053789657592773437499999999999999999999999),(Int.ofNat 619435374276293301818053042522589593178713750655408441650484866589178929546817131250000000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 4249148367213479432205329508843269200748732158343473814630170947792968734521930914015356901613256411328782875000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 118213015745855335916779944054895243529522489191407540074163380962847375626027631244524121093750000000000000000000000000000),(Int.ofNat 2777220516546087319877355726726509283838063364159737836249504346887245544793827495810025693442429553613905937500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 401904666041044670714199612786757080083286144020833837919658691612880378135843995490442553710937499999999999999999999999999),(Int.ofNat 2778713907985239449602263102461706613229924575971192498972051020799048538424280435898645019531250000000000000000000000000),(Int.ofNat 2305953356304643744788416814671631994491832594042104718628217883077638220143572608222317044196079524205795375000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 55159544849777999626879908225655531008080388546006252590443976562395208961262911000464770507812499999999999999999999999999),(Int.negSucc 228089889767754953484753098802405367219355204654901502651410608863297605636782421181352307128906249999999999999999999999999),(Int.negSucc 98392131079272238091348205869842990060899092573230065105685634637620808130142788545686654663085937499999999999999999999999),(Int.ofNat 2037864804349520726498498827400194159455807685334320804058150768031681872025602040117576603824966552468652187500000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 228532105445411335170539760506206305545683266283420045255051334087637793548553453245453662109374999999999999999999999999999),(Int.negSucc 112655587929884857017575417849971830303062640039465155076219278921249278549179070372726831054687499999999999999999999999999),(Int.negSucc 199562976066529715632298674842147686735028109722431322710343320296040664798709857527271954345703124999999999999999999999999),(Int.negSucc 141624717308766476555816503514030449113717796600453877620927292712846407299022666090908538818359374999999999999999999999999),(Int.ofNat 1894286854083162366666367559096944929080072955971661517150666367153689777881795401388478719495308329027612500000000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 6917175010651141901348422339764192470806046252581466082588829854285427941321300996439620762946884666649484636854210119822714182525625000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 34810811879068831952813989401036595546199542697082687974698339332245968483245757142192161656887114176953116894604492187500000000000000000000000000),(Int.ofNat 5655414151073468047230443914876418086210085320664535662111242581691967899392821336203256649085849028531221128228414502384543024904250000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 564946431026188460424570798209656760786616434123522713815004530280980227970229502292261512921061810662455732711889648437499999999999999999999999999),(Int.negSucc 258364045197295825367726314651824497326602447536932468214567229913621461171844297863315545136944426579008960972760009765624999999999999999999999999),(Int.ofNat 5079906646494229391102400098460069778193194176913427019671850466912953482227548538399537094940222956255798143701607616163231992083125000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 265067809573559814235878404404310082620208445713220012920153095474367129743491872575034675632087348242751307908642578124999999999999999999999999999),(Int.negSucc 551538902273660482688266618704685590199404437770947624403832799159488890826934352868823251930775967334971038840124511718749999999999999999999999999),(Int.negSucc 360558173806926703720007809171101918479940443065795883414712996702741050104639366006297534398316887940157884885803222656249999999999999999999999999),(Int.ofNat 4693011460933869506572410859605585702264101298138265081956313170935174090908863755071632627851737342073626226946117278466392773275000000000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 9206145389015368397332547795326683186522309491020035731125053088337568159209903375236862064747061642905469533092760363555160469485019092018577633664211398750000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 415961722305394285696771420249179935705312505953321389310781441037287593395982934386434400861144622657949592832884149666310609981576423309326171874999999999999999999999999),(Int.ofNat 8194451177630991162252264838054151872282075667751404411848693108423602456222333625630643006923992656499517006977430202643114907804264023412888687188029784375000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 895676864550363190941401805541415282538791069392878083469073579446030485786023402818769865578233463233353058866148411986022327442712443908691406249999999999999999999999999),(Int.negSucc 622193643117138751563175146041145815692503354445336125879150049614562537537639150022635716331861985429449709854691651654008693709080317077636718749999999999999999999999999),(Int.ofNat 7623203018406546452163898080144651647422051265673007217671147052870025520059406352793398200753341489799952481434592788265855845270425831925902846602989625000000000000000000)]]
noncomputable def state06 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 10881072786815424587666001561432948450099012359692028823656497256061107593166153867336048143352136098485189264075458754452096780756325105689364095779567925158270182858321154275181250000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 881945652737028736733736202051223078567061653625250714579203541797950894061239033630363002922926594579833217265366158769051171805446519742294193514805565153013305664062499999999999999999999999999),(Int.ofNat 10029828385852833147476513204745801543964053944122340413297977031122267931974607857941381441031532996197587853944408740735352417603699693871540610938089512524743348450969355750750000000000000000000)]]
noncomputable def state07 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 7 table07

noncomputable def table08 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 11770123107184561891049453692898067675744205221381287294377471400620364673573983006348673669371326635112826167830848789122817200442744841167880429045604332143237332234362923729700397859711196961323341250000000000000000000)]]
noncomputable def state08 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 8 table08

noncomputable def table09 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state09 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 9 table09

theorem covered : ∀ i : X, ∃ k : Fin 9, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base07")
theorem baseRow07 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨7,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨7,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base08")
theorem baseRow08 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨8,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 11 1 (rep ⟨8,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 11 1 i k := by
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
  · exact baseRow08 w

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

theorem step08 : Bareiss.FiniteNext.Step state08 state09 ⟨8,by decide⟩ (state07 ⟨7,by decide⟩ ⟨7,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨8,by decide⟩ table08 table09 (state07 ⟨7,by decide⟩ ⟨7,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 9),(⟨1,by decide⟩ : Fin 9),(⟨2,by decide⟩ : Fin 9),(⟨3,by decide⟩ : Fin 9),(⟨4,by decide⟩ : Fin 9),(⟨5,by decide⟩ : Fin 9),(⟨6,by decide⟩ : Fin 9),(⟨7,by decide⟩ : Fin 9),(⟨8,by decide⟩ : Fin 9)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  apply Bareiss.FiniteNext.run_cons_of_step step05
  apply Bareiss.FiniteNext.run_cons_of_step step06
  apply Bareiss.FiniteNext.run_cons_of_step step07
  apply Bareiss.FiniteNext.run_cons_of_step step08
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 10 11 1 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_11_1
