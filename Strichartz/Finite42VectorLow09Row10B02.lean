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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_7_2
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 7 2
def ordering : List Index := [(0, 0), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
def rep (k : Fin 9) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 9, ordering.getD k.val (0,0) ∈ reps 7 2 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 9 := ⟨loc i, by
  have h : ∀ i : X, loc i < 9 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 1445000000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 2145745929600000000000000)],#[(Int.negSucc 910349999999999999999999),(Int.ofNat 70667444023739436298955040)],#[(Int.ofNat 0),(Int.negSucc 2275521640482798952820018),(Int.ofNat 5841657727979450059431342)],#[(Int.negSucc 910349999999999999999999),(Int.ofNat 505821984986333192816034),(Int.ofNat 504140985296789970960288),(Int.ofNat 1186104716195017351061832)],#[(Int.ofNat 0),(Int.ofNat 6874068329170089629850),(Int.negSucc 348703346611080974352491),(Int.negSucc 522122357763665515704686),(Int.ofNat 629650638951844621958214)],#[(Int.ofNat 455175000000000000000000),(Int.negSucc 910349999999999999999999),(Int.negSucc 244423507562579855025719),(Int.ofNat 173400000000000000000000),(Int.negSucc 234858946687437309492875),(Int.ofNat 1110028563658095217094058)],#[(Int.ofNat 0),(Int.ofNat 235665963603266663929320),(Int.ofNat 278939304956610385718670),(Int.ofNat 187414758963406540055304),(Int.negSucc 190204629701592765777785),(Int.ofNat 133342270598175028080147),(Int.ofNat 313868703811617138964455)],#[(Int.negSucc 455174999999999999999999),(Int.negSucc 455174999999999999999999),(Int.negSucc 253365128243240169921011),(Int.negSucc 130049999999999999999999),(Int.ofNat 196941083773316589547551),(Int.negSucc 183993463424257615033145),(Int.negSucc 93956598450603766559105),(Int.ofNat 275466699351877187901078)],#[(Int.ofNat 455175000000000000000000),(Int.ofNat 0),(Int.ofNat 355075885801433816954856),(Int.ofNat 0),(Int.negSucc 126924868100615199958943),(Int.negSucc 133526233047926294668160),(Int.ofNat 17261895819936928993020),(Int.negSucc 117044765066885372674883),(Int.ofNat 433993913368389814795524)]]
noncomputable def state00 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 150805643246674741209481265813405184000000000000000)],#[(Int.ofNat 0),(Int.negSucc 4882691297782680431828698210644662399999999999999),(Int.ofNat 12534713291928288997471280187165523200000000000000)],#[(Int.ofNat 0),(Int.ofNat 256628342886616760114376917115206400000000000000),(Int.ofNat 1081758467145120528134140179243724800000000000000),(Int.ofNat 1716342244354821680842300251919027200000000000000)],#[(Int.ofNat 0),(Int.ofNat 14750004137108992769317808158560000000000000000),(Int.negSucc 748228786628624954972861704616563199999999999999),(Int.negSucc 1120341923924540239099217005892035199999999999999),(Int.ofNat 1351070295600959807978488471785734400000000000000)],#[(Int.ofNat 0),(Int.negSucc 1539011245761359999999999999999999999999999999999),(Int.negSucc 524470746450960541196396793309311999999999999999),(Int.ofNat 786440905442640000000000000000000000000000000000),(Int.negSucc 503947628884712010299514117197529599999999999999),(Int.ofNat 2174654991584092298168803293846316800000000000000)],#[(Int.ofNat 0),(Int.ofNat 505679282146971193389709532095872000000000000000),(Int.ofNat 598532878216099839768922123225632000000000000000),(Int.ofNat 402144456192694698673687916890598400000000000000),(Int.negSucc 408130809973267939804490487599865599999999999999),(Int.ofNat 286118634379655823691341127819651200000000000000),(Int.ofNat 673482493632605481126576875332368000000000000000)],#[(Int.ofNat 0),(Int.negSucc 1391058464755679999999999999999999999999999999999),(Int.negSucc 543657192630514593323223852512755199999999999999),(Int.negSucc 693422819394479999999999999999999999999999999999),(Int.ofNat 422585528877606681113811463898409600000000000000),(Int.negSucc 187618944590607255359176798582521599999999999999),(Int.negSucc 201606988684444698756630297314937599999999999999),(Int.ofNat 383897268249637434057832485952108800000000000000)],#[(Int.ofNat 0),(Int.ofNat 414368561250000000000000000000000000000000000000),(Int.ofNat 761902636657541046574673728954137600000000000000),(Int.ofNat 414368561250000000000000000000000000000000000000),(Int.negSucc 272348519091911948567794175114342399999999999999),(Int.negSucc 493697651682408848505016648467465599999999999999),(Int.ofNat 37039642692808919915496891811392000000000000000),(Int.negSucc 43964047598257560166911407152166399999999999999),(Int.ofNat 724056392456397470403593479299110400000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 869844281582947933697285251478457200272225635089083244660342400000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 76611268922494540887032674165325953849754075701007304569913600000000000000),(Int.ofNat 120595935667572686952204832644608728553979494887690034197670400000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 52552868534341042719825836862080940115052683406910541905887999999999999999),(Int.negSucc 78740762096784221908336817291947110924002410120467201248447999999999999999),(Int.ofNat 94954768235276388637607617238853902901471514781260989965376000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 40362497677259689223175776439841376841530091627689101332479999999999999999),(Int.ofNat 55456090530084646771357900477265404551840000000000000000000000000000000000),(Int.negSucc 35407475258972748604997030834743607994221308184657749469183999999999999999),(Int.ofNat 151733569543130662936544834601825231423859546973282192796672000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 43216305460431237221004733892303261051401322115281612446848000000000000000),(Int.ofNat 28202724713682739846713779407926478448446023751950173484288000000000000000),(Int.negSucc 28687407604582396936358700954059353924649200011402117421823999999999999999),(Int.ofNat 20471459457758564580828914097650921266653063725692137282048000000000000000),(Int.ofNat 47214000378009580670458552549403441992227334732628616967680000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 41374274780726400392286441175405160767556911010972031326207999999999999999),(Int.negSucc 48568233477421049388571703064510547606079999999999999999999999999999999999),(Int.ofNat 29709389051068866389813376310318566064991755943193197904384000000000000000),(Int.negSucc 14183808914736145413092940366344849819617976429127288228863999999999999999),(Int.negSucc 13841360133087696275610069783341646487239693798192662805503999999999999999),(Int.ofNat 26078963988570153426866161840514603989144859073748924388352000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 54490351987928146485070409199116637256055944116826964373504000000000000000),(Int.ofNat 29072770379164415078063725958725117500000000000000000000000000000000000000),(Int.negSucc 19143834775716115318595376433997399390688174419961636765695999999999999999),(Int.negSucc 34400472599029896697855607276674731616325490036658717146623999999999999999),(Int.ofNat 2505538736508794007073212394157264959097634366262367815680000000000000000),(Int.negSucc 2821217321034694484286981693103164048441802915782592198655999999999999999),(Int.ofNat 50807547716995747629485487419761359034061260945339121596416000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 656675681126090811168648565864555910654527099666991071799768885710043188877201464320000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 427477767446608199298491252150688271858377698920281056462247944056405484286684256137599999999999999),(Int.ofNat 529383758117831046006691330828444698910480528683668932596694973026879399842175886457600000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 340374433511846303026377958838343738851997698297484351253685534544907938324066177792000000000000000),(Int.negSucc 218295245487663248819832716573047924207610804992951195368711831039399425593871960102399999999999999),(Int.ofNat 864393690886553078246291509363185212368482745396263596698946231394261245971891899859200000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 140718360141719510816342738297196082791516820681902030746656053948888103251236485977600000000000000),(Int.negSucc 150408407474389069181807888710055941506847359603523944526135305729103308780590803910399999999999999),(Int.ofNat 129645678721548438734818224209644363742064823356692708522732710213018906538552592892800000000000000),(Int.ofNat 259945041431212234392849435204578651019022515783611954784905922620768160032563834992000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 259122030342736709783988199750163532987421013860911497231415815903702804024056335436799999999999999),(Int.ofNat 156945090664980561165990706166178469040173874476523393140599068278570996800191022806400000000000000),(Int.negSucc 92885609873175067502606982988386173848810659602701504963478605753664059920437778950399999999999999),(Int.negSucc 67980112966991946217204825385045579025941354685900585581609445187974293398335427718399999999999999),(Int.ofNat 139071765684052227799152846316671317855826076749319855910670721299731105535915326611200000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 140009402829342055780657359600378560487953899416475889663515197253562873949292979558400000000000000),(Int.negSucc 91432459727384367164890085789859848745697068849165996203172587010402375841008390297599999999999999),(Int.negSucc 183837203115292171166304525882665474377044894517697712725974332344452814152958115446399999999999999),(Int.negSucc 1163372604253314581887825946566153820055621702321662618792701176016834649755083839999999999999999),(Int.negSucc 1323033763606535649790913000125490949429427797922763858525133447663743366977654233599999999999999),(Int.ofNat 273368127979668475700655628774478473464992052607661439057589913359148801132397291993600000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 189569790558260449657571939748098385068414924710071326417341037830454143538175851904994841117969173469052297600000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2475528047883399198129554051630374557608921999755881604205372729488662432850414506084985715480817938988288000000000000000),(Int.ofNat 519370616443412048783383525959393990543306383230971495543518149328866574820567025175366582966875484084275200000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 44393661958588911163632161447238017575227782344455022731158360953867801082608885145709306784336142060985177599999999999999),(Int.ofNat 42810228278798414624887759202118735857330459803032494550571869664107466897543256626297692938014526670815232000000000000000),(Int.ofNat 173476946910096989830287104193664838018672908566411446183006175208290477020131961854735673419644507276831897600000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 8860071714558079151859127595313206382753367524503325785734991061843562511807987528665540343721394636308403199999999999999),(Int.ofNat 31273175824717804080336799303342282683731172850227918080337572939223576249601723538870270240589644763009024000000000000000),(Int.negSucc 9401291670646479473772533550445209283461189530502037318413209569120140468679255305239204701733364605850316799999999999999),(Int.ofNat 27799021455928331903155958523228080349361672133613185144981474025731917324012951907594177450697366566750822400000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 219080391202011987234903512026707802331802435093322663683851477709213701398730029957489833423253118387558399999999999999),(Int.negSucc 193571476310685879150894027419375666697652836749231637330087279984991290853324848645847851406561708582382591999999999999999),(Int.negSucc 23528179124916513749597983061469383824888942606348737318724711872178189487817350502349792098620728554417561599999999999999),(Int.ofNat 40709259553794437339344943059763027504961519040310627138664983334539851181287955578987792778979121458341068800000000000000),(Int.ofNat 183839305660061517169744564084467794710841595304859701353668650738038122266266117619771130210351948728826265600000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 149923095329721005382766785036996767510341727358110477722440346897848640508133278973997817093749892544037666592879578810555055247916800000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 12525854086426081959331192173834388258654404894608212593064518061852075365581036107159122984141405893132838132497957230798787984745600000000000000),(Int.ofNat 47078325205108281108147359713808694678764721616637265750186012201073528659167519225065863717271733620913044790522487612828579894211200000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 9061372178447551253257493447782830809041693007103031814727104733364172761583114413611143162269492015926071798629824210904169674195200000000000000),(Int.negSucc 3312947295194240656002248518092102515756218946571208083264661352494118276910934024769752304950647721917952422883010676111098692358399999999999999),(Int.ofNat 7905506406808749319306254176267731084407939483627533854529121059245929113529362938779588503691462656872826302031798671011344608876800000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 55879580951880769792871222891000052688956772042698934753215354005617308694132691880820301416420671819819338203326482597758486872047999999999999999),(Int.negSucc 6806948845876543084168218302285663076020992494055446719546574901197107147795507889897588844459083382455859495433618657444989256947199999999999999),(Int.ofNat 11749033748572647800617449359550789588092349268896008736056501430094000889073492191067949453302920842926165951578876508513717017510400000000000000),(Int.ofNat 53070841019075795528603758893911001705734221330002910936777114849255632776611602730921609369234961924817455302064176004777349077337600000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 36404699276036098728818225567161433858130673963452437288199383092110142972741262892843254521459422517104739219279599422602340326608747489878189812235658288000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3218807897043348639695274513746746292847761516520805779674626715991616508497501287309178438667245781756523006497945777753776489561022083661572458723176582399999999999999),(Int.ofNat 5819015369763498888829994552468521915362190142724579172181835791316820428569720733008275839212247072284736165561707648989315489795589304036047667666502272000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1691088872161131364410903847416043371951495740128044095068868651861961211037576601742719660461347128417589741825310419779720214267427462001226143958846281599999999999999),(Int.ofNat 11962861699755293285038033060557505477896554152193262513199071587735478232295210340470064626188364427022216208802124869637907363966938453729327616335485523200000000000000),(Int.ofNat 25499934223369490774324675085254796080337538658730369132877287250169761491373784365997525742282164711894521943890068795183423620709390674506075059973973596800000000000000)]]
noncomputable def state06 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1343880873708602414169839983520975895243297911569444368193049072350961876658581004956398579511969728718883603775700785214512149002004786267480077806240924885977847305631963847596800000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2868544646161871823144416554712361702152769559288357272455002785144547233604985868768935858757559294486766106108034409720653731540804354056658291210498682965139281659689250252083200000000000000),(Int.ofNat 6172882525881627500025651004146185558565795723929896089473790965864668719579850245290695349989605179963892372206008661265277405181993555181622861704874519852551307095155091028348800000000000000)]]
noncomputable def state07 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 7 table07

noncomputable def table08 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1842354874294421398265468862572516197030781545057904708476523454825176798070476652170745447380656048103427929755675800605844997319278278283202149548223944180449393245089695643602200941744160221613843200000000000000)]]
noncomputable def state08 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 8 table08

noncomputable def table09 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state09 : Bareiss.ZMat (Fin 9) := Bareiss.Finite31.trailingTable 9 9 table09

theorem covered : ∀ i : X, ∃ k : Fin 9, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base07")
theorem baseRow07 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨7,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨7,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base08")
theorem baseRow08 : ∀ k : Fin 9,
    Bareiss.lift state00 1 denominator (position (rep ⟨8,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 7 2 (rep ⟨8,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 7 2 i k := by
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
theorem good : Good 10 7 2 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_7_2
