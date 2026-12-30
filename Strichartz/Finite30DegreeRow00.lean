module

public import Strichartz.Finite30DegreeWeights
import all Strichartz.Finite30DegreeWeights

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30.DegreeRow00
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
def L (d : ℕ) : ℤ := if d < 104 then ([0,0,458173560096380838600,168741971919278323659,253486240517767420009,297582517645563642134,326944497949316934991,295530161656441383912,275947395609487828622,284758149463291888736,271808038573187488739,279538907295216314792,257015970945141769667,282637771541859769616,246358153938677345237,192105658662695354285,179533179299194633301,192592470199244333927,181178903814361213829,190229172834749062628,180358716345440280596,189993548269855975079,180970999786514371874,190054825246484517971,181672767066474589280,190495435887956421623,182641770050064840965,191221519428483521129,183767612914311482195,192175446330522305912,185039596504565084846,193086333451357709378,186222582581143899011,194179592526444728594,187525204659711773108,195398809831268197088,188894453292232904159,196744714853645121323,190331787454341305090,198204176812869384965,191825049015753534851,199772332456827611594,193371076862595898769,201446750159463113000,194969141507051390381,203227673083381558004,196623133550810710823,205116803366822628353,198338645733804242978,207119976912322375751,200128079348921096717,209244488598050864828,202007239965529745405,211498605952600835498,203995094266872357080,213892298642804709422,206113283724853456811,216435050010283570619,208383692973983238488,219135613908841496645,210828936136588902464,222002257867071227414,213467979895912616777,225040331462297476988,216317602471745530076,228253725296210946503,219389961994371083411,231643898344445648885,222692839667170679054,235209391631367571208,226228667116201005215,238947044043103018799,229995742203222380147,242850776514510271133,233987742700487414504,246913051004813594759,238194455778558017804,251123897847180568016,242602264331516736071,255472617886961762780,247195362789995095940,259947052993873738001,251955270795962267015,264533829224604708524,256862049015753405974,269219329473237220373,261895271790492331853,273989207146036813109,267033540810880188404,278829601974480363935,272255944092829457021,283725924202227743591,277542055977463956740,288664556723361498101,282872180293724513060,293631882431964173489,288228079846185964406,298615500035146659884,293592003764634486845,303603008240019847415,298948875967518613475,308583464729328639137,304284349861103883857,313546170348423606926] : List ℤ).getD d 0 else 274638694465778234000
def H (d : ℕ) : ℤ := if d < 104 then ([0,0,475344562146311147400,174498671808743649411,262810676615151268561,310761674779755951686,341306328502741734439,312420923483342239848,291179872167327125438,300437397591055912544,286830618557785392731,294953500541463963368,271288481709072317243,298209500541463954064,260090233121501727773,203086727785657571765,189876729041150390429,203598224333052422783,191605904182393323341,201115089995324871812,190744127032361938484,200867517490616774591,191387457854709708146,200931901671407734859,192124810020434753120,201394854590428449167,193142948752387041485,202157756034245145041,194325880328030478155,203160054213780609848,195662363065004736734,204117130171093852562,196905335444163553019,205265825714094477026,198274010271533291732,206546866517609853152,199712690120874153911,207961019059982730467,201222907948871638610,209494486731043617485,202791889116479920379,211142159675174184026,204416312217547084601,212901482964565265000,206095410773730381749,214772712091997776916,207833272669524475967,216757635506938135337,209635774238890446962,218862385036128336479,211515945613655036693,221094625462995875612,213490393824577818245,223463043542091914042,215579047308570279320,225978114477434028638,217804644923133989219,228649802487477963251,220190181018551433752,231487305312336712205,222759416423447848256,234499309706561436806,225532279574734720433,237691436511332300252,228526399474295289404,241067773611143966687,231754550761175380619,244629853962681935165,235224909204364322366,248376144609260706632,238940029731671279735,252303324144728366471,242898123893629837163,256405005249562001957,247092548877936165416,260673267647553201311,251512573987791771116,265097636134684387664,256143891627465329759,269666869028595234620,260969894766197268260,274368191690239916729,265971165952637931935,279187552016668025996,271126754778752167046,284110642412148237917,276415199850942986837,289122388802606478461,281814017804489738516,294208228099530506615,287301236260233602309,299352830736065331839,292855393824577591460,304541889116479629629,298455795582267468740,309761095645042075481,304083279574734495974,314997420189925927436,309719194828971768005,320237832619304443535,315347700792562461275,325470835758036380873,320953723391432501753,330685187923761413054] : List ℤ).getD d 0 else 289804810020434474000
theorem at000 : ∀ i : Fin 1, valid i.val (0-i.val) →
      L 0 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,0-i.val)).1 - ((row 0).read (i.val,0-i.val)).2 ∧
      H 0 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,0-i.val)).1 - ((row 0).read (i.val,0-i.val)).2 := by decide +kernel
theorem at001 : ∀ i : Fin 2, valid i.val (1-i.val) →
      L 1 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,1-i.val)).1 - ((row 0).read (i.val,1-i.val)).2 ∧
      H 1 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,1-i.val)).1 - ((row 0).read (i.val,1-i.val)).2 := by decide +kernel
theorem at002 : ∀ i : Fin 3, valid i.val (2-i.val) →
      L 2 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,2-i.val)).1 - ((row 0).read (i.val,2-i.val)).2 ∧
      H 2 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,2-i.val)).1 - ((row 0).read (i.val,2-i.val)).2 := by decide +kernel
theorem at003 : ∀ i : Fin 4, valid i.val (3-i.val) →
      L 3 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,3-i.val)).1 - ((row 0).read (i.val,3-i.val)).2 ∧
      H 3 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,3-i.val)).1 - ((row 0).read (i.val,3-i.val)).2 := by decide +kernel
theorem at004 : ∀ i : Fin 5, valid i.val (4-i.val) →
      L 4 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,4-i.val)).1 - ((row 0).read (i.val,4-i.val)).2 ∧
      H 4 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,4-i.val)).1 - ((row 0).read (i.val,4-i.val)).2 := by decide +kernel
theorem at005 : ∀ i : Fin 6, valid i.val (5-i.val) →
      L 5 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,5-i.val)).1 - ((row 0).read (i.val,5-i.val)).2 ∧
      H 5 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,5-i.val)).1 - ((row 0).read (i.val,5-i.val)).2 := by decide +kernel
theorem at006 : ∀ i : Fin 7, valid i.val (6-i.val) →
      L 6 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,6-i.val)).1 - ((row 0).read (i.val,6-i.val)).2 ∧
      H 6 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,6-i.val)).1 - ((row 0).read (i.val,6-i.val)).2 := by decide +kernel
theorem at007 : ∀ i : Fin 8, valid i.val (7-i.val) →
      L 7 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,7-i.val)).1 - ((row 0).read (i.val,7-i.val)).2 ∧
      H 7 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,7-i.val)).1 - ((row 0).read (i.val,7-i.val)).2 := by decide +kernel
theorem at008 : ∀ i : Fin 9, valid i.val (8-i.val) →
      L 8 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,8-i.val)).1 - ((row 0).read (i.val,8-i.val)).2 ∧
      H 8 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,8-i.val)).1 - ((row 0).read (i.val,8-i.val)).2 := by decide +kernel
theorem at009 : ∀ i : Fin 10, valid i.val (9-i.val) →
      L 9 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,9-i.val)).1 - ((row 0).read (i.val,9-i.val)).2 ∧
      H 9 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,9-i.val)).1 - ((row 0).read (i.val,9-i.val)).2 := by decide +kernel
theorem at010 : ∀ i : Fin 11, valid i.val (10-i.val) →
      L 10 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,10-i.val)).1 - ((row 0).read (i.val,10-i.val)).2 ∧
      H 10 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,10-i.val)).1 - ((row 0).read (i.val,10-i.val)).2 := by decide +kernel
theorem at011 : ∀ i : Fin 12, valid i.val (11-i.val) →
      L 11 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,11-i.val)).1 - ((row 0).read (i.val,11-i.val)).2 ∧
      H 11 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,11-i.val)).1 - ((row 0).read (i.val,11-i.val)).2 := by decide +kernel
theorem at012 : ∀ i : Fin 13, valid i.val (12-i.val) →
      L 12 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,12-i.val)).1 - ((row 0).read (i.val,12-i.val)).2 ∧
      H 12 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,12-i.val)).1 - ((row 0).read (i.val,12-i.val)).2 := by decide +kernel
theorem at013 : ∀ i : Fin 14, valid i.val (13-i.val) →
      L 13 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,13-i.val)).1 - ((row 0).read (i.val,13-i.val)).2 ∧
      H 13 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,13-i.val)).1 - ((row 0).read (i.val,13-i.val)).2 := by decide +kernel
theorem at014 : ∀ i : Fin 15, valid i.val (14-i.val) →
      L 14 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,14-i.val)).1 - ((row 0).read (i.val,14-i.val)).2 ∧
      H 14 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,14-i.val)).1 - ((row 0).read (i.val,14-i.val)).2 := by decide +kernel
theorem at015 : ∀ i : Fin 16, valid i.val (15-i.val) →
      L 15 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,15-i.val)).1 - ((row 0).read (i.val,15-i.val)).2 ∧
      H 15 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,15-i.val)).1 - ((row 0).read (i.val,15-i.val)).2 := by decide +kernel
theorem at016 : ∀ i : Fin 17, valid i.val (16-i.val) →
      L 16 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,16-i.val)).1 - ((row 0).read (i.val,16-i.val)).2 ∧
      H 16 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,16-i.val)).1 - ((row 0).read (i.val,16-i.val)).2 := by decide +kernel
theorem at017 : ∀ i : Fin 18, valid i.val (17-i.val) →
      L 17 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,17-i.val)).1 - ((row 0).read (i.val,17-i.val)).2 ∧
      H 17 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,17-i.val)).1 - ((row 0).read (i.val,17-i.val)).2 := by decide +kernel
theorem at018 : ∀ i : Fin 19, valid i.val (18-i.val) →
      L 18 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,18-i.val)).1 - ((row 0).read (i.val,18-i.val)).2 ∧
      H 18 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,18-i.val)).1 - ((row 0).read (i.val,18-i.val)).2 := by decide +kernel
theorem at019 : ∀ i : Fin 20, valid i.val (19-i.val) →
      L 19 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,19-i.val)).1 - ((row 0).read (i.val,19-i.val)).2 ∧
      H 19 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,19-i.val)).1 - ((row 0).read (i.val,19-i.val)).2 := by decide +kernel
theorem at020 : ∀ i : Fin 21, valid i.val (20-i.val) →
      L 20 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,20-i.val)).1 - ((row 0).read (i.val,20-i.val)).2 ∧
      H 20 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,20-i.val)).1 - ((row 0).read (i.val,20-i.val)).2 := by decide +kernel
theorem at021 : ∀ i : Fin 22, valid i.val (21-i.val) →
      L 21 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,21-i.val)).1 - ((row 0).read (i.val,21-i.val)).2 ∧
      H 21 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,21-i.val)).1 - ((row 0).read (i.val,21-i.val)).2 := by decide +kernel
theorem at022 : ∀ i : Fin 23, valid i.val (22-i.val) →
      L 22 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,22-i.val)).1 - ((row 0).read (i.val,22-i.val)).2 ∧
      H 22 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,22-i.val)).1 - ((row 0).read (i.val,22-i.val)).2 := by decide +kernel
theorem at023 : ∀ i : Fin 24, valid i.val (23-i.val) →
      L 23 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,23-i.val)).1 - ((row 0).read (i.val,23-i.val)).2 ∧
      H 23 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,23-i.val)).1 - ((row 0).read (i.val,23-i.val)).2 := by decide +kernel
theorem at024 : ∀ i : Fin 25, valid i.val (24-i.val) →
      L 24 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,24-i.val)).1 - ((row 0).read (i.val,24-i.val)).2 ∧
      H 24 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,24-i.val)).1 - ((row 0).read (i.val,24-i.val)).2 := by decide +kernel
theorem at025 : ∀ i : Fin 26, valid i.val (25-i.val) →
      L 25 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,25-i.val)).1 - ((row 0).read (i.val,25-i.val)).2 ∧
      H 25 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,25-i.val)).1 - ((row 0).read (i.val,25-i.val)).2 := by decide +kernel
theorem at026 : ∀ i : Fin 27, valid i.val (26-i.val) →
      L 26 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,26-i.val)).1 - ((row 0).read (i.val,26-i.val)).2 ∧
      H 26 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,26-i.val)).1 - ((row 0).read (i.val,26-i.val)).2 := by decide +kernel
theorem at027 : ∀ i : Fin 28, valid i.val (27-i.val) →
      L 27 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,27-i.val)).1 - ((row 0).read (i.val,27-i.val)).2 ∧
      H 27 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,27-i.val)).1 - ((row 0).read (i.val,27-i.val)).2 := by decide +kernel
theorem at028 : ∀ i : Fin 29, valid i.val (28-i.val) →
      L 28 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,28-i.val)).1 - ((row 0).read (i.val,28-i.val)).2 ∧
      H 28 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,28-i.val)).1 - ((row 0).read (i.val,28-i.val)).2 := by decide +kernel
theorem at029 : ∀ i : Fin 30, valid i.val (29-i.val) →
      L 29 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,29-i.val)).1 - ((row 0).read (i.val,29-i.val)).2 ∧
      H 29 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,29-i.val)).1 - ((row 0).read (i.val,29-i.val)).2 := by decide +kernel
theorem at030 : ∀ i : Fin 31, valid i.val (30-i.val) →
      L 30 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,30-i.val)).1 - ((row 0).read (i.val,30-i.val)).2 ∧
      H 30 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,30-i.val)).1 - ((row 0).read (i.val,30-i.val)).2 := by decide +kernel
theorem at031 : ∀ i : Fin 32, valid i.val (31-i.val) →
      L 31 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,31-i.val)).1 - ((row 0).read (i.val,31-i.val)).2 ∧
      H 31 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,31-i.val)).1 - ((row 0).read (i.val,31-i.val)).2 := by decide +kernel
theorem at032 : ∀ i : Fin 33, valid i.val (32-i.val) →
      L 32 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,32-i.val)).1 - ((row 0).read (i.val,32-i.val)).2 ∧
      H 32 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,32-i.val)).1 - ((row 0).read (i.val,32-i.val)).2 := by decide +kernel
theorem at033 : ∀ i : Fin 34, valid i.val (33-i.val) →
      L 33 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,33-i.val)).1 - ((row 0).read (i.val,33-i.val)).2 ∧
      H 33 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,33-i.val)).1 - ((row 0).read (i.val,33-i.val)).2 := by decide +kernel
theorem at034 : ∀ i : Fin 35, valid i.val (34-i.val) →
      L 34 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,34-i.val)).1 - ((row 0).read (i.val,34-i.val)).2 ∧
      H 34 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,34-i.val)).1 - ((row 0).read (i.val,34-i.val)).2 := by decide +kernel
theorem at035 : ∀ i : Fin 36, valid i.val (35-i.val) →
      L 35 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,35-i.val)).1 - ((row 0).read (i.val,35-i.val)).2 ∧
      H 35 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,35-i.val)).1 - ((row 0).read (i.val,35-i.val)).2 := by decide +kernel
theorem at036 : ∀ i : Fin 37, valid i.val (36-i.val) →
      L 36 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,36-i.val)).1 - ((row 0).read (i.val,36-i.val)).2 ∧
      H 36 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,36-i.val)).1 - ((row 0).read (i.val,36-i.val)).2 := by decide +kernel
theorem at037 : ∀ i : Fin 38, valid i.val (37-i.val) →
      L 37 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,37-i.val)).1 - ((row 0).read (i.val,37-i.val)).2 ∧
      H 37 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,37-i.val)).1 - ((row 0).read (i.val,37-i.val)).2 := by decide +kernel
theorem at038 : ∀ i : Fin 39, valid i.val (38-i.val) →
      L 38 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,38-i.val)).1 - ((row 0).read (i.val,38-i.val)).2 ∧
      H 38 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,38-i.val)).1 - ((row 0).read (i.val,38-i.val)).2 := by decide +kernel
theorem at039 : ∀ i : Fin 40, valid i.val (39-i.val) →
      L 39 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,39-i.val)).1 - ((row 0).read (i.val,39-i.val)).2 ∧
      H 39 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,39-i.val)).1 - ((row 0).read (i.val,39-i.val)).2 := by decide +kernel
theorem at040 : ∀ i : Fin 41, valid i.val (40-i.val) →
      L 40 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,40-i.val)).1 - ((row 0).read (i.val,40-i.val)).2 ∧
      H 40 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,40-i.val)).1 - ((row 0).read (i.val,40-i.val)).2 := by decide +kernel
theorem at041 : ∀ i : Fin 42, valid i.val (41-i.val) →
      L 41 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,41-i.val)).1 - ((row 0).read (i.val,41-i.val)).2 ∧
      H 41 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,41-i.val)).1 - ((row 0).read (i.val,41-i.val)).2 := by decide +kernel
theorem at042 : ∀ i : Fin 43, valid i.val (42-i.val) →
      L 42 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,42-i.val)).1 - ((row 0).read (i.val,42-i.val)).2 ∧
      H 42 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,42-i.val)).1 - ((row 0).read (i.val,42-i.val)).2 := by decide +kernel
theorem at043 : ∀ i : Fin 44, valid i.val (43-i.val) →
      L 43 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,43-i.val)).1 - ((row 0).read (i.val,43-i.val)).2 ∧
      H 43 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,43-i.val)).1 - ((row 0).read (i.val,43-i.val)).2 := by decide +kernel
theorem at044 : ∀ i : Fin 45, valid i.val (44-i.val) →
      L 44 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,44-i.val)).1 - ((row 0).read (i.val,44-i.val)).2 ∧
      H 44 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,44-i.val)).1 - ((row 0).read (i.val,44-i.val)).2 := by decide +kernel
theorem at045 : ∀ i : Fin 46, valid i.val (45-i.val) →
      L 45 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,45-i.val)).1 - ((row 0).read (i.val,45-i.val)).2 ∧
      H 45 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,45-i.val)).1 - ((row 0).read (i.val,45-i.val)).2 := by decide +kernel
theorem at046 : ∀ i : Fin 47, valid i.val (46-i.val) →
      L 46 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,46-i.val)).1 - ((row 0).read (i.val,46-i.val)).2 ∧
      H 46 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,46-i.val)).1 - ((row 0).read (i.val,46-i.val)).2 := by decide +kernel
theorem at047 : ∀ i : Fin 48, valid i.val (47-i.val) →
      L 47 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,47-i.val)).1 - ((row 0).read (i.val,47-i.val)).2 ∧
      H 47 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,47-i.val)).1 - ((row 0).read (i.val,47-i.val)).2 := by decide +kernel
theorem at048 : ∀ i : Fin 49, valid i.val (48-i.val) →
      L 48 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,48-i.val)).1 - ((row 0).read (i.val,48-i.val)).2 ∧
      H 48 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,48-i.val)).1 - ((row 0).read (i.val,48-i.val)).2 := by decide +kernel
theorem at049 : ∀ i : Fin 50, valid i.val (49-i.val) →
      L 49 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,49-i.val)).1 - ((row 0).read (i.val,49-i.val)).2 ∧
      H 49 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,49-i.val)).1 - ((row 0).read (i.val,49-i.val)).2 := by decide +kernel
theorem at050 : ∀ i : Fin 51, valid i.val (50-i.val) →
      L 50 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,50-i.val)).1 - ((row 0).read (i.val,50-i.val)).2 ∧
      H 50 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,50-i.val)).1 - ((row 0).read (i.val,50-i.val)).2 := by decide +kernel
theorem at051 : ∀ i : Fin 52, valid i.val (51-i.val) →
      L 51 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,51-i.val)).1 - ((row 0).read (i.val,51-i.val)).2 ∧
      H 51 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,51-i.val)).1 - ((row 0).read (i.val,51-i.val)).2 := by decide +kernel
theorem at052 : ∀ i : Fin 53, valid i.val (52-i.val) →
      L 52 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,52-i.val)).1 - ((row 0).read (i.val,52-i.val)).2 ∧
      H 52 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,52-i.val)).1 - ((row 0).read (i.val,52-i.val)).2 := by decide +kernel
theorem at053 : ∀ i : Fin 54, valid i.val (53-i.val) →
      L 53 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,53-i.val)).1 - ((row 0).read (i.val,53-i.val)).2 ∧
      H 53 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,53-i.val)).1 - ((row 0).read (i.val,53-i.val)).2 := by decide +kernel
theorem at054 : ∀ i : Fin 55, valid i.val (54-i.val) →
      L 54 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,54-i.val)).1 - ((row 0).read (i.val,54-i.val)).2 ∧
      H 54 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,54-i.val)).1 - ((row 0).read (i.val,54-i.val)).2 := by decide +kernel
theorem at055 : ∀ i : Fin 56, valid i.val (55-i.val) →
      L 55 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,55-i.val)).1 - ((row 0).read (i.val,55-i.val)).2 ∧
      H 55 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,55-i.val)).1 - ((row 0).read (i.val,55-i.val)).2 := by decide +kernel
theorem at056 : ∀ i : Fin 57, valid i.val (56-i.val) →
      L 56 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,56-i.val)).1 - ((row 0).read (i.val,56-i.val)).2 ∧
      H 56 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,56-i.val)).1 - ((row 0).read (i.val,56-i.val)).2 := by decide +kernel
theorem at057 : ∀ i : Fin 58, valid i.val (57-i.val) →
      L 57 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,57-i.val)).1 - ((row 0).read (i.val,57-i.val)).2 ∧
      H 57 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,57-i.val)).1 - ((row 0).read (i.val,57-i.val)).2 := by decide +kernel
theorem at058 : ∀ i : Fin 59, valid i.val (58-i.val) →
      L 58 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,58-i.val)).1 - ((row 0).read (i.val,58-i.val)).2 ∧
      H 58 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,58-i.val)).1 - ((row 0).read (i.val,58-i.val)).2 := by decide +kernel
theorem at059 : ∀ i : Fin 60, valid i.val (59-i.val) →
      L 59 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,59-i.val)).1 - ((row 0).read (i.val,59-i.val)).2 ∧
      H 59 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,59-i.val)).1 - ((row 0).read (i.val,59-i.val)).2 := by decide +kernel
theorem at060 : ∀ i : Fin 61, valid i.val (60-i.val) →
      L 60 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,60-i.val)).1 - ((row 0).read (i.val,60-i.val)).2 ∧
      H 60 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,60-i.val)).1 - ((row 0).read (i.val,60-i.val)).2 := by decide +kernel
theorem at061 : ∀ i : Fin 62, valid i.val (61-i.val) →
      L 61 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,61-i.val)).1 - ((row 0).read (i.val,61-i.val)).2 ∧
      H 61 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,61-i.val)).1 - ((row 0).read (i.val,61-i.val)).2 := by decide +kernel
theorem at062 : ∀ i : Fin 63, valid i.val (62-i.val) →
      L 62 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,62-i.val)).1 - ((row 0).read (i.val,62-i.val)).2 ∧
      H 62 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,62-i.val)).1 - ((row 0).read (i.val,62-i.val)).2 := by decide +kernel
theorem at063 : ∀ i : Fin 64, valid i.val (63-i.val) →
      L 63 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,63-i.val)).1 - ((row 0).read (i.val,63-i.val)).2 ∧
      H 63 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,63-i.val)).1 - ((row 0).read (i.val,63-i.val)).2 := by decide +kernel
theorem at064 : ∀ i : Fin 65, valid i.val (64-i.val) →
      L 64 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,64-i.val)).1 - ((row 0).read (i.val,64-i.val)).2 ∧
      H 64 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,64-i.val)).1 - ((row 0).read (i.val,64-i.val)).2 := by decide +kernel
theorem at065 : ∀ i : Fin 66, valid i.val (65-i.val) →
      L 65 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,65-i.val)).1 - ((row 0).read (i.val,65-i.val)).2 ∧
      H 65 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,65-i.val)).1 - ((row 0).read (i.val,65-i.val)).2 := by decide +kernel
theorem at066 : ∀ i : Fin 67, valid i.val (66-i.val) →
      L 66 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,66-i.val)).1 - ((row 0).read (i.val,66-i.val)).2 ∧
      H 66 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,66-i.val)).1 - ((row 0).read (i.val,66-i.val)).2 := by decide +kernel
theorem at067 : ∀ i : Fin 68, valid i.val (67-i.val) →
      L 67 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,67-i.val)).1 - ((row 0).read (i.val,67-i.val)).2 ∧
      H 67 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,67-i.val)).1 - ((row 0).read (i.val,67-i.val)).2 := by decide +kernel
theorem at068 : ∀ i : Fin 69, valid i.val (68-i.val) →
      L 68 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,68-i.val)).1 - ((row 0).read (i.val,68-i.val)).2 ∧
      H 68 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,68-i.val)).1 - ((row 0).read (i.val,68-i.val)).2 := by decide +kernel
theorem at069 : ∀ i : Fin 70, valid i.val (69-i.val) →
      L 69 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,69-i.val)).1 - ((row 0).read (i.val,69-i.val)).2 ∧
      H 69 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,69-i.val)).1 - ((row 0).read (i.val,69-i.val)).2 := by decide +kernel
theorem at070 : ∀ i : Fin 71, valid i.val (70-i.val) →
      L 70 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,70-i.val)).1 - ((row 0).read (i.val,70-i.val)).2 ∧
      H 70 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,70-i.val)).1 - ((row 0).read (i.val,70-i.val)).2 := by decide +kernel
theorem at071 : ∀ i : Fin 72, valid i.val (71-i.val) →
      L 71 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,71-i.val)).1 - ((row 0).read (i.val,71-i.val)).2 ∧
      H 71 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,71-i.val)).1 - ((row 0).read (i.val,71-i.val)).2 := by decide +kernel
theorem at072 : ∀ i : Fin 73, valid i.val (72-i.val) →
      L 72 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,72-i.val)).1 - ((row 0).read (i.val,72-i.val)).2 ∧
      H 72 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,72-i.val)).1 - ((row 0).read (i.val,72-i.val)).2 := by decide +kernel
theorem at073 : ∀ i : Fin 74, valid i.val (73-i.val) →
      L 73 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,73-i.val)).1 - ((row 0).read (i.val,73-i.val)).2 ∧
      H 73 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,73-i.val)).1 - ((row 0).read (i.val,73-i.val)).2 := by decide +kernel
theorem at074 : ∀ i : Fin 75, valid i.val (74-i.val) →
      L 74 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,74-i.val)).1 - ((row 0).read (i.val,74-i.val)).2 ∧
      H 74 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,74-i.val)).1 - ((row 0).read (i.val,74-i.val)).2 := by decide +kernel
theorem at075 : ∀ i : Fin 76, valid i.val (75-i.val) →
      L 75 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,75-i.val)).1 - ((row 0).read (i.val,75-i.val)).2 ∧
      H 75 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,75-i.val)).1 - ((row 0).read (i.val,75-i.val)).2 := by decide +kernel
theorem at076 : ∀ i : Fin 77, valid i.val (76-i.val) →
      L 76 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,76-i.val)).1 - ((row 0).read (i.val,76-i.val)).2 ∧
      H 76 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,76-i.val)).1 - ((row 0).read (i.val,76-i.val)).2 := by decide +kernel
theorem at077 : ∀ i : Fin 78, valid i.val (77-i.val) →
      L 77 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,77-i.val)).1 - ((row 0).read (i.val,77-i.val)).2 ∧
      H 77 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,77-i.val)).1 - ((row 0).read (i.val,77-i.val)).2 := by decide +kernel
theorem at078 : ∀ i : Fin 79, valid i.val (78-i.val) →
      L 78 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,78-i.val)).1 - ((row 0).read (i.val,78-i.val)).2 ∧
      H 78 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,78-i.val)).1 - ((row 0).read (i.val,78-i.val)).2 := by decide +kernel
theorem at079 : ∀ i : Fin 80, valid i.val (79-i.val) →
      L 79 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,79-i.val)).1 - ((row 0).read (i.val,79-i.val)).2 ∧
      H 79 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,79-i.val)).1 - ((row 0).read (i.val,79-i.val)).2 := by decide +kernel
theorem at080 : ∀ i : Fin 81, valid i.val (80-i.val) →
      L 80 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,80-i.val)).1 - ((row 0).read (i.val,80-i.val)).2 ∧
      H 80 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,80-i.val)).1 - ((row 0).read (i.val,80-i.val)).2 := by decide +kernel
theorem at081 : ∀ i : Fin 82, valid i.val (81-i.val) →
      L 81 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,81-i.val)).1 - ((row 0).read (i.val,81-i.val)).2 ∧
      H 81 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,81-i.val)).1 - ((row 0).read (i.val,81-i.val)).2 := by decide +kernel
theorem at082 : ∀ i : Fin 83, valid i.val (82-i.val) →
      L 82 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,82-i.val)).1 - ((row 0).read (i.val,82-i.val)).2 ∧
      H 82 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,82-i.val)).1 - ((row 0).read (i.val,82-i.val)).2 := by decide +kernel
theorem at083 : ∀ i : Fin 84, valid i.val (83-i.val) →
      L 83 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,83-i.val)).1 - ((row 0).read (i.val,83-i.val)).2 ∧
      H 83 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,83-i.val)).1 - ((row 0).read (i.val,83-i.val)).2 := by decide +kernel
theorem at084 : ∀ i : Fin 85, valid i.val (84-i.val) →
      L 84 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,84-i.val)).1 - ((row 0).read (i.val,84-i.val)).2 ∧
      H 84 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,84-i.val)).1 - ((row 0).read (i.val,84-i.val)).2 := by decide +kernel
theorem at085 : ∀ i : Fin 86, valid i.val (85-i.val) →
      L 85 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,85-i.val)).1 - ((row 0).read (i.val,85-i.val)).2 ∧
      H 85 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,85-i.val)).1 - ((row 0).read (i.val,85-i.val)).2 := by decide +kernel
theorem at086 : ∀ i : Fin 87, valid i.val (86-i.val) →
      L 86 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,86-i.val)).1 - ((row 0).read (i.val,86-i.val)).2 ∧
      H 86 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,86-i.val)).1 - ((row 0).read (i.val,86-i.val)).2 := by decide +kernel
theorem at087 : ∀ i : Fin 88, valid i.val (87-i.val) →
      L 87 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,87-i.val)).1 - ((row 0).read (i.val,87-i.val)).2 ∧
      H 87 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,87-i.val)).1 - ((row 0).read (i.val,87-i.val)).2 := by decide +kernel
theorem at088 : ∀ i : Fin 89, valid i.val (88-i.val) →
      L 88 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,88-i.val)).1 - ((row 0).read (i.val,88-i.val)).2 ∧
      H 88 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,88-i.val)).1 - ((row 0).read (i.val,88-i.val)).2 := by decide +kernel
theorem at089 : ∀ i : Fin 90, valid i.val (89-i.val) →
      L 89 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,89-i.val)).1 - ((row 0).read (i.val,89-i.val)).2 ∧
      H 89 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,89-i.val)).1 - ((row 0).read (i.val,89-i.val)).2 := by decide +kernel
theorem at090 : ∀ i : Fin 91, valid i.val (90-i.val) →
      L 90 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,90-i.val)).1 - ((row 0).read (i.val,90-i.val)).2 ∧
      H 90 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,90-i.val)).1 - ((row 0).read (i.val,90-i.val)).2 := by decide +kernel
theorem at091 : ∀ i : Fin 92, valid i.val (91-i.val) →
      L 91 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,91-i.val)).1 - ((row 0).read (i.val,91-i.val)).2 ∧
      H 91 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,91-i.val)).1 - ((row 0).read (i.val,91-i.val)).2 := by decide +kernel
theorem at092 : ∀ i : Fin 93, valid i.val (92-i.val) →
      L 92 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,92-i.val)).1 - ((row 0).read (i.val,92-i.val)).2 ∧
      H 92 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,92-i.val)).1 - ((row 0).read (i.val,92-i.val)).2 := by decide +kernel
theorem at093 : ∀ i : Fin 94, valid i.val (93-i.val) →
      L 93 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,93-i.val)).1 - ((row 0).read (i.val,93-i.val)).2 ∧
      H 93 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,93-i.val)).1 - ((row 0).read (i.val,93-i.val)).2 := by decide +kernel
theorem at094 : ∀ i : Fin 95, valid i.val (94-i.val) →
      L 94 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,94-i.val)).1 - ((row 0).read (i.val,94-i.val)).2 ∧
      H 94 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,94-i.val)).1 - ((row 0).read (i.val,94-i.val)).2 := by decide +kernel
theorem at095 : ∀ i : Fin 96, valid i.val (95-i.val) →
      L 95 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,95-i.val)).1 - ((row 0).read (i.val,95-i.val)).2 ∧
      H 95 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,95-i.val)).1 - ((row 0).read (i.val,95-i.val)).2 := by decide +kernel
theorem at096 : ∀ i : Fin 97, valid i.val (96-i.val) →
      L 96 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,96-i.val)).1 - ((row 0).read (i.val,96-i.val)).2 ∧
      H 96 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,96-i.val)).1 - ((row 0).read (i.val,96-i.val)).2 := by decide +kernel
theorem at097 : ∀ i : Fin 98, valid i.val (97-i.val) →
      L 97 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,97-i.val)).1 - ((row 0).read (i.val,97-i.val)).2 ∧
      H 97 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,97-i.val)).1 - ((row 0).read (i.val,97-i.val)).2 := by decide +kernel
theorem at098 : ∀ i : Fin 99, valid i.val (98-i.val) →
      L 98 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,98-i.val)).1 - ((row 0).read (i.val,98-i.val)).2 ∧
      H 98 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,98-i.val)).1 - ((row 0).read (i.val,98-i.val)).2 := by decide +kernel
theorem at099 : ∀ i : Fin 100, valid i.val (99-i.val) →
      L 99 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,99-i.val)).1 - ((row 0).read (i.val,99-i.val)).2 ∧
      H 99 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,99-i.val)).1 - ((row 0).read (i.val,99-i.val)).2 := by decide +kernel
theorem at100 : ∀ i : Fin 101, valid i.val (100-i.val) →
      L 100 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,100-i.val)).1 - ((row 0).read (i.val,100-i.val)).2 ∧
      H 100 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,100-i.val)).1 - ((row 0).read (i.val,100-i.val)).2 := by decide +kernel
theorem at101 : ∀ i : Fin 102, valid i.val (101-i.val) →
      L 101 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,101-i.val)).1 - ((row 0).read (i.val,101-i.val)).2 ∧
      H 101 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,101-i.val)).1 - ((row 0).read (i.val,101-i.val)).2 := by decide +kernel
theorem at102 : ∀ i : Fin 103, valid i.val (102-i.val) →
      L 102 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,102-i.val)).1 - ((row 0).read (i.val,102-i.val)).2 ∧
      H 102 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,102-i.val)).1 - ((row 0).read (i.val,102-i.val)).2 := by decide +kernel
theorem at103 : ∀ i : Fin 104, valid i.val (103-i.val) →
      L 103 ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,103-i.val)).1 - ((row 0).read (i.val,103-i.val)).2 ∧
      H 103 ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,103-i.val)).1 - ((row 0).read (i.val,103-i.val)).2 := by decide +kernel
theorem lowers : DegreeLowers (row 0) L H := by
  intro i k hv
  by_cases hd : i+k < 104
  · have hh : ∀ d : Fin 104, ∀ i : Fin (d.val+1), valid i.val (d.val-i.val) →
        L d.val ≤ (line (row 0).l (row 0).lo).1 * ((row 0).read (i.val,d.val-i.val)).1 - ((row 0).read (i.val,d.val-i.val)).2 ∧
        H d.val ≤ (line (row 0).l (row 0).hi).1 * ((row 0).read (i.val,d.val-i.val)).1 - ((row 0).read (i.val,d.val-i.val)).2 := by
      intro d
      fin_cases d
      · exact at000
      · exact at001
      · exact at002
      · exact at003
      · exact at004
      · exact at005
      · exact at006
      · exact at007
      · exact at008
      · exact at009
      · exact at010
      · exact at011
      · exact at012
      · exact at013
      · exact at014
      · exact at015
      · exact at016
      · exact at017
      · exact at018
      · exact at019
      · exact at020
      · exact at021
      · exact at022
      · exact at023
      · exact at024
      · exact at025
      · exact at026
      · exact at027
      · exact at028
      · exact at029
      · exact at030
      · exact at031
      · exact at032
      · exact at033
      · exact at034
      · exact at035
      · exact at036
      · exact at037
      · exact at038
      · exact at039
      · exact at040
      · exact at041
      · exact at042
      · exact at043
      · exact at044
      · exact at045
      · exact at046
      · exact at047
      · exact at048
      · exact at049
      · exact at050
      · exact at051
      · exact at052
      · exact at053
      · exact at054
      · exact at055
      · exact at056
      · exact at057
      · exact at058
      · exact at059
      · exact at060
      · exact at061
      · exact at062
      · exact at063
      · exact at064
      · exact at065
      · exact at066
      · exact at067
      · exact at068
      · exact at069
      · exact at070
      · exact at071
      · exact at072
      · exact at073
      · exact at074
      · exact at075
      · exact at076
      · exact at077
      · exact at078
      · exact at079
      · exact at080
      · exact at081
      · exact at082
      · exact at083
      · exact at084
      · exact at085
      · exact at086
      · exact at087
      · exact at088
      · exact at089
      · exact at090
      · exact at091
      · exact at092
      · exact at093
      · exact at094
      · exact at095
      · exact at096
      · exact at097
      · exact at098
      · exact at099
      · exact at100
      · exact at101
      · exact at102
      · exact at103
    have he : i+k-i=k := by omega
    have hm := hh ⟨i+k,hd⟩ ⟨i,by change i < i+k+1; omega⟩
    simpa only [he] using hm (by simpa only [he] using hv)
  · have hc := (row 0).constant_from (checked 0 (by decide)) (i := (i,k)) (by change 104 ≤ i+k; omega)
    unfold L H
    rw [if_neg hd,if_neg hd,hc]
    decide +kernel
end Strichartz.Med.Finite30.DegreeRow00
