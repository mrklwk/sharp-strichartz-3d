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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_10_1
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
def denominator : ℤ := 9031250000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 3884065171875000000000000)],#[(Int.negSucc 448062890624999999999999),(Int.ofNat 3443759623061971814947752)],#[(Int.ofNat 320044921875000000000000),(Int.ofNat 166423359375000000000000),(Int.ofNat 2650034163973018308838632)],#[(Int.negSucc 320044921874999999999999),(Int.negSucc 217630546874999999999999),(Int.ofNat 89612578125000000000000),(Int.ofNat 1523562469228396249349949)],#[(Int.ofNat 192026953125000000000000),(Int.ofNat 89612578125000000000000),(Int.negSucc 217630546874999999999999),(Int.ofNat 38405390625000000000000),(Int.ofNat 1249196702510748893913459)],#[(Int.negSucc 192026953124999999999999),(Int.negSucc 140819765624999999999999),(Int.ofNat 12801796875000000000000),(Int.negSucc 115216171874999999999999),(Int.negSucc 12801796874999999999999),(Int.ofNat 922205600763799340644020)],#[(Int.ofNat 64008984375000000000000),(Int.ofNat 12801796875000000000000),(Int.negSucc 140819765624999999999999),(Int.negSucc 12801796874999999999999),(Int.negSucc 115216171874999999999999),(Int.negSucc 38405390624999999999999),(Int.ofNat 784529363967762536812296)],#[(Int.negSucc 64008984374999999999999),(Int.negSucc 64008984374999999999999),(Int.negSucc 64008984374999999999999),(Int.negSucc 64008984374999999999999),(Int.negSucc 64008984374999999999999),(Int.negSucc 64008984374999999999999),(Int.negSucc 64008984374999999999999),(Int.ofNat 778347467775728669072970)]]
noncomputable def state00 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 13175026458289152058310821066024875000000000000000)],#[(Int.ofNat 0),(Int.ofNat 789799426760039062500000000000000000000000000000),(Int.ofNat 10190476648548508437066218030719875000000000000000)],#[(Int.ofNat 0),(Int.negSucc 988691480278461914062499999999999999999999999999),(Int.ofNat 450489845675214843750000000000000000000000000000),(Int.ofNat 5815187171887915423346390019707484375000000000000)],#[(Int.ofNat 0),(Int.ofNat 434101245352338867187500000000000000000000000000),(Int.negSucc 906748478664082031249999999999999999999999999999),(Int.ofNat 210626291349602050781250000000000000000000000000),(Int.ofNat 4815087054316624199407320272210765625000000000000)],#[(Int.ofNat 0),(Int.negSucc 632993298870761718749999999999999999999999999999),(Int.ofNat 111180264590390625000000000000000000000000000000),(Int.negSucc 508964371627236328124999999999999999999999999999),(Int.negSucc 12848662653134765624999999999999999999999999999),(Int.ofNat 3545032304508262970030902214490937500000000000000)],#[(Int.ofNat 0),(Int.ofNat 78403063944638671875000000000000000000000000000),(Int.negSucc 567438897579257812499999999999999999999999999999),(Int.negSucc 29237262976010742187499999999999999999999999999),(Int.negSucc 459798570658608398437499999999999999999999999999),(Int.negSucc 136877589896660156249999999999999999999999999999),(Int.ofNat 3043066028819713035362411477853375000000000000000)],#[(Int.ofNat 0),(Int.negSucc 277295117463061523437499999999999999999999999999),(Int.negSucc 228129316494433593749999999999999999999999999999),(Int.negSucc 269100817301623535156249999999999999999999999999),(Int.negSucc 236323616655871582031249999999999999999999999999),(Int.negSucc 260906517140185546874999999999999999999999999999),(Int.negSucc 244517916817309570312499999999999999999999999999),(Int.ofNat 3019055141124087602855645219966718750000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 34406223999630316951245992941264267591561335025654072971000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1729137721210245029374337782644040281093750000000000000000000000000000000),(Int.ofNat 19473858099512334565882089035779981464697560686928213981375000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3164027267393987271130979366928458260781249999999999999999999999999999999),(Int.ofNat 824960195673970605735821260460608472519531250000000000000000000000000000),(Int.ofNat 16284601995449272809376794436115405420081438491863391292625000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 505846474059186954248008495250915645625000000000000000000000000000000000),(Int.negSucc 1887572380934852665179728306089686953203124999999999999999999999999999999),(Int.ofNat 27162703060379030362461134982795125859375000000000000000000000000000000),(Int.ofNat 11921842667901832920605740201141419278674590306523839997500000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1940736020242929196004650079535333625312499999999999999999999999999999999),(Int.negSucc 79217329862303817902695261722823336054687499999999999999999999999999999),(Int.negSucc 1568432282166804120384259115972831567460937499999999999999999999999999999),(Int.negSucc 451521067938428893523086225285325393906249999999999999999999999999999999),(Int.ofNat 10320714671281731209861271472040141641882212552730741863000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 717444773091871120878320792142208989843749999999999999999999999999999999),(Int.negSucc 983394855398578241541211783906255144628906249999999999999999999999999999),(Int.negSucc 770634789553212545010898990495018220800781249999999999999999999999999999),(Int.negSucc 930204838937236817408633585553445913671874999999999999999999999999999999),(Int.negSucc 823824806014553969143477188847827451757812499999999999999999999999999999),(Int.ofNat 10221053721920534927710234546732094639302687392829210128750000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 50628513632339380355156387315964248291267271600552075098242906677416302961128479000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2569619445494641969338009077332942503056270983507554954604124531250000000000000000000000000000000),(Int.ofNat 41766944240573369441351525318366286641430335258901833432497142403453414945016689000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4995733145718778793116979241219247983047430268007751841751143124999999999999999999999999999999999),(Int.ofNat 192415407361421809495526344890859833783478882337774425427199375000000000000000000000000000000000),(Int.ofNat 31114146902297320533630264893439318648940119375479634851477263446158375214783420000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 47835248423501715186346304482212341021703899669119355819035312500000000000000000000000000000000),(Int.negSucc 4561992668905018510189439119993305504762105320001786632926650937499999999999999999999999999999999),(Int.negSucc 1104621730908628341157600051636667120424248405248607141367386249999999999999999999999999999999999),(Int.ofNat 26666387777542572708330008218405687367678022786546852175419623370517715314051416000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 2473948948647638538965316468368517821012863184169316242966053906249999999999999999999999999999999),(Int.negSucc 2184788630771798350346956387551222835489313218832006103749725781249999999999999999999999999999999),(Int.negSucc 2401658869178678491810726448164194074631975692834988708161971874999999999999999999999999999999999),(Int.negSucc 2257078710240758397501546407755546581870200710166333638553807812499999999999999999999999999999999),(Int.ofNat 26652935990522129005321651496623013150107681447352561980278918938419683303693870000000000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 61267849729543500525827187357864224637310315444203901625877872436578052025751037115253691241593206298861000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 656242867879182931445409938024589328109850538528423279296298863249081647853967369081875000000000000000000000000000000000),(Int.ofNat 45058872515478427718138771307476526922476241906029315162617206348357826889161032340604447223429823045580000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 6716512291941775433230587289238154056915368419886331057291488020926000048225882006427187499999999999999999999999999999999),(Int.negSucc 1618497404027863220594585600248906940018310994305785548508960333349228414698551700801249999999999999999999999999999999999),(Int.ofNat 39239333235872577943952845706413720388281394907962003774948478910538554670595217552871483363975562977784000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 3030134712031296250892588675606782364402758940678953888997594578838459200185957318672656249999999999999999999999999999999),(Int.negSucc 3893237675934909372634581138522403208146472527139994376314219529947538477251070770684374999999999999999999999999999999999),(Int.negSucc 3317835699999167291473252829911989312317330136165967384769802895874818959207661802676562499999999999999999999999999999999),(Int.ofNat 39041718433035163040739350137365525020746595336482577709877921843482809253160869804398761254737996112630000000000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 54519269429948825741473491424140479619121005055709235026513086597743931992002634124934400041298906456596717053080356272332461220000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1871557856450691873931730842368803691671115699182823254775476384402318504983697663876980100651348738578459023749999999999999999999999999999999999),(Int.ofNat 46594258167363788010573177315893631339599674823500044672738620342878886786717440066768606813459878966111847619871715375235594856000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4672106282140594024268954212496300051412718353149053162385100134417294167899159450043563898586502863765453503124999999999999999999999999999999999),(Int.negSucc 4417048419758797676215075367439392674522035838893016544405818659019024549614437363070760813768333714031442604687499999999999999999999999999999999),(Int.ofNat 47064791178132548279050725924565437508082438168361511743395588188905389937283762901319560084065351452796518822034541009636887170000000000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 41404785663333233468667011257194111594472561141773013696132721679633535390970546635207067001331068341069623616856555968420468215878303556479422839161120000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 4073235329819887875295424176406267025060830183514818574179045632430543342098267900909100947217986220023216912236738964179660572520843749999999999999999999999999999999999),(Int.ofNat 41524379670966220991283591393788967824595422646785204697182143128047905860309334440669461511400845578714331446401116049211146754492835317376815875223400000000000000000000)]]
noncomputable def state06 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 31231467549559448925343340951540169199024305661113136939286093267271964996810815366315103409007407341733664360367678591336827861287524019571682741046653998872500178722866926400000000000000000000)]]
noncomputable def state07 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 7 table07

noncomputable def table08 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state08 : Bareiss.ZMat (Fin 8) := Bareiss.Finite31.trailingTable 8 8 table08

theorem covered : ∀ i : X, ∃ k : Fin 8, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base07")
theorem baseRow07 : ∀ k : Fin 8,
    Bareiss.lift state00 1 denominator (position (rep ⟨7,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 10 1 (rep ⟨7,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 10 1 i k := by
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
theorem good : Good 10 10 1 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_10_1
