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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_14_0
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 14 0
def ordering : List Index := [(0, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]
def rep (k : Fin 7) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 7, ordering.getD k.val (0,0) ∈ reps 14 0 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 7 := ⟨loc i, by
  have h : ∀ i : X, loc i < 7 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 112890625000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 1375422911949023437500000000)],#[(Int.negSucc 2402737250976562499999999),(Int.ofNat 552720104000288752019741172)],#[(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.ofNat 165957331348829666185644951)],#[(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.ofNat 63910945824097795960573260)],#[(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.ofNat 31753125718460981190958266)],#[(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.negSucc 2402737250976562499999999),(Int.ofNat 19498466181232343415388320)],#[(Int.negSucc 1201368625488281249999999),(Int.negSucc 1201368625488281249999999),(Int.negSucc 1201368625488281249999999),(Int.negSucc 1201368625488281249999999),(Int.negSucc 1201368625488281249999999),(Int.negSucc 1201368625488281249999999),(Int.ofNat 8981092188847255712982390)]]
noncomputable def state00 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 760218121790547002808568704768835120661718750000000000)],#[(Int.ofNat 0),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.ofNat 228255742796799022574518526398034239302539062500000000)],#[(Int.ofNat 0),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.ofNat 87898806064499639559944915232320303425781250000000000)],#[(Int.ofNat 0),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.ofNat 43668203492871799301595202756381977268359375000000000)],#[(Int.ofNat 0),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.negSucc 3310553012683805560546874999999999999999999999999999),(Int.ofNat 26812863987232914340343341899735427593750000000000000)],#[(Int.ofNat 0),(Int.negSucc 1655276506341902780273437499999999999999999999999999),(Int.negSucc 1655276506341902780273437499999999999999999999999999),(Int.negSucc 1655276506341902780273437499999999999999999999999999),(Int.negSucc 1655276506341902780273437499999999999999999999999999),(Int.negSucc 1655276506341902780273437499999999999999999999999999),(Int.ofNat 12351356684292613566502751143634249572265625000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 126152611540958369438290486939919594559461231612829310067558239919531250000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1837763594513970321428651853338043526052499773437499999999999999999999999999999),(Int.ofNat 48575100001832643802946148287249839620958947030109758258473661890625000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1837763594513970321428651853338043526052499773437499999999999999999999999999999),(Int.negSucc 1837763594513970321428651853338043526052499773437499999999999999999999999999999),(Int.ofNat 24128142400247134668996075487191147505920179069720404969353210079687500000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 1837763594513970321428651853338043526052499773437499999999999999999999999999999),(Int.negSucc 1837763594513970321428651853338043526052499773437499999999999999999999999999999),(Int.negSucc 1837763594513970321428651853338043526052499773437499999999999999999999999999999),(Int.ofNat 14811928143672565744267130263578899812466790788883055814996764875000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 918881797256985160714325926669021763026249886718749999999999999999999999999999),(Int.negSucc 918881797256985160714325926669021763026249886718749999999999999999999999999999),(Int.negSucc 918881797256985160714325926669021763026249886718749999999999999999999999999999),(Int.negSucc 918881797256985160714325926669021763026249886718749999999999999999999999999999),(Int.ofNat 6824799236828116948384741712816651829089064677655868169061084632812500000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 8056238295977482685584134213402265375943841314375464441598019111166399682966149054288145484375000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 309406004842598521106909044686501324160461979665313752682534899336065789062499999999999999999999999999999),(Int.ofNat 3999445308187060755638673598400997343286275869235274606263735140022082245876277020530042032812500000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 309406004842598521106909044686501324160461979665313752682534899336065789062499999999999999999999999999999),(Int.negSucc 309406004842598521106909044686501324160461979665313752682534899336065789062499999999999999999999999999999),(Int.ofNat 2453488004020355754996693530353015942239515289020913275655698794867827270880363417877896125000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 154703002421299260553454522343250662080230989832656876341267449668032894531249999999999999999999999999999),(Int.negSucc 154703002421299260553454522343250662080230989832656876341267449668032894531249999999999999999999999999999),(Int.negSucc 154703002421299260553454522343250662080230989832656876341267449668032894531249999999999999999999999999999),(Int.ofNat 1131414627666892865518598865408163473009874560133895886727343516380186766459377745321579554687500000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 254649919539884918215283636254611612946204931311056826816551295058316504336545363468661393748361147147521758864480093750000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 20517851746657000542359482836955516821077422265322227260613240882728126579114101198114265417987968749999999999999999999999999999999),(Int.ofNat 155923462071897870881683949617281384970918241877523820353488180351071294277114880633758710388422948331827650232617500000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 10258925873328500271179741418477758410538711132661113630306620441364063289557050599057132708993984374999999999999999999999999999999),(Int.negSucc 10258925873328500271179741418477758410538711132661113630306620441364063289557050599057132708993984374999999999999999999999999999999),(Int.ofNat 72063611858953506112429130989489765328728747496164589016016061569105214979821654251915860560807784035799596976770156250000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 4876334759152598035293494999162873601344142063397500748174895702708484768520671476422276700731295819764095581515580779449313474386384441255000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 350402466343025635476577992310128994198996381605042427669552964988289534412557253798165291267305129173496115818756673181093749999999999999999999999999999999),(Int.ofNat 2264797382007896253744620809250055573412685795838297487702599231805570661632502741109058040795181344586852860345100343451984801294043193049062500000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 42886831959878535704538402406901586672600039068004875577122374726135353949170937432022900533168248607463497439233475175183250737336273130472129306589438894179499450000000000000000000)]]
noncomputable def state06 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state07 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 7 table07

theorem covered : ∀ i : X, ∃ k : Fin 7, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 14 0 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 14 0 i k := by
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
theorem good : Good 10 14 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_14_0
