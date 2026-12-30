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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_5_2
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 5 2
def ordering : List Index := [(0, 0), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)]
def rep (k : Fin 6) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 6, ordering.getD k.val (0,0) ∈ reps 5 2 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 6 := ⟨loc i, by
  have h : ∀ i : X, loc i < 6 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 524535000000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 22971108124800000000000000)],#[(Int.negSucc 4020581047041007225145621),(Int.ofNat 243022810706365390305208164)],#[(Int.ofNat 11310302513081700709376994),(Int.negSucc 28581433731436289091220403),(Int.ofNat 35668729984214815111744362)],#[(Int.negSucc 3012034307875901498032919),(Int.negSucc 995938332633732833090360),(Int.ofNat 6258520609123101536736783),(Int.ofNat 7801256694055953017038156)],#[(Int.negSucc 12407061998142457995047093),(Int.ofNat 473016040847558001498078),(Int.negSucc 8563592596430198516943995),(Int.negSucc 309554722526391949441724),(Int.ofNat 7669808288968007599520486)],#[(Int.ofNat 11802034891278582733298934),(Int.ofNat 18270631531037528904181932),(Int.negSucc 14667981154669806762326318),(Int.negSucc 9014480658592312259906648),(Int.negSucc 2352641702665460911242020),(Int.ofNat 29363618739661336728890820)]]
noncomputable def state00 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 5566338189572897082364067626966724255466740894233116)],#[(Int.ofNat 0),(Int.negSucc 611073216686232361960627997800773635776517453379731),(Int.ofNat 691427310204272080515753063027707829564680383523964)],#[(Int.ofNat 0),(Int.negSucc 34987935175845632824793984618521470335793549876239),(Int.ofNat 177832172815313032458873185581309297678689702642480),(Int.ofNat 170131160356657629242469358578180675441370596273600)],#[(Int.ofNat 0),(Int.negSucc 39017895700120226719181734430792729687408897922467),(Int.negSucc 56387586971783750868738464728505694922425569844563),(Int.negSucc 44481311400044629636998695836523813932343762334479),(Int.ofNat 22248808076620663219272741882824190941364722155164)],#[(Int.ofNat 0),(Int.ofNat 467147690208234587621054715993028285753586607366948),(Int.negSucc 470424365966754954273538925397826112035701504324395),(Int.negSucc 171524475902162792756218352898878695484016667092719),(Int.ofNat 92385791669491984735131167866835170648519309997796),(Int.ofNat 535226833429206999975526628652629643009497394463644)]]
noncomputable def state01 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 151290383862694249061730523413798824029013912643872067061529943557257292230632)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 42161388972693411043289347268574722503108164882944190729535974281948838348336),(Int.ofNat 41172738136244319249261923659510284970923653574937989153983733312225454599216)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 14701736110331585078594837148779898891367375871586598310490927652275573874007),(Int.negSucc 10838100479141513962768128428370389095032040997763536501725467143132720124047),(Int.ofNat 5325036703494732248170103673484057788395395828511370643073114104083819206280)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 101565830398248949830174477916802542518438597941470019894456147604246229539731),(Int.negSucc 40852130531090935322245311484480088440061052924810657874428107564163880470455),(Int.ofNat 23180321876681423168841854989711741432250062408925267418639617031779131961340),(Int.ofNat 120195620669837278655206218782308960026514647632937269015742430730444791217664)]]
noncomputable def state02 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 799710058138849552355332937191552296997195854783409594387075753801206675701221588625047099891008929376)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 183218254510770311501849849116716810099534297438763351485075607447976897909446192581041270427142316927),(Int.ofNat 105901902151952673055389992672172121482142137766236234259303156975833917925917056373320416614121099456)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 341046117438315109942830045629236232005576852226804069215296032440080476434120418376919059180942008639),(Int.ofNat 361775675472694755686975724920939434567464051997838790262511620339275270075799280648085762733039637664),(Int.ofNat 1413644557207971302534019200215857706849690600167339092908069956076634785274526827769290740692858008964)]]
noncomputable def state03 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 337905729602588774191284669133449274448867189303908974245624808266040811427835917776539866896865667265803731535136215010288896)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1499300658306410373471948289352834732055267841466604463222400809022255707161634968684940996462160250451121652151149541460011392),(Int.ofNat 6703620487427354177857701310273775526002433614483248912948351804454748751497121051497666561485814400919725688374676019609549552)]]
noncomputable def state04 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 21619470217998099991112503505410839968196287685889973532901571382535561855166143136811948469581746592836541617024914782590202169477586447482058636928)]]
noncomputable def state05 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state06 : Bareiss.ZMat (Fin 6) := Bareiss.Finite31.trailingTable 6 6 table06

theorem covered : ∀ i : X, ∃ k : Fin 6, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 5 2 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 5 2 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 5 2 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 5 2 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 5 2 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 6,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 10).matrix (row 10) 5 2 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeCRows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 10).matrix (row 10) 5 2 i k := by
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

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 6),(⟨1,by decide⟩ : Fin 6),(⟨2,by decide⟩ : Fin 6),(⟨3,by decide⟩ : Fin 6),(⟨4,by decide⟩ : Fin 6),(⟨5,by decide⟩ : Fin 6)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  apply Bareiss.FiniteNext.run_cons_of_step step05
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 10 5 2 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_10_5_2
