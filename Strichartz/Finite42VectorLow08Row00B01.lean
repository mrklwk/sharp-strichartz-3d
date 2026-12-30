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

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_7_1
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 7 1
def ordering : List Index := [(0, 0), (2, 0), (2, 1), (3, 0), (3, 1)]
def rep (k : Fin 5) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 5, ordering.getD k.val (0,0) ∈ reps 7 1 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 5 := ⟨loc i, by
  have h : ∀ i : X, loc i < 5 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 14154423500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 6872675554883878645552960)],#[(Int.negSucc 47018022471193596412918873),(Int.ofNat 496995852513441815552755618)],#[(Int.negSucc 89045625957477036126331905),(Int.ofNat 596702466696885156166069560),(Int.ofNat 1291982258681149307632760918)],#[(Int.ofNat 18439789284478839200408800),(Int.negSucc 123569007806049620166995516),(Int.negSucc 234024352164711089607465230),(Int.ofNat 166994837948466933816773978)],#[(Int.ofNat 61839648531907436100410416),(Int.negSucc 414391778857834492824315814),(Int.negSucc 784802855126298270868622540),(Int.ofNat 162521456081033567660196971),(Int.ofNat 657810917036067051058381657)]]
noncomputable def state00 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 1204996809346139056288933451552574356818224851101404)],#[(Int.ofNat 0),(Int.negSucc 85806785823560780035663977571837902194132351896243),(Int.ofNat 950251384422686529277368053811065936778425113624444)],#[(Int.ofNat 0),(Int.ofNat 17752727651808545024641857338361814250085729610880),(Int.ofNat 33609134990449812336111830904234216801723714039040),(Int.ofNat 807675511704242758430961508326746410739136031434880)],#[(Int.ofNat 0),(Int.ofNat 59597735582852720756226548445591420937951564529184),(Int.ofNat 112854814684489287807031368940430042929980770261536),(Int.negSucc 23352850002351032155002990700871572412988165976639),(Int.ofNat 696778878699683663504332785909478954846253844761664)]]
noncomputable def state01 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 165537725843067347606322031491036033967747117838375864909569079169949693097504)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 6114387998123455071302066346410026655516332124209814628446350980293202495928),(Int.ofNat 141565136820718457845595638467135244910245260445514489197678458892913159320472)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 20531098932295013942729219187488288271216372443554596950545354294547313780264),(Int.negSucc 4248437435649061068652754163792849014283318063580595266531957275692450930987),(Int.ofNat 121650502615705370533701109493161576082667012955200824538388716974904479503740)]]
noncomputable def state02 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 19416636530405914454899620188097682707952314925557145536861529996078453778333633468792036955739474778576)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 687812424029190537721082714977468424166915141003470463226305595644073613094085246198335475204219057135),(Int.ofNat 16362052890414543724886167410124624152871653820043337038587327960545217688147166624882595059165102663216)]]
noncomputable def state03 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1916318146321163604961315168876770542345187600588215848568788836902640402975523857340618807926144517782672093905822776525166434480)]]
noncomputable def state04 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state05 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 5 table05

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 7 1 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 7 1 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 7 1 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 7 1 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 7 1 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 7 1 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  obtain ⟨w,rfl⟩ := covered k
  fin_cases v
  · exact baseRow00 w
  · exact baseRow01 w
  · exact baseRow02 w
  · exact baseRow03 w
  · exact baseRow04 w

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

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 5),(⟨1,by decide⟩ : Fin 5),(⟨2,by decide⟩ : Fin 5),(⟨3,by decide⟩ : Fin 5),(⟨4,by decide⟩ : Fin 5)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 0 7 1 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_7_1
