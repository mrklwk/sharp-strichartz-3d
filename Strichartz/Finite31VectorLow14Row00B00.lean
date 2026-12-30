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

namespace Strichartz.Free.Stability.Hermite.Finite31.VectorLow_0_14_0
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
def denominator : ℤ := 2022060500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 805160888962784640000000000000000)],#[(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 3486644002275011897894823030474811)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 1174808835722170918009117638580174)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 369093677428931090286474717843975)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 237966018665161922358284953377362)],#[(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.negSucc 43037055442631249999999999999999),(Int.ofNat 70692958681553125096307735457533)],#[(Int.negSucc 21518527721315624999999999999999),(Int.negSucc 21518527721315624999999999999999),(Int.negSucc 21518527721315624999999999999999),(Int.negSucc 21518527721315624999999999999999),(Int.negSucc 21518527721315624999999999999999),(Int.negSucc 21518527721315624999999999999999),(Int.ofNat 29737013549435800514214014448000)]]
noncomputable def state00 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 2805457196227337774360207629453771335651567937703040000000000000000)],#[(Int.ofNat 0),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.ofNat 944057938390225043503725893812991299412574935727360000000000000000)],#[(Int.ofNat 0),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.ofNat 295327605288049320797695780078512914538313046544000000000000000000)],#[(Int.ofNat 0),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.ofNat 189748742990204259584695045701222216872296257319680000000000000000)],#[(Int.ofNat 0),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.negSucc 36503941959701742335403692160562499999999999999999999999999999999),(Int.ofNat 55067017314276602098612298512417464981000144693120000000000000000)],#[(Int.ofNat 0),(Int.negSucc 18251970979850871167701846080281249999999999999999999999999999999),(Int.negSucc 18251970979850871167701846080281249999999999999999999999999999999),(Int.negSucc 18251970979850871167701846080281249999999999999999999999999999999),(Int.negSucc 18251970979850871167701846080281249999999999999999999999999999999),(Int.negSucc 18251970979850871167701846080281249999999999999999999999999999999),(Int.ofNat 23480033229269071901419101027045239607272478720000000000000000000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3287767246797005937459010220100716162704546559339977411692525912481915646908443528960000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 128847272467183501109699626186616018030760953862504645232823841187499999999999999999999999999999999),(Int.ofNat 1027367857853787693766053817116501880863737039200851847077633524892384064262603184000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 128847272467183501109699626186616018030760953862504645232823841187499999999999999999999999999999999),(Int.negSucc 128847272467183501109699626186616018030760953862504645232823841187499999999999999999999999999999999),(Int.ofNat 659494823950528747418561373534350149422350301981651838823248536155767594464614580480000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 128847272467183501109699626186616018030760953862504645232823841187499999999999999999999999999999999),(Int.negSucc 128847272467183501109699626186616018030760953862504645232823841187499999999999999999999999999999999),(Int.negSucc 128847272467183501109699626186616018030760953862504645232823841187499999999999999999999999999999999),(Int.ofNat 190217414084546319923947157468576311149693956363979285794826734605969718255485000320000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 64423636233591750554849813093308009015380476931252322616411920593749999999999999999999999999999999),(Int.negSucc 64423636233591750554849813093308009015380476931252322616411920593749999999999999999999999999999999),(Int.negSucc 64423636233591750554849813093308009015380476931252322616411920593749999999999999999999999999999999),(Int.negSucc 64423636233591750554849813093308009015380476931252322616411920593749999999999999999999999999999999),(Int.ofNat 81398754763769827963225285772396538605710090938437831074512278547009574493521920000000000000000000)]]
noncomputable def state02 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 1198073803571617659334851333519380457393989233969078066887122779692529101208906487254682461769011784368850931674016000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 156916121361951169014094962694712204476954591672812113272095705648305394127063778045025454362116624999999999999999999999999999999999),(Int.ofNat 766956581938923014916052302986829055078615670634147883255595279688403745556498383400815914535912573545251805855403520000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 156916121361951169014094962694712204476954591672812113272095705648305394127063778045025454362116624999999999999999999999999999999999),(Int.negSucc 156916121361951169014094962694712204476954591672812113272095705648305394127063778045025454362116624999999999999999999999999999999999),(Int.ofNat 217001694053303092416795746528589256766283087325622541190721858861555290161291526799708475674975635326505398735655680000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 78458060680975584507047481347356102238477295836406056636047852824152697063531889022512727181058312499999999999999999999999999999999),(Int.negSucc 78458060680975584507047481347356102238477295836406056636047852824152697063531889022512727181058312499999999999999999999999999999999),(Int.negSucc 78458060680975584507047481347356102238477295836406056636047852824152697063531889022512727181058312499999999999999999999999999999999),(Int.ofNat 93913304145623471949240226968002883187233809435520223717899417418592589815694370531913537871021259083829546414080000000000000000000)]]
noncomputable def state03 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 271992465715376963235186108861279543097449142424287618643052779581221701796916887755031831757929723455739942469260455489461666726206359159618025792000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 64669956096263954196933324716880431266421808875134213047647790611422584810780726767718395673707330958817205409636633513137503584374999999999999999999999999999999999),(Int.ofNat 71586994505751418817664429828634514621417883730138638477698153156104248355146534311544679742082514259582762893337020942625583635422712635367562528000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 32334978048131977098466662358440215633210904437567106523823895305711292405390363383859197836853665479408602704818316756568751792187499999999999999999999999999999999),(Int.negSucc 32334978048131977098466662358440215633210904437567106523823895305711292405390363383859197836853665479408602704818316756568751792187499999999999999999999999999999999),(Int.ofNat 32350040083136244285648872701769755647756490153916191520262070295371759037107492081135650380068011487068354607005811630462091467686974250183168000000000000000000000)]]
noncomputable def state04 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 12761250502015365661162429161217335351029518480349001795415712786708124462782710548106402353925907441959554759780935309403302169786570448615987076875152178232170904576615314691136000000000000000000)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 9086228232733095384310383397749857448744776089736588401154753977904869682429512367364937554097235040413328126805707408020081593371086902697572768774861518490959374999999999999999999999999999999999),(Int.ofNat 6471568228698733948299394459634755148860094225303366885543721761448368878820288856523491844646888527413136320158738610037063100428367671294709056210403571047274565268724642816000000000000000000000)]]
noncomputable def state05 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 5 table05

noncomputable def table06 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 94707807161745328983887201835303576801481859146701095526690900374268227324712498501590082029201392762405325961672652648287600543650437625891182083489676787807279687709083487943188054310359388373761532928000000000000000000000)]]
noncomputable def state06 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 6 table06

noncomputable def table07 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state07 : Bareiss.ZMat (Fin 7) := Bareiss.Finite31.trailingTable 7 7 table07

theorem covered : ∀ i : X, ∃ k : Fin 7, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base05")
theorem baseRow05 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨5,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨5,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base06")
theorem baseRow06 : ∀ k : Fin 7,
    Bareiss.lift state00 1 denominator (position (rep ⟨6,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 14 0 (rep ⟨6,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 14 0 i k := by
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
theorem good : Good 0 14 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite31.VectorLow_0_14_0
