module

public import Strichartz.Finite30Trace
import all Strichartz.Finite30Trace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 10, bidegree (3,3). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_10_3_3
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 3 3
def ordering : List Index := [(0, 0), (0, 2), (0, 3), (1, 2), (2, 0)]
def rep (k : Fin 5) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 5, ordering.getD k.val (0,0) ∈ reps 3 3 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def denominator : ℕ := 786802500000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 86 2212462258861504353957270070010538516010593763826059339257013361619712522373288973225154721456062943424859654086111282124696282560117279434501865482472995006041796016824574549291173804718815367377116062011636626687730853355326688181757172611920457405674742510677160989275053809762590047141708442099675042495072943034553927688080278880345628821850180318049307348553885251413291275136221382 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 164 3018473315725440536334734957381586969178779951519206971983609660482482790198442230136767146944817275732391201342246890433006540829459128034013215764985646657737138510998349920304135751453222503237171059469051919933721616447817496460816912921951830252441349011540234642803167018967720138664977546575094999554643774548622928053008277086730529792292951930241879976816772006297646126470430059480403577884113464931185089978065665257227814308056542451523882950052534886924690441978028476896032596596 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 244 806540222325850328344352426151845352107713476835551339332469272858044559014060089935003558146796536980620143010552203650828204584952799009748189112616703211790739060373284035782477453579061086051749325051164561109704065052675930573008054566832463097050110939432135960660243023599585376007062758020410166041082729062873470643817267982996422630735928689654725977416771572191321129847120314739058250965700714382334982738025216071199197870392 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 319 989953385147025413576679922603750205769500713443173157256090136520658145072386788170339600439575308999787247551930617411952152064284794775231621075129125876100612522137790137165249505611101468777771367602442379036045958972276611818917372595617785959904054181366851117238762619713870568904 (loc i) (loc k)

def state04 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 4 390 1382704795513272076962885349371396654061955828234123522120673406823445082775496536612391669433560549803528747863708488 (loc i) (loc k)

def state05 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 5 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 10).matrix (row 10) 3 3 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 10).matrix (row 10) 3 3 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 10).matrix (row 10) 3 3 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow03 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨3,by decide⟩) k =
      (data 10).matrix (row 10) 3 3 (rep ⟨3,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow04 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨4,by decide⟩) k =
      (data 10).matrix (row 10) 3 3 (rep ⟨4,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 10).matrix (row 10) 3 3 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k
  · exact baseRow03 k
  · exact baseRow04 k

theorem matrix_eq : (data 10).matrix (row 10) 3 3 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem step00 : Bareiss.FiniteNext.Step state00 state01 (rep ⟨0,by decide⟩) 1 := by decide +kernel

theorem pivot00 : state00 (rep ⟨0,by decide⟩) (rep ⟨0,by decide⟩) = 304662514656730833985635 := by decide +kernel

theorem step01 : Bareiss.FiniteNext.Step state01 state02 (rep ⟨1,by decide⟩) 304662514656730833985635 := by decide +kernel

theorem pivot01 : state01 (rep ⟨1,by decide⟩) (rep ⟨1,by decide⟩) = 721911142703453369870380214094273092953692836154 := by decide +kernel

theorem step02 : Bareiss.FiniteNext.Step state02 state03 (rep ⟨2,by decide⟩) 721911142703453369870380214094273092953692836154 := by decide +kernel

theorem pivot02 : state02 (rep ⟨2,by decide⟩) (rep ⟨2,by decide⟩) = 14025874444263582619943516384831375447186108838361727209488881950877998236 := by decide +kernel

theorem step03 : Bareiss.FiniteNext.Step state03 state04 (rep ⟨3,by decide⟩) 14025874444263582619943516384831375447186108838361727209488881950877998236 := by decide +kernel

theorem pivot03 : state03 (rep ⟨3,by decide⟩) (rep ⟨3,by decide⟩) = 22345088126871116456593479772342990549543603555681262060866820126834103197099715207209930952420 := by decide +kernel

theorem step04 : Bareiss.FiniteNext.Step state04 state05 (rep ⟨4,by decide⟩) 22345088126871116456593479772342990549543603555681262060866820126834103197099715207209930952420 := by decide +kernel

theorem pivot04 : state04 (rep ⟨4,by decide⟩) (rep ⟨4,by decide⟩) = 691352397756636038481442674685698327030977914117061761060336703411722541387748268306195834716780274901764373931854244 := by decide +kernel

theorem run05 : Bareiss.run state05 691352397756636038481442674685698327030977914117061761060336703411722541387748268306195834716780274901764373931854244 [] = true := Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

theorem run04 : Bareiss.run state04 22345088126871116456593479772342990549543603555681262060866820126834103197099715207209930952420 [rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step04
  simpa only [pivot04] using run05

theorem run03 : Bareiss.run state03 14025874444263582619943516384831375447186108838361727209488881950877998236 [rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step03
  simpa only [pivot03] using run04

theorem run02 : Bareiss.run state02 721911142703453369870380214094273092953692836154 [rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step02
  simpa only [pivot02] using run03

theorem run01 : Bareiss.run state01 304662514656730833985635 [rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step01
  simpa only [pivot01] using run02

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  simpa only [pivot00] using run01

theorem pivot_order : pivots 3 3 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] := by decide +kernel

theorem checked : cachedAt 10 3 3 = true := by
  have hc : Bareiss.common ((data 10).matrix (row 10) 3 3) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 10).matrix (row 10) 3 3) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 10 3 3 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_10_3_3
