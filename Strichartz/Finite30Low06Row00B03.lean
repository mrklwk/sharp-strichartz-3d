module

public import Strichartz.Finite30Trace
import all Strichartz.Finite30Trace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 0, bidegree (3,3). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_0_3_3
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
def denominator : ℕ := 9312322610461500000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 105 394937042526331040376264696215311886270937949940524016610376088151957998109728382843671766573567613538776387944424492399991281618789859903668968481392187838604184990407173308744567505200162338249701080344255944339027654497168924956270272762954703034103692181479196537650457500382992650356535867401270483279347197049111612335950007616760101306849775856387495132580048035002530083531244515553654113359989415449412571454123721896396111742055905145207386973063124796511725518676 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 196 20061678319932494959467892171241469809017471773442309836005031864102087433581541048765471984528682048607710289085445776070246511901597419029975293306925259565402793060930255451027157815170078734317827214189938030945111586550456530256907989447733157848020311866601647161858889044649117506218099998011946000186541567483441344506955832901084990863188644278504231155341675625734085781249311006390911617971833960785318130942520106654454928565186422700680270296921103967341392472262490513576238042009611015308606223099055517979198486367706986597425903741480621540721889539481950826396469905253456 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 298 3815950392899564570937537455809264370154714741619321060007973642003539526459122706130061862155218986101043543226691907300089996918294073882979444080584537152559342247556146915762692771489544878561018143934540828083235075882967989611287161911752554226201993268983826651170927206243164456316081603971022103339706490759440969044268325930476543536259440102587258509546952068299227424511439507818986053335882595583597682735983789261286464781827414974230952317278575749784960258793887087021052156997046060513094143623018577072030812918163598476 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 400 14546632514607373049323929408507672384217259135271314873882598401780587928821074261817152552710219432028954680998453307151503149831273336332838417722032689023575704487505212789110417233644611599340583120234452345862941871784987757075671553343166859274605778058485329694931762286142022742725505059992332112039605528299019633297721592324896638541499205893808261416 (loc i) (loc k)

def state04 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 4 499 1233663583799366497178447512573096087926058542700768894091047528648169088093258094966086254188927681661536904810383370793558609835127492540074737060960 (loc i) (loc k)

def state05 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 5 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 0).matrix (row 0) 3 3 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 0).matrix (row 0) 3 3 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 0).matrix (row 0) 3 3 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow03 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨3,by decide⟩) k =
      (data 0).matrix (row 0) 3 3 (rep ⟨3,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow04 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨4,by decide⟩) k =
      (data 0).matrix (row 0) 3 3 (rep ⟨4,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 0).matrix (row 0) 3 3 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k
  · exact baseRow03 k
  · exact baseRow04 k

theorem matrix_eq : (data 0).matrix (row 0) 3 3 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem step00 : Bareiss.FiniteNext.Step state00 state01 (rep ⟨0,by decide⟩) 1 := by decide +kernel

theorem pivot00 : state00 (rep ⟨0,by decide⟩) (rep ⟨0,by decide⟩) = 1595955095035694186119282602 := by decide +kernel

theorem step01 : Bareiss.FiniteNext.Step state01 state02 (rep ⟨1,by decide⟩) 1595955095035694186119282602 := by decide +kernel

theorem pivot01 : state01 (rep ⟨1,by decide⟩) (rep ⟨1,by decide⟩) = 9647724993329781125546066412224136252518559848281781269032 := by decide +kernel

theorem step02 : Bareiss.FiniteNext.Step state02 state03 (rep ⟨2,by decide⟩) 9647724993329781125546066412224136252518559848281781269032 := by decide +kernel

theorem pivot02 : state02 (rep ⟨2,by decide⟩) (rep ⟨2,by decide⟩) = 188921624329194084093894606913053689757828447875243110300484696777192654499869255642723910 := by decide +kernel

theorem step03 : Bareiss.FiniteNext.Step state03 state04 (rep ⟨3,by decide⟩) 188921624329194084093894606913053689757828447875243110300484696777192654499869255642723910 := by decide +kernel

theorem pivot03 : state03 (rep ⟨3,by decide⟩) (rep ⟨3,by decide⟩) = 106834735627021835317435752617970885761796183494169780336069165493223240622179625427815300211958748487335334452880901268 := by decide +kernel

theorem step04 : Bareiss.FiniteNext.Step state04 state05 (rep ⟨4,by decide⟩) 106834735627021835317435752617970885761796183494169780336069165493223240622179625427815300211958748487335334452880901268 := by decide +kernel

theorem pivot04 : state04 (rep ⟨4,by decide⟩) (rep ⟨4,by decide⟩) = 616831791899683248589223756286548043963029271350384447045523764324084544046629047483043127094463840830768452405191685396779304917563746270037368530480 := by decide +kernel

theorem run05 : Bareiss.run state05 616831791899683248589223756286548043963029271350384447045523764324084544046629047483043127094463840830768452405191685396779304917563746270037368530480 [] = true := Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

theorem run04 : Bareiss.run state04 106834735627021835317435752617970885761796183494169780336069165493223240622179625427815300211958748487335334452880901268 [rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step04
  simpa only [pivot04] using run05

theorem run03 : Bareiss.run state03 188921624329194084093894606913053689757828447875243110300484696777192654499869255642723910 [rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step03
  simpa only [pivot03] using run04

theorem run02 : Bareiss.run state02 9647724993329781125546066412224136252518559848281781269032 [rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step02
  simpa only [pivot02] using run03

theorem run01 : Bareiss.run state01 1595955095035694186119282602 [rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step01
  simpa only [pivot01] using run02

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  simpa only [pivot00] using run01

theorem pivot_order : pivots 3 3 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] := by decide +kernel

theorem checked : cachedAt 0 3 3 = true := by
  have hc : Bareiss.common ((data 0).matrix (row 0) 3 3) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 0).matrix (row 0) 3 3) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 0 3 3 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_0_3_3
