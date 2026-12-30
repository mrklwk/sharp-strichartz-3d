module

public import Strichartz.Finite38CertificateSupport
import all Strichartz.Finite38CertificateSupport

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite38.Row10A011B004
open Finset Free.Stability.Hermite Finite30 Strichartz.Bareiss.Finite31
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev X := Col 11 4
abbrev Y := Points 11 4
def tableA : IntegerTable := integerTable31% "0:1;1:11;2:55;3:165;4:330;5:462;6:462;7:330;8:165;9:55;10:11;11:1;12:1;13:9;14:35;15:75;16:90;17:42;18:-42;19:-90;20:-75;21:-35;22:-9;23:-1;24:1;25:7;26:19;27:21;28:-6;29:-42;30:-42;31:-6;32:21;33:19;34:7;35:1;36:1;37:5;38:7;39:-5;40:-22;41:-14;42:14;43:22;44:5;45:-7;46:-5;47:-1;48:1;49:3;50:-1;51:-11;52:-6;53:14;54:14;55:-6;56:-11;57:-1;58:3;59:1;60:1;61:1;62:-5;63:-5;64:10;65:10;66:-10;67:-10;68:5;69:5;70:-1;71:-1;72:1;73:-1;74:-5;75:5;76:10;77:-10;78:-10;79:10;80:5;81:-5;82:-1;83:1;84:1;85:-3;86:-1;87:11;88:-6;89:-14;90:14;91:6;92:-11;93:1;94:3;95:-1;96:1;97:-5;98:7;99:5;100:-22;101:14;102:14;103:-22;104:5;105:7;106:-5;107:1;108:1;109:-7;110:19;111:-21;112:-6;113:42;114:-42;115:6;116:21;117:-19;118:7;119:-1;120:1;121:-9;122:35;123:-75;124:90;125:-42;126:-42;127:90;128:-75;129:35;130:-9;131:1;132:1;133:-11;134:55;135:-165;136:330;137:-462;138:462;139:-330;140:165;141:-55;142:11;143:-1"
def tableB : IntegerTable := integerTable31% "0:1;1:4;2:6;3:4;4:1;5:1;6:2;8:-2;9:-1;10:1;12:-2;14:1;15:1;16:-2;18:2;19:-1;20:1;21:-4;22:6;23:-4;24:1"
def kan (i r : ℕ) : ℤ := tableA.get (i*12+r)
def kbn (i r : ℕ) : ℤ := tableB.get (i*5+r)
theorem ha0 : ∀ r : Fin 12,kan 0 r=(Nat.fast_choose 11 r:ℤ) := by decide +kernel
theorem hb0 : ∀ r : Fin 5,kbn 0 r=(Nat.fast_choose 4 r:ℤ) := by decide +kernel
theorem haRec : ∀ k : Fin 11,∀ r : Fin 12,
    ((11-k:ℕ):ℤ)*kan (k+1) r=((11:ℤ)-2*r)*kan k r-k*kan (k-1) r := by decide +kernel
theorem hbRec : ∀ k : Fin 4,∀ r : Fin 5,
    ((4-k:ℕ):ℤ)*kbn (k+1) r=((4:ℤ)-2*r)*kbn k r-k*kbn (k-1) r := by decide +kernel
theorem ka_eq : ∀ i : Fin 12,∀ r : Fin 12,kan i r=Medium.kZ 11 i r :=
  kZ_table 11 12 kan ha0 haRec
theorem kb_eq : ∀ i : Fin 5,∀ r : Fin 5,kbn i r=Medium.kZ 4 i r :=
  kZ_table 4 5 kbn hb0 hbRec
def feature (i j r : ℕ) : ℤ := kan i r*kbn j r
theorem feature_eq (i : Y) (r : X) : feature i.1 i.2 r=f 11 4 i r := by
  unfold feature f
  rw [ka_eq i.1 ⟨r.val,by omega⟩,kb_eq i.2 ⟨r.val,by omega⟩]
def full (i j : ℕ) : ℕ := delta (fastCost (row 10) 11 4 i j)
theorem weights_positive : tests 11 4 (fastCost (row 10) 11 4)=true := by decide +kernel
def coefficients : IntegerTable := integerTable31% "2:389641974580715408505;3:321185364497186032971;4:296523418518900506209;7:494675538617630643411;8:385845054549730810442;9:357058716634464358872;10:444513424222924733454;11:529668815129968788236;12:489876778000107679485;13:443015397430068721170;14:414821936890927684545;15:384718142305648723956;16:429795663330300507268;17:466372318837798208813;18:443735103604072263610;19:461073250292581238525;20:384087537132734278736;21:440246200399764788897;22:469352649212675182238;23:465244380578911190523;24:461936108243972111890;25:405361741068725741772;26:441244479093257341653;27:440670379318580648016;28:448643759002731975510;29:442937700836825183398;30:442937700836825183398;31:448643759002731975510;32:440670379318580648016;33:441244479093257341653;34:405361741068725741772;35:461936108243972111890;36:465244380578911190523;37:469352649212675182238;38:440246200399764788897;39:384087537132734278736;40:461073250292581238525;41:443735103604072263610;42:466372318837798208813;43:429795663330300507268;44:384718142305648723956;45:414821936890927684545;46:443015397430068721170;47:489876778000107679485;48:529668815129968788236;49:444513424222924733454;50:357058716634464358872;51:385845054549730810442;52:494675538617630643411;55:296523418518900506209;56:321185364497186032971;57:389641974580715408505"
def vector : IntegerTable := integerTable31% "0:1660921491;1:1649517534;2:1422055857;3:1281453488;4:1268654387"
def forward : IntegerTable := integerTable31% "0:1807933375587;1:-803585291511;2:263890724931;3:-30404760927;4:-28742771565;5:858290223915;6:-275044680927;7:16295906331;8:50008734249;9:-29347131333;10:309991946811;11:-21454953207;12:-59989127397;13:40000648833;14:2334778923;15:40838151891;16:58881028225;17:-46158257021;18:261607785;19:26115590051;20:-51073083037;21:47361929753;22:-3106893117;23:-28816234127;24:22106403091;25:-47345209973;26:5087947569;27:28568023931;28:-27139192327;29:-9283210725;30:-9283210725;31:-27139192327;32:28568023931;33:5087947569;34:-47345209973;35:22106403091;36:-28816234127;37:-3106893117;38:47361929753;39:-51073083037;40:26115590051;41:261607785;42:-46158257021;43:58881028225;44:40838151891;45:2334778923;46:40000648833;47:-59989127397;48:-21454953207;49:309991946811;50:-29347131333;51:50008734249;52:16295906331;53:-275044680927;54:858290223915;55:-28742771565;56:-30404760927;57:263890724931;58:-803585291511;59:1807933375587"
def backward : IntegerTable := integerTable31% "0:21657075412552866678445378223686650;1:21283390561398027307654580104046310;2:13829926329448637497471811079797466;3:9222667905410645340282561789447478;4:8803266955885126578665847205822266"
def c (i : Y) : ℕ := (coefficients.get (i.1.val*5+i.2.val)).toNat
def scale : ℕ := 32768000000000000000000000000000000
def iv (r : X) : ℤ := vector.get r.val
def iy (i : Y) : ℤ := forward.get (i.1.val*5+i.2.val)
def T (r : X) : ℤ := backward.get r.val
def gap : ℤ := (mass-529668815129968788236)*2^(11+4)
theorem bound : ∀ i,c i≤529668815129968788236 := by decide +kernel
theorem small : 529668815129968788236<mass := by decide +kernel
theorem split : ∀ i : Y,full i.1 i.2=c i+
    (if i=first 11 4 then 9060186821052250097398 else 0)+(if i=last 11 4 then 9060186821052250097398 else 0) := by decide +kernel
run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "forward products")
theorem forward_row00 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 0 j r*vector.get r)=iy (⟨0,by decide⟩,j) := by decide +kernel
theorem forward_row01 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 1 j r*vector.get r)=iy (⟨1,by decide⟩,j) := by decide +kernel
theorem forward_row02 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 2 j r*vector.get r)=iy (⟨2,by decide⟩,j) := by decide +kernel
theorem forward_row03 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 3 j r*vector.get r)=iy (⟨3,by decide⟩,j) := by decide +kernel
theorem forward_row04 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 4 j r*vector.get r)=iy (⟨4,by decide⟩,j) := by decide +kernel
theorem forward_row05 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 5 j r*vector.get r)=iy (⟨5,by decide⟩,j) := by decide +kernel
theorem forward_row06 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 6 j r*vector.get r)=iy (⟨6,by decide⟩,j) := by decide +kernel
theorem forward_row07 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 7 j r*vector.get r)=iy (⟨7,by decide⟩,j) := by decide +kernel
theorem forward_row08 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 8 j r*vector.get r)=iy (⟨8,by decide⟩,j) := by decide +kernel
theorem forward_row09 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 9 j r*vector.get r)=iy (⟨9,by decide⟩,j) := by decide +kernel
theorem forward_row10 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 10 j r*vector.get r)=iy (⟨10,by decide⟩,j) := by decide +kernel
theorem forward_row11 : ∀ j : Fin 5,
    Medium.total 5 (fun r => feature 11 j r*vector.get r)=iy (⟨11,by decide⟩,j) := by decide +kernel
theorem forward_total : ∀ i : Y,
    Medium.total 5 (fun r => feature i.1 i.2 r*vector.get r)=iy i := by
  rintro ⟨i,j⟩
  fin_cases i
  · exact forward_row00 j
  · exact forward_row01 j
  · exact forward_row02 j
  · exact forward_row03 j
  · exact forward_row04 j
  · exact forward_row05 j
  · exact forward_row06 j
  · exact forward_row07 j
  · exact forward_row08 j
  · exact forward_row09 j
  · exact forward_row10 j
  · exact forward_row11 j
theorem forward_integer : ∀ i,(∑ r : X,f 11 4 i r*iv r)=iy i := by
  intro i
  simp_rw [←feature_eq]
  exact (sum_fin 5 (fun r => feature i.1 i.2 r*vector.get r)).trans (forward_total i)
def rev (i j r : ℕ) : ℤ := kan r i*kbn r j
theorem rev_eq (i : Y) (r : X) : rev i.1 i.2 r=Resolvent34.reverse 11 4 i r := by
  unfold rev Resolvent34.reverse
  rw [ka_eq ⟨r.val,by omega⟩ i.1,kb_eq ⟨r.val,by omega⟩ i.2]
run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "backward products")
theorem backward_row00 :
    Medium.total 12 (fun i => Medium.total 5 (fun j =>
      ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j 0*forward.get (i*5+j)))=T ⟨0,by decide⟩ := by decide +kernel
theorem backward_row01 :
    Medium.total 12 (fun i => Medium.total 5 (fun j =>
      ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j 1*forward.get (i*5+j)))=T ⟨1,by decide⟩ := by decide +kernel
theorem backward_row02 :
    Medium.total 12 (fun i => Medium.total 5 (fun j =>
      ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j 2*forward.get (i*5+j)))=T ⟨2,by decide⟩ := by decide +kernel
theorem backward_row03 :
    Medium.total 12 (fun i => Medium.total 5 (fun j =>
      ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j 3*forward.get (i*5+j)))=T ⟨3,by decide⟩ := by decide +kernel
theorem backward_row04 :
    Medium.total 12 (fun i => Medium.total 5 (fun j =>
      ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j 4*forward.get (i*5+j)))=T ⟨4,by decide⟩ := by decide +kernel
theorem backward_total : ∀ r : X,
    Medium.total 12 (fun i => Medium.total 5 (fun j =>
      ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j r*forward.get (i*5+j)))=T r := by
  intro r
  fin_cases r
  · exact backward_row00
  · exact backward_row01
  · exact backward_row02
  · exact backward_row03
  · exact backward_row04
theorem backward_integer : ∀ r,(∑ i : Y,(c i:ℤ)*Resolvent34.reverse 11 4 i r*iy i)=T r := by
  intro r
  simp_rw [←rev_eq]
  exact (sum_box 11 4 (fun i j =>
    ((coefficients.get (i*5+j)).toNat:ℤ)*rev i j r*forward.get (i*5+j))).trans (backward_total r)
theorem scalar : (2*9060186821052250097398:ℤ)*(∑ r : X,(d 11 4 r:ℤ)*
    (gap*scale*iv r+gap*Resolvent34.residual 11 4 mass scale iv T r*iv r+
      Resolvent34.residual 11 4 mass scale iv T r^2))≤gap*scale^2 := by
  simp only [d,Nat.choose_eq_fast_choose]
  decide +kernel
theorem rect : (row 10).Rect 11 4 := by
  apply rect_of_contra (row 10) (Free.Stability.Hermite.checked 10 (by decide)) 11 4 weights_positive
  exact Resolvent34.certificate 11 4 mass 529668815129968788236 9060186821052250097398 scale full c iv T iy
    (by decide +kernel) bound small split forward_integer backward_integer scalar
#print axioms rect
end Strichartz.Med.Finite38.Row10A011B004
