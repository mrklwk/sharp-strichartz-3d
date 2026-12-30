module

public import Strichartz.CostBinary
import all Strichartz.CostBinary
public import Strichartz.CostBound
import all Strichartz.CostBound
public import Strichartz.SharpGaussSpectrumIntegral
import all Strichartz.SharpGaussSpectrumIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Cost
open Free.Gauss.Spectrum
structure Mode where
  i : ℕ
  n : ℕ
  l : ℕ
  v : ℕ

def Mode.extra (m : Mode) : Bag :=
  if m.i = 1 then [(1,857372769)] else if m.i = 3 then [(3,1714745538)] else []
def Mode.lin (m : Mode) := (m.i,m.v)
def Mode.valid (m : Mode) : Bool :=
  let x := radSum m.n m.l (m.n+1)
  decide (m.i < 100 ∧ 9*Q*x.a ≤ (m.v+count m.extra)*8*x.b)

namespace Data
def modes : List Mode := [
  ⟨0,0,2,4050000000⟩,
  ⟨1,1,1,4272627231⟩,
  ⟨2,0,3,2430000000⟩,
  ⟨3,2,0,3523254462⟩,
  ⟨4,1,2,3726000000⟩,
  ⟨5,0,4,1458000000⟩,
  ⟨6,2,1,4352400000⟩,
  ⟨7,1,3,2624400000⟩,
  ⟨8,0,5,874800000⟩,
  ⟨9,3,0,4435920000⟩,
  ⟨10,2,2,3440880000⟩,
  ⟨11,1,4,1807920000⟩,
  ⟨12,0,6,524880000⟩,
  ⟨13,3,1,3855600000⟩,
  ⟨14,2,3,2624400000⟩,
  ⟨15,1,5,1224720000⟩,
  ⟨16,0,7,314928000⟩,
  ⟨17,4,0,3917808000⟩,
  ⟨18,3,2,3199824000⟩,
  ⟨19,2,4,1947888000⟩,
  ⟨20,1,6,818812800⟩,
  ⟨21,0,8,188956800⟩,
  ⟨22,4,1,3499459200⟩,
  ⟨23,3,3,2563747200⟩,
  ⟨24,2,5,1415076480⟩,
  ⟨25,1,7,541676160⟩,
  ⟨26,0,9,113374080⟩,
  ⟨27,5,0,3547400832⟩,
  ⟨28,4,2,2997959040⟩,
  ⟨29,3,4,1997716608⟩,
  ⟨30,2,6,1010289024⟩,
  ⟨31,1,8,355238784⟩,
  ⟨32,0,10,68024448⟩,
  ⟨33,5,1,3227324084⟩,
  ⟨34,4,3,2484655949⟩,
  ⟨35,3,5,1521788084⟩,
  ⟨36,2,7,710981453⟩,
  ⟨37,1,9,231283124⟩,
  ⟨38,0,11,40814669⟩,
  ⟨39,6,0,3265551591⟩,
  ⟨40,5,2,2827596212⟩,
  ⟨41,4,4,2004323098⟩,
  ⟨42,3,6,1137603917⟩,
  ⟨43,2,8,494310989⟩,
  ⟨44,1,10,149653786⟩,
  ⟨45,0,12,24488802⟩,
  ⟨46,6,1,3010423865⟩,
  ⟨47,5,3,2402220396⟩,
  ⟨48,4,5,1580798592⟩,
  ⟨49,3,7,836952653⟩,
  ⟨50,2,9,340122240⟩,
  ⟨51,1,11,96322619⟩,
  ⟨52,0,13,14693281⟩,
  ⟨53,7,0,3041765748⟩,
  ⟨54,6,2,2682067314⟩,
  ⟨55,5,4,1988946773⟩,
  ⟨56,4,6,1223129964⟩,
  ⟨57,3,8,607382738⟩,
  ⟨58,2,10,231936158⟩,
  ⟨59,1,12,61711780⟩,
  ⟨60,0,14,8815969⟩,
  ⟨61,7,1,2832215064⟩,
  ⟨62,6,3,2322164373⟩,
  ⟨63,5,5,1611086324⟩,
  ⟨64,4,7,930917091⟩,
  ⟨65,3,9,435566890⟩,
  ⟨66,2,11,156924239⟩,
  ⟨67,1,13,39377993⟩,
  ⟨68,0,15,5289582⟩,
  ⟨69,8,0,2858490921⟩,
  ⟨70,8,1,2682380059⟩,
  ⟨71,9,0,2704809546⟩,
  ⟨72,9,1,2554094055⟩,
  ⟨73,10,0,2573525683⟩,
  ⟨74,10,1,2442634191⟩,
  ⟨75,11,0,2459677501⟩,
  ⟨76,11,1,2344612604⟩,
  ⟨77,12,0,2359717627⟩,
  ⟨78,12,1,2257526625⟩,
  ⟨79,13,0,2271033519⟩,
  ⟨80,13,1,2179481644⟩,
  ⟨81,14,0,2191652779⟩,
  ⟨82,14,1,2109013264⟩,
  ⟨83,15,0,2120054608⟩,
  ⟨84,15,1,2044969230⟩,
  ⟨85,16,0,2055044986⟩,
  ⟨86,16,1,1986428725⟩,
  ⟨87,17,0,1995671597⟩,
  ⟨88,17,1,1932645803⟩,
  ⟨89,18,0,1941164343⟩,
  ⟨90,18,1,1883008863⟩,
  ⟨91,19,0,1890892831⟩,
  ⟨92,19,1,1837011045⟩,
  ⟨93,20,0,1844335389⟩,
  ⟨94,20,1,1794228233⟩,
  ⟨95,21,0,1801056085⟩,
  ⟨96,21,1,1754302455⟩,
  ⟨97,22,0,1760687416⟩,
  ⟨98,22,1,1716929177⟩,
  ⟨99,23,0,1722917095⟩]
set_option maxHeartbeats 0 in
theorem modes_pass : modes.all Mode.valid = true := by decide +kernel
theorem mode_cost : modes.map Mode.lin = coeff := by decide +kernel
theorem mode_extra : modes.flatMap Mode.extra = [(1,857372769),(3,1714745538)] :=
  by decide +kernel
end Data

noncomputable section
variable (p : ℕ → ℝ)
def Mode.term (p : ℕ → ℝ) (m : Mode) := coeff m.n m.l * p m.i

theorem Mode.bound (m : Mode) (hm : m.valid = true) (hp : ∀ i, 0 ≤ p i) :
    9/8*(Q:ℝ)*Mode.term p m ≤ val p [m.lin] + val p m.extra := by
  simp only [Mode.valid,decide_eq_true_eq] at hm
  let x := radSum m.n m.l (m.n+1)
  have hx : x.rep (coeff m.n m.l) := radSum_rep m.n m.l (m.n+1) le_rfl
  have h : 9*(Q:ℝ)*x.a ≤ (m.v+(count m.extra:ℝ))*8*x.b := by exact_mod_cast hm.2
  have hb : 0 < (x.b:ℝ) := by exact_mod_cast hx.1
  have hf : 9/8*(Q:ℝ)*coeff m.n m.l ≤ m.v+(count m.extra:ℝ) := by
    rw [hx.2,← mul_div_assoc,div_le_iff₀ hb]
    linarith only [h]
  have he : val p m.extra = count m.extra*p m.i := by
    rw [extra]
    split
    · next h => simp [val,read,count,h]
    · split
      · next h => simp [val,read,count,h]
      · simp [val,read,count]
  rw [he,term]
  simp only [lin,val,read,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.mod_eq_of_lt hm.1,add_zero]
  linarith only [mul_le_mul_of_nonneg_right hf (hp m.i)]

theorem mode_list (s : List Mode) (h : s.all Mode.valid = true) (hp : ∀ i, 0 ≤ p i) :
    9/8*(Q:ℝ)*(s.map (Mode.term p)).sum ≤ val p (s.map Mode.lin) + val p (s.flatMap Mode.extra) := by
  induction s with
  | nil => simp [val,read]
  | cons a s ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,val_append,
      show (a::s).map Mode.lin = [a.lin] ++ s.map Mode.lin by rfl,val_append]
    linarith only [Mode.bound p a h.1 hp,ih h.2]

end
end Strichartz.Cost
