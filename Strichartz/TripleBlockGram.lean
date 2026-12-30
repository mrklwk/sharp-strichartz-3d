module

public import Strichartz.TripleBlock
import all Strichartz.TripleBlock

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Recover the rational form and apply its Gram factorization to
arbitrary complex coefficient vectors. -/
open Finset
open scoped ComplexConjugate
namespace Strichartz.TripleBlock
open Med Bareiss Free.Gauss.RatTest

def validRatio (t : ℚ) : Prop :=
  ((t.num * (D / t.den : ℕ) : ℤ) : ℚ) / D = t

instance (t : ℚ) : Decidable (validRatio t) := by unfold validRatio; infer_instance

set_option maxHeartbeats 5000000 in
private theorem validPairs : ∀ i j : Fin 19,
    validRatio (-(pair i j)/(1-pair i j)) ∧ 0 ≤ pair i j ∧ pair i j < 1 := by
  decide +kernel

theorem validD {a b c : ℕ} (ha : a < 19) (hb : b < 19) (hc : c < 19) :
    validRatio (-(d a b c)/(1-d a b c)) ∧ 0 ≤ d a b c ∧ d a b c < 1 := by
  unfold d
  split
  · exact validPairs ⟨b,hb⟩ ⟨c,hc⟩
  split
  · exact validPairs ⟨a,ha⟩ ⟨c,hc⟩
  split
  · exact validPairs ⟨a,ha⟩ ⟨b,hb⟩
  · decide +kernel

theorem w_eq {a b c : ℕ} (ha : a < 19) (hb : b < 19) (hc : c < 19) :
    (w a b c : ℚ) / D = q a b c := by
  change validRatio (q a b c)
  unfold q
  split
  · decide +kernel
  · exact (validD ha hb hc).1

theorem row_eq (n a b c k : ℕ) : row n a b c k =
    ∑ l ∈ range (k+1), if k-l ≤ a ∧ l ≤ b ∧ l ≤ c then
      ↑(k.choose l * (n-2*k).choose (a-(k-l)) * (b+c-2*l).choose (b-l)) else 0 := by
  simp only [row,sumI_eq,choose_eq]

def K (n : ℕ) : Free.Gauss.RatTest.Mat (Col n) := fun i j =>
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
    let c := n-a-b
    q a b c * ↑(a.factorial * b.factorial * c.factorial) *
      row n a b c i * row n a b c j

theorem gram_eq (n : ℕ) (hn : n < 19) :
    lift (M n) 1 D = K n := by
  funext i j
  simp only [lift,M,K,sumI_eq,Int.cast_one,one_mul,Int.cast_natCast,Int.cast_sum,sum_div]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have he := w_eq (a := a) (b := b) (c := n-a-b) (by simp at ha; omega)
    (by simp at hb; omega) (by omega)
  rw [← he]
  split
  · next ht => simp [ht]
  · simp only [Int.cast_mul,Int.cast_natCast,fac_eq]; ring

noncomputable def coeff (n : ℕ) (z : Col n → ℂ) (a b c : ℕ) : ℂ :=
  ∑ i, z i * row n a b c i

private theorem inner_eq (n a b c : ℕ) (z : Col n → ℂ) :
    ∑ i, ∑ j, (conj (z i) * z j).re *
        ((q a b c * ↑(a.factorial * b.factorial * c.factorial) *
         row n a b c i * row n a b c j : ℚ) : ℝ)
      = (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
        ‖coeff n z a b c‖^2 := by
  have hnorm (t : ℂ) : ‖t‖^2 = (conj t * t).re := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  rw [hnorm]
  simp only [coeff,map_sum,map_mul,map_intCast,sum_mul_sum,Complex.re_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem swap {X : Type} [Fintype X] (n : ℕ) (f : X → ℕ → ℕ → ℝ) :
    ∑ i, ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), f i a b =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), ∑ i, f i a b := by
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

theorem gram_identity (n : ℕ) (z : Col n → ℂ) :
    energy (K n) z =
    ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
        ‖coeff n z a b c‖^2 := by
  simp only [energy,K,Rat.cast_sum,mul_sum,swap]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => inner_eq n a b _ z

theorem positive {n : ℕ} (hn : n < 19) (hh : check n = true) : Positive (K n) := by
  rw [← gram_eq n hn]
  exact Bareiss.sound hh (by decide) (by decide)

theorem weighted {n : ℕ} (hn : n < 19) (hh : check n = true) (z : Col n → ℂ) :
    0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
        ‖coeff n z a b c‖^2 := by
  rw [← gram_identity]
  exact (positive hn hh).nn z

end Strichartz.TripleBlock
