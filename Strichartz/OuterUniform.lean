module

public import Strichartz.OuterBudget
import all Strichartz.OuterBudget

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A collision bound from the cubic and linear entries of the column. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer

variable {u : Plan} {w : Band} {r : Row} {n b : ℕ}

theorem uniform (hv : Valid r u w) (hn : 96 ≤ n)
    (hb : p n b*(2.1*n+D n b) ≤ w.peak*(2.1*n))
    (hcap : p n b*(4*n+D n b) ≤ w.cap*(4*n)) :
    Goal u w n b := by
  obtain ⟨hu,ht,hs,hg,hf⟩ := hv
  obtain ⟨_,hw,hc,_,_,_,_,hr⟩ := hf
  have he : (96:ℝ) ≤ n := by exact_mod_cast hn
  have hx := p_nn n b
  have hd : 0 ≤ D n b := sq_nonneg _
  have hp : p n b ≤ w.cap := by
    apply le_of_mul_le_mul_right _ (show 0 < (4:ℝ)*n by linarith only [he])
    linarith only [hcap,mul_nonneg hx hd]
  rcases le_or_gt (p n b) (47/1000) with h|h
  · apply safe_goal ht hg.2.1 (by norm_num) (by omega) (by push_cast; exact h)
    push_cast
    exact (worst hu n b hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      (sub_nonneg.mpr (p_lt (by omega : 3 ≤ n) b).le))
  have hw' := (Rat.cast_le (K:=ℝ)).mpr hw
  push_cast at hw'
  have hd' : D n b ≤ 5.9*n := by
    linarith only [hb,mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right h.le (show 0 ≤ 2.1*n+D n b by positivity),he]
  apply safe_goal hs hg.2.1 hc (by omega) hp
  refine (good hu hn hd').trans ?_
  have hq : q n b 1 ≤ 4*p n b*(w.cap-p n b) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by linarith)
    rw [q_one _ (by omega)]
    linarith only [mul_le_mul_of_nonneg_left hcap hx]
  have hr' := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at hr'
  have hc' : 4*w.R*p n b ≤ w.M*(1-p n b) := by
    linarith only [hr',mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) w.R),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) w.M)]
  linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) w.R),
    mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hp)]

def Strip (u : Plan) (r : Row) (w : Band) :=
  ∀ n b : ℕ, 2*r.cutoff ≤ n → n < w.N → n ≤ 2*b+20 → 2*b ≤ n+21 →
    inspect u w n b = true

theorem from_batch {m l : ℕ} (hh : batch u w m l = true)
    (hn : m ≤ n) (hl : n < m+l) (hg : 96 ≤ n)
    (ha : n ≤ 2*b+20) (hb : 2*b ≤ n+21) : inspect u w n b = true := by
  simp only [batch,List.all_eq_true,List.mem_range] at hh
  have hf := hh (n-m) (by omega)
  rw [Nat.add_sub_of_le hn] at hf
  have h := hf (b-(n/2-10)) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at h
  exact h

theorem from_strip (hv : Valid r u w) (hh : verify r u = true) (hf : Strip u r w)
    (hn : 2*r.cutoff ≤ n) (hb : b ≤ n) : Goal u w n b := by
  have hg := hv.2.2.2.1
  have h₀ := hg.1
  have he : 96 ≤ n := by omega
  have he' : (96:ℝ) ≤ n := by exact_mod_cast he
  have hx := p_nn n b
  have hd : 0 ≤ D n b := sq_nonneg _
  obtain ⟨hpos,_,hc,h₁,h₂,h₃,h₄,_⟩ := hv.2.2.2.2
  have hw : (0:ℝ) ≤ w.peak := by exact_mod_cast hpos.le
  have hc' : (0:ℝ) ≤ w.cap := by exact_mod_cast hc.le
  have hm := (Rat.cast_le (K:=ℝ)).mpr h₁
  push_cast at hm
  have hpk := peak_bound he hb hw (by
    linarith only [hm,mul_le_mul_of_nonneg_left (show (r.cutoff:ℝ) ≤ (↑(n/2:ℕ):ℝ) by
      exact_mod_cast (show r.cutoff ≤ n/2 by omega)) (sq_nonneg (w.peak:ℝ))])
  by_cases hu : n < w.N
  · by_cases hf' : n ≤ 2*b+20 ∧ 2*b ≤ n+21
    · simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hh
      have h := hh.1.2.1
      exact inspect_sound hb (by omega) (by omega) hg.2.1 (hf n b hn hu hf'.1 hf'.2)
    refine uniform hv he hpk ?_
    have hs : 441 ≤ D n b := by
      unfold D
      push Not at hf'
      rcases le_or_gt n (2*b+20) with h|h
      · have hp : (n:ℝ)+22 ≤ 2*b := by exact_mod_cast (show n+22 ≤ 2*b by omega)
        nlinarith only [hp]
      have hp : 2*(b:ℝ)+21 ≤ n := by exact_mod_cast (show 2*b+21 ≤ n by omega)
      nlinarith only [hp]
    have h₃' := (Rat.cast_le (K:=ℝ)).mpr h₃
    have h₄' := (Rat.cast_le (K:=ℝ)).mpr h₄
    push_cast at h₃' h₄'
    have key : ((w.peak:ℝ)-w.cap)*84*n ≤ (40*(w.cap:ℝ)-21*w.peak)*D n b := by
      by_cases ht : (w.peak:ℝ) ≤ w.cap
      · exact le_trans (by
          have hh := sub_nonpos.mpr ht
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hh
            (by norm_num)) (Nat.cast_nonneg _)) (mul_nonneg (sub_nonneg.mpr h₃') hd)
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hu.le)
        (mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (by norm_num))).trans
          (h₄'.trans (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₃')))
    apply le_of_mul_le_mul_left _ (show 0 < 2.1*n+D n b by linarith only [hd,he'])
    linarith only [mul_le_mul_of_nonneg_right hpk (show 0 ≤ 4*n+D n b by positivity),
      mul_le_mul_of_nonneg_right key (Nat.cast_nonneg (α:=ℝ) n)]
  refine uniform hv he hpk ?_
  have hm' := (Rat.cast_le (K:=ℝ)).mpr h₂
  push_cast at hm'
  have h := peak_bound he hb hc' (by
    linarith only [hm',mul_le_mul_of_nonneg_left (show ((w.N/2:ℕ):ℝ) ≤ ((n/2:ℕ):ℝ) by
      exact_mod_cast (show w.N/2 ≤ n/2 by omega)) (sq_nonneg (w.cap:ℝ))])
  linarith only [h,mul_nonneg hx hd]

end Strichartz.Free.Stability.Hermite.Outer
