module

public import Strichartz.SixSlotMoment
import all Strichartz.SixSlotMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Leading terms with measurable coefficients

Degree counts the two powers of the first slot. Coefficients can be
arbitrary measurable functions of total momentum and energy. -/
noncomputable section
open MeasureTheory Finset Submodule
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six.Lead

abbrev Fn := Plane₂ × Phase → ℂ

def Z (a b : ℕ) (z : Plane₂ × Phase) : ℂ := zeta z.1 ^ a * conj (zeta z.1)^b

def low (d : ℕ) : Submodule ℂ Fn :=
  span ℂ {F | ∃ (a b : ℕ) (f : Phase → ℂ), a+b < d ∧ Measurable f ∧
    F = fun z => Z a b z * f z.2}

def Top (a b : ℕ) (c : ℂ) (F : Fn) := F - c • Z a b ∈ low (a+b)

theorem low_term {a b d : ℕ} {f : Phase → ℂ} (hd : a+b < d) (hf : Measurable f) :
    (fun z => Z a b z * f z.2) ∈ low d :=
  subset_span ⟨a,b,f,hd,hf,rfl⟩

theorem low_const {d : ℕ} (hd : 0 < d) {f : Phase → ℂ} (hf : Measurable f) :
    (fun z : Plane₂ × Phase => f z.2) ∈ low d := by
  simpa only [Z,pow_zero,one_mul] using low_term (a := 0) (b := 0) hd hf

theorem low_Z (a b : ℕ) : Z a b ∈ low (a+b+1) := by
  simpa only [mul_one] using low_term (a := a) (b := b) (Nat.lt_succ_self (a+b))
    (measurable_const (a := (1:ℂ)))

theorem low_le {m n : ℕ} (h : m ≤ n) : low m ≤ low n := by
  apply span_le.mpr
  rintro _ ⟨a,b,f,hd,hf,rfl⟩
  exact low_term (hd.trans_le h) hf

private theorem low_times_term {m n d : ℕ} {F : Fn} (hF : F ∈ low m)
    (hd : m+n ≤ d+1) {a b : ℕ} {f : Phase → ℂ} (hab : a+b < n) (hf : Measurable f) :
    F * (fun z => Z a b z * f z.2) ∈ low d := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨i,j,g,hij,hg,rfl⟩ := hG
    convert low_term (a := i+a) (b := j+b) (d := d) (by omega) (hg.mul hf) using 1
    ext z
    simp only [Pi.mul_apply,Z,pow_add]
    ring
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact smul_mem _ r hu

theorem low_mul {m n d : ℕ} {F G : Fn} (hF : F ∈ low m) (hG : G ∈ low n)
    (hd : m+n ≤ d+1) : F*G ∈ low d := by
  induction hG using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,b,f,hab,hf,rfl⟩ := hu
    exact low_times_term hF hd hab hf
  | zero => rw [mul_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul r u _ hu => rw [mul_smul_comm]; exact smul_mem _ r hu

variable {a b i j : ℕ} {c e : ℂ} {F G : Fn}

theorem Top.bound (h : Top a b c F) : F ∈ low (a+b+1) := by
  have hs := (low (a+b+1)).add_mem (low_le (Nat.le_succ (a+b)) h)
    (smul_mem _ c (low_Z a b))
  rwa [sub_add_cancel] at hs

theorem Top.add (h : Top a b c F) (h' : Top a b e G) :
    Top a b (c+e) (F+G) := by
  unfold Top
  rw [add_smul,add_sub_add_comm]
  exact add_mem h h'

theorem Top.scale (h : Top a b c F) (u : ℂ) : Top a b (u*c) (u • F) := by
  unfold Top
  rw [← smul_smul,← smul_sub]
  exact smul_mem _ _ h

theorem Top.mul (h : Top a b c F) (h' : Top i j e G) :
    Top (a+i) (b+j) (c*e) (F*G) := by
  unfold Top
  have h₁ := low_mul (d := a+i+(b+j)) h h'.bound (by omega)
  have h₂ := low_mul (d := a+i+(b+j)) (smul_mem _ c (low_Z a b)) h' (by omega)
  convert add_mem h₁ h₂ using 1
  ext z
  simp only [Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Z,pow_add]
  ring

theorem Top.pow (h : Top a b c F) (n : ℕ) :
    Top (a*n) (b*n) (c^n) (F^n) := by
  induction n with
  | zero =>
    have he : Z 0 0 = 1 := by ext; simp [Z]
    rw [Top,Nat.mul_zero,Nat.mul_zero,pow_zero,pow_zero,one_smul,he,sub_self]
    exact zero_mem _
  | succ n ih => rw [Nat.mul_succ,Nat.mul_succ,pow_succ,pow_succ]; exact ih.mul h

theorem Top.sum {s : Finset ℕ} {u : ℕ → ℂ} {H : ℕ → Fn}
    (h : ∀ i ∈ s, Top a b (u i) (H i)) :
    Top a b (∑ i ∈ s, u i) (∑ i ∈ s, H i) := by
  rw [Top,Finset.sum_smul,← sum_sub_distrib]
  exact Submodule.sum_mem _ h


def indices (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range d)).filter (fun i => i.1+i.2 < d)

theorem mem_indices {d : ℕ} (i : ℕ × ℕ) : i ∈ indices d ↔ i.1+i.2 < d := by
  simp only [indices,mem_filter,mem_product,mem_range]
  omega

theorem low_expand {d : ℕ} (h : F ∈ low d) :
    ∃ f : ℕ × ℕ → Phase → ℂ, (∀ i, Measurable (f i)) ∧
      ∀ z, F z = ∑ i ∈ indices d, Z i.1 i.2 z * f i z.2 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,u,hab,hu,rfl⟩ := hx
    refine ⟨fun i => if i = (a,b) then u else (fun _ => 0),fun i => ?_,fun z => ?_⟩
    · dsimp only
      split
      · exact hu
      · exact measurable_const
    · rw [sum_eq_single_of_mem (a,b) ((mem_indices (a,b)).mpr hab)]
      · simp
      · intro i _ hi; simp [hi]
  | zero => exact ⟨fun _ _ => 0,fun _ => measurable_const,by simp⟩
  | smul c x _ hx =>
    obtain ⟨f,hf,he⟩ := hx
    refine ⟨fun i M => c*f i M,fun i => measurable_const.mul (hf i),fun z => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,he⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    refine ⟨fun i M => f i M + g i M,fun i => (hf i).add (hg i),fun z => ?_⟩
    simp only [Pi.add_apply,he,hg',mul_add,sum_add_distrib]

end Strichartz.Free.Stability.Six.Lead
