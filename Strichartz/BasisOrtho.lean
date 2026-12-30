module

public import Strichartz.BasisAngular
import all Strichartz.BasisAngular
public import Strichartz.BasisShiftLow
import all Strichartz.BasisShiftLow
public import Strichartz.BasisDense
import all Strichartz.BasisDense

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Orthogonality of signed angular modes and finite support of projections.
A finite linear combination of products has a common cutoff for the planar
indices and the line expansion of every projection. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Angular
open Stability.Hermite
open Strichartz.Projection.Schur (Mode)

theorem project_product (u w : PlaneH) (v : LineH) :
    project u (separatedInput w v) = ⟪u,w⟫_ℂ • v := by
  apply ext_inner_right ℂ
  intro z
  rw [project_inner,factor_inner,inner_smul_left,inner_conj_symm]

theorem support {e : Mode → PlaneH} (ho : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℂ = 0)
    {h : ℕ → LineH} {G : H}
    (hG : G ∈ finiteSpan (fun k : Mode × ℕ => separatedInput (e k.1) (h k.2))) :
    ∃ N : ℕ, ∀ i : Mode, (N < i.1 + i.2.1 → project (e i) G = 0) ∧
      project (e i) G ∈ Submodule.span ℂ (h '' (Set.Iic N)) := by
  unfold finiteSpan at hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,n⟩,rfl⟩ := hx
    refine ⟨max (j.1 + j.2.1) n,fun i => ?_⟩
    dsimp only
    rw [project_product]
    refine ⟨fun hlt => ?_,(Submodule.span ℂ _).smul_mem _
      (Submodule.subset_span ⟨n,Set.mem_Iic.mpr (le_max_right _ _),rfl⟩)⟩
    have hne : i ≠ j := by
      intro h'
      subst i
      exact (not_lt_of_ge (le_max_left _ _)) hlt
    rw [ho _ _ hne,zero_smul]
  | zero => exact ⟨0,fun i => by simp [project]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N,hN⟩ := hx
    obtain ⟨M,hM⟩ := hy
    refine ⟨max N M,fun i => ?_⟩
    have hs : project (e i) (x+y) = project (e i) x + project (e i) y := map_add _ _ _
    rw [hs]
    refine ⟨fun hlt => ?_,(Submodule.span ℂ _).add_mem ?_ ?_⟩
    · rw [(hN i).1 (lt_of_le_of_lt (le_max_left _ _) hlt),
        (hM i).1 (lt_of_le_of_lt (le_max_right _ _) hlt),add_zero]
    · exact Submodule.span_mono
        (Set.image_mono (Set.Iic_subset_Iic.mpr (le_max_left _ _))) (hN i).2
    · exact Submodule.span_mono
        (Set.image_mono (Set.Iic_subset_Iic.mpr (le_max_right _ _))) (hM i).2
  | smul c x _ hx =>
    obtain ⟨N,hN⟩ := hx
    refine ⟨N,fun i => ?_⟩
    have hs : project (e i) (c • x) = c • project (e i) x := map_smul _ _ _
    rw [hs]
    exact ⟨fun hlt => by rw [(hN i).1 hlt,smul_zero],(Submodule.span ℂ _).smul_mem c (hN i).2⟩

private theorem cartesian_ortho (e f : HilbertBasis ℕ ℂ LineH)
    {C : ℂ} (hC : ‖C‖ = 1) : Orthonormal ℂ (cartesian C e f) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨i',j'⟩
  rw [cartesian,cartesian,inner_smul_left,inner_smul_right,plane_inner,
    orthonormal_iff_ite.mp e.orthonormal,orthonormal_iff_ite.mp f.orthonormal,
    ← mul_assoc,Complex.conj_mul',hC]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi,hj]

private theorem mix_same {b : ℕ × ℕ → PlaneH} (hb : Orthonormal ℂ b)
    (n : ℕ) (r s : Fin (n+1)) :
    ⟪mix b n r,mix b n s⟫_ℂ = if r=s then 1 else 0 := by
  have he : ∑ i : Fin (n+1), R n i r * R n i s = if r=s then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => R n i r * R n i s),
      R_orth _ _ _ (Nat.le_of_lt_succ r.isLt)]
    simp only [← Fin.ext_iff,eq_comm (a := s)]
  have h := congrArg Complex.ofReal he
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero] at h
  rw [mix,mix,sum_inner,← h]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,sum_eq_single i]
  · rw [inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
      orthonormal_iff_ite.mp hb,if_pos rfl,mul_one,Complex.conj_ofReal,mul_left_comm (conj _),
      Complex.conj_mul',norm_pow,Complex.norm_I]
    simp
  · intro j _ hji
    have hne : (n-i.val,i.val) ≠ (n-j.val,j.val) :=
      fun h' => hji (Fin.ext (congrArg Prod.snd h').symm)
    rw [inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
      orthonormal_iff_ite.mp hb,if_neg hne]
    simp
  · simp

private theorem mix_diff {b : ℕ × ℕ → PlaneH} (hb : Orthonormal ℂ b)
    {n m : ℕ} (hne : n ≠ m) (r : Fin (n+1)) (s : Fin (m+1)) :
    ⟪mix b n r,mix b m s⟫_ℂ = 0 := by
  rw [mix,mix,sum_inner]
  refine sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  refine sum_eq_zero fun j _ => ?_
  have he : (n-i.val,i.val) ≠ (m-j.val,j.val) := by
    intro h
    simp only [Prod.mk.injEq] at h
    omega
  rw [inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
    orthonormal_iff_ite.mp hb,if_neg he]
  simp

private theorem mix_orthogonal {b : ℕ × ℕ → PlaneH} (hb : Orthonormal ℂ b)
    (i j : Energy) (hne : i ≠ j) :
    ⟪mix b i.1 i.2,mix b j.1 j.2⟫_ℂ = 0 := by
  rcases i with ⟨n,r⟩
  rcases j with ⟨m,s⟩
  by_cases he : n = m
  · subst m
    have h : r ≠ s := by intro h; subst s; exact hne rfl
    exact (mix_same hb n r s).trans (if_neg h)
  · exact mix_diff hb he r s

theorem orthogonal_cartesian (e f : HilbertBasis ℕ ℂ LineH) {C : ℂ} (hC : ‖C‖ = 1)
    (i j : Mode) (hne : i ≠ j) :
    ⟪mode (cartesian C e f) i,mode (cartesian C e f) j⟫_ℂ = 0 := by
  unfold mode
  split
  · exact inner_zero_left _
  next hi =>
    split
    · exact inner_zero_right _
    next hj =>
      have h : index i ≠ index j := by
        intro he
        apply hne
        rw [← place_index i hi,← place_index j hj,he]
      rw [inner_smul_left,inner_smul_right,
        mix_orthogonal (cartesian_ortho e f hC) _ _ h,mul_zero,mul_zero]

theorem orthogonal {a : ℂ} (ha : 0 < a.re) (c d : ℂ) {C : ℂ} (hC : ‖C‖ = 1)
    (i j : Mode) (hne : i ≠ j) :
    ⟪mode (cartesian C (Line.Fock.Basis.shifted ha c) (Line.Fock.Basis.shifted ha d)) i,
      mode (cartesian C (Line.Fock.Basis.shifted ha c) (Line.Fock.Basis.shifted ha d)) j⟫_ℂ = 0 :=
  orthogonal_cartesian _ _ hC i j hne

theorem occupied_norm (e f : HilbertBasis ℕ ℂ LineH) {C : ℂ} (hC : ‖C‖ = 1)
    (i : Mode) (hi : ¬ (i.2.1 = 0 ∧ i.2.2 = 1)) :
    ‖mode (cartesian C e f) i‖ = 1 := by
  have h := mix_same (cartesian_ortho e f hC) (index i).1 (index i).2 (index i).2
  rw [if_pos rfl,inner_self_eq_norm_sq_to_K] at h
  have hn : ‖mix (cartesian C e f) (index i).1 (index i).2‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one]
    exact h
  rw [mode,if_neg hi,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn)

theorem orthonormal_occupied (e f : HilbertBasis ℕ ℂ LineH) {C : ℂ} (hC : ‖C‖ = 1) :
    Orthonormal ℂ (fun i : Energy => mode (cartesian C e f) (place i)) := by
  refine ⟨fun i => occupied_norm e f hC _ (occupied i),?_⟩
  intro i j hij
  exact orthogonal_cartesian e f hC _ _ (fun h =>
    hij (Function.LeftInverse.injective index_place h))

theorem support_at {e : Mode → PlaneH} (ho : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℂ = 0)
    {h : ℕ → LineH} {G : H} {N : ℕ}
    (hG : G ∈ Submodule.span ℂ ((fun k : Mode × ℕ => separatedInput (e k.1) (h k.2)) ''
      {k | k.1.1 + k.1.2.1 ≤ N ∧ k.2 ≤ N})) :
    ∀ i : Mode, (N < i.1 + i.2.1 → project (e i) G = 0) ∧
      project (e i) G ∈ Submodule.span ℂ (h '' (Set.Iic N)) := by
  intro i
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,n⟩,⟨hj,hn⟩,rfl⟩ := hx
    dsimp only at hj hn ⊢
    rw [project_product]
    refine ⟨fun hlt => ?_,(Submodule.span ℂ _).smul_mem _
      (Submodule.subset_span ⟨n,Set.mem_Iic.mpr hn,rfl⟩)⟩
    have hne : i ≠ j := by intro h'; subst i; exact (not_lt_of_ge hj) hlt
    rw [ho _ _ hne,zero_smul]
  | zero => simp [project]
  | add x y _ _ hx hy =>
    have hs : project (e i) (x+y) = project (e i) x + project (e i) y := map_add _ _ _
    rw [hs]
    exact ⟨fun hlt => by rw [hx.1 hlt,hy.1 hlt,add_zero],(Submodule.span ℂ _).add_mem hx.2 hy.2⟩
  | smul c x _ hx =>
    have hs : project (e i) (c • x) = c • project (e i) x := map_smul _ _ _
    rw [hs]
    exact ⟨fun hlt => by rw [hx.1 hlt,smul_zero],(Submodule.span ℂ _).smul_mem c hx.2⟩

end Strichartz.Free.Gauss.Signed.Angular
