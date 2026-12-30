module

public import Strichartz.SmoothMaxBase
import all Strichartz.SmoothMaxBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Approximating a supremum with compact contractions

Pointwise convergence of the operators is enough. No uniform approximation
on the unit sphere is assumed. The limits also hold for approximate maximizers
whose additive errors tend to zero.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace Strichartz.Free.SmoothMax
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {J : V → ℝ} {p : ℝ} {ι : Type*} {l : Filter ι}

/-- Positive homogeneity forces asymptotic saturation of the radius. -/
theorem Law.norm_tendsto (h : Law J p) {x : ι → V}
    (hb : ∀ i, ‖x i‖ ≤ 1) (ht : Tendsto (fun i => J (x i)) l (𝓝 (value J))) :
    Tendsto (fun i => ‖x i‖) l (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,fun b hb' => Eventually.of_forall fun i => (hb i).trans_lt hb'⟩
  intro a ha
  rcases lt_or_ge a 0 with hn|hn
  · exact Eventually.of_forall fun i => hn.trans_le (norm_nonneg _)
  have he : a^p * value J < value J :=
    mul_lt_of_lt_one_left h.value_pos (Real.rpow_lt_one hn ha h.degree)
  filter_upwards [(tendsto_order.mp ht).1 _ he] with i hi
  by_contra! hd
  exact hi.not_ge ((h.bound (x i)).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) hd h.degree.le) h.value_pos.le))

theorem Law.tendsto_approx (h : Law J p) {S : ι → V →L[ℂ] V} {x : ι → V} {ε : ι → ℝ}
    (hc : ∀ i v, ‖S i v‖ ≤ ‖v‖) (hs : ∀ v, Tendsto (fun i => S i v) l (𝓝 v))
    (hx : ∀ i, ‖x i‖ = 1) (hε : Tendsto ε l (𝓝 0))
    (hm : ∀ i v, ‖v‖ = 1 → J (S i v) - ε i ≤ J (S i (x i))) :
    Tendsto (fun i => J (S i (x i))) l (𝓝 (value J)) ∧
    Tendsto (fun i => ‖S i (x i)‖) l (𝓝 1) := by
  have hb (i) : ‖S i (x i)‖ ≤ 1 := (hc i _).trans_eq (hx i)
  suffices ht : Tendsto (fun i => J (S i (x i))) l (𝓝 (value J)) from
    ⟨ht,h.norm_tendsto hb ht⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨v,hv,_⟩ := h.normalize 0
    have hn : (J '' {u | ‖u‖ = 1}).Nonempty := ⟨J v,v,hv,rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,hau⟩ := exists_lt_of_lt_csSup hn ha
    have he : Tendsto (fun i => J (S i u) - ε i) l (𝓝 (J u)) := by
      simpa only [sub_zero,Function.comp_apply] using ((h.continuous.tendsto u).comp (hs u)).sub hε
    filter_upwards [(tendsto_order.mp he).1 _ hau] with i hi
    exact hi.trans_le (hm i u hu)
  · intro b hb'
    exact Eventually.of_forall fun i => (h.ball_bound (hb i)).trans_lt hb'

theorem Law.tendsto_maximizers (h : Law J p) {S : ι → V →L[ℂ] V} {x : ι → V}
    (hc : ∀ i v, ‖S i v‖ ≤ ‖v‖) (hs : ∀ v, Tendsto (fun i => S i v) l (𝓝 v))
    (hm : ∀ i, Maximizer J (S i) (x i)) :
    Tendsto (fun i => J (S i (x i))) l (𝓝 (value J)) ∧
    Tendsto (fun i => ‖S i (x i)‖) l (𝓝 1) :=
  h.tendsto_approx (ε := fun _ => 0) hc hs (fun i => (hm i).1) tendsto_const_nhds
    (fun i v hv => by rw [sub_zero]; exact (hm i).2 v hv)

/-- The normalized outputs constitute a maximizing family on the original sphere. -/
theorem Law.normalize_limits (h : Law J p) {x : ι → V}
    (hb : ∀ i, ‖x i‖ ≤ 1) (ht : Tendsto (fun i => J (x i)) l (𝓝 (value J))) :
    ∃ y : ι → V, (∀ i, ‖y i‖ = 1) ∧ (∀ i, (↑‖x i‖:ℂ) • y i = x i) ∧
      Tendsto (fun i => J (y i)) l (𝓝 (value J)) ∧
      Tendsto (fun i => ‖x i - y i‖) l (𝓝 0) := by
  choose y hy he using fun i => h.normalize (x i)
  have hxy (i) : J (x i) ≤ J (y i) := by
    have hz := h.scale ‖x i‖ (norm_nonneg _) (y i)
    rw [he] at hz
    exact hz.trans_le (mul_le_of_le_one_left (h.nonneg _)
      (Real.rpow_le_one (norm_nonneg _) (hb i) h.degree.le))
  refine ⟨y,hy,he,tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hxy
    (fun i => h.le_value (hy i)),?_⟩
  have hh (i) : ‖x i - y i‖ = |‖x i‖ - 1| := by
    have he' : x i - y i = (↑(‖x i‖ - 1) : ℂ) • y i := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,he,one_smul]
    rw [he',norm_smul,hy,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [hh]
  simpa only [sub_self,abs_zero] using ((h.norm_tendsto hb ht).sub
    (tendsto_const_nhds (x := (1:ℝ)))).abs

/-- The sphere maximum gives the global homogeneous inequality for the smoothed map. -/
theorem Law.maximizer_bound (h : Law J p) {S : V →L[ℂ] V} {x : V}
    (hm : Maximizer J S x) (v : V) :
    J (S v) ≤ J (S x) * ‖v‖^p := by
  obtain ⟨u,hu,he⟩ := h.normalize v
  have hs := h.scale ‖v‖ (norm_nonneg _) (S u)
  rw [← map_smul,he] at hs
  rw [hs,mul_comm (J (S x))]
  exact mul_le_mul_of_nonneg_left (hm.2 _ hu) (by positivity)

/-- Identifying the supremum with any given sharp bound admitting a maximizing sequence. -/
theorem Law.value_eq (h : Law J p) {M : ℝ}
    (hb : ∀ v, ‖v‖ = 1 → J v ≤ M)
    (ha : ∃ v : ℕ → V, (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => J (v n)) atTop (𝓝 M)) :
    value J = M := by
  obtain ⟨v,hv,ht⟩ := ha
  refine le_antisymm ?_ (le_of_tendsto ht (Eventually.of_forall fun n => h.le_value (hv n)))
  apply csSup_le (show (J '' {x | ‖x‖ = 1}).Nonempty from ⟨_,v 0,hv 0,rfl⟩)
  rintro _ ⟨x,hx,rfl⟩
  exact hb x hx

variable [CompleteSpace V]

theorem Law.sequence (h : Law J p) (S : ℕ → V →L[ℂ] V)
    (hk : ∀ n, IsCompactOperator (S n)) (hc : ∀ n v, ‖S n v‖ ≤ ‖v‖)
    (hs : ∀ v, Tendsto (fun n => S n v) atTop (𝓝 v)) :
    ∃ x : ℕ → V, (∀ n, Maximizer J (S n) (x n)) ∧
      Tendsto (fun n => J (S n (x n))) atTop (𝓝 (value J)) ∧
      Tendsto (fun n => ‖S n (x n)‖) atTop (𝓝 1) := by
  choose x hx using fun n => h.attains (S n) (hk n)
  exact ⟨x,hx,h.tendsto_maximizers hc hs hx⟩

end Strichartz.Free.SmoothMax
