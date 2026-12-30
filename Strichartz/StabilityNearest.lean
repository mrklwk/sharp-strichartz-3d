module

public import Strichartz.StabilityCompact
import all Strichartz.StabilityCompact
public import Strichartz.StabilitySplit
import all Strichartz.StabilitySplit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Attainment of the planar Gaussian overlap. To avoid a second analysis of
parameter boxes, lift each Gaussian to three dimensions by adjoining one of
its own factors. The resulting sequence has a positive overlap subsequence
against a fixed test packet and hence a norm convergent subsequence. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Stability
open Gauss ProductL2

theorem split_gaussian {h : H} (hh : Gaussian h) :
    ∃ (a : ℂ) (G : PlaneH) (v : LineH), Width a G ∧ Width a v ∧ h = separatedInput G v := by
  obtain ⟨C,a,b,hC,ha,he⟩ := hh.exponential
  have hw : Width a h := ⟨hh.unit,ha,C,b,hC,he⟩
  obtain ⟨G,v,hG,hv,he⟩ := split_width (E := Plane₂) hw
  refine ⟨a,G,v,hG,hv,Lp.ext ?_⟩
  filter_upwards [he,factor_ae G v] with x hx hf
  exact hx.trans hf.symm

theorem plane_lift {a : ℂ} {p : PlaneH} (hp : Width a p) :
    ∃ u v : LineH, Width a u ∧ Width a v ∧ p = Cube.separatedInput u v := by
  obtain ⟨u,v,hu,hv,he⟩ := split_width (E := ℝ) hp
  refine ⟨u,v,hu,hv,Lp.ext ?_⟩
  filter_upwards [he,Cube.factor_ae u v] with x hx hf
  exact hx.trans hf.symm

private theorem factor_compare {f p G : PlaneH} {u v : LineH}
    (hf : ‖f‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪f,p⟫_ℂ‖ ≤ ‖⟪f,G⟫_ℂ‖ + ‖separatedInput p u - separatedInput G v‖ := by
  have h := (norm_sub_norm_le
      ⟪separatedInput f u,separatedInput p u⟫_ℂ ⟪separatedInput f u,separatedInput G v⟫_ℂ)
  rw [← inner_sub_right] at h
  have he := h.trans (norm_inner_le_norm _ _)
  rw [factor_norm,hf,hu,one_mul,one_mul,factor_inner,factor_inner,
    inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow,mul_one,norm_mul] at he
  have huv := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hu,hv,one_mul] at huv
  linarith only [he,mul_le_mul_of_nonneg_left huv (norm_nonneg ⟪f,G⟫_ℂ)]

theorem attain_seq {f : PlaneH} (hf : ‖f‖ = 1) {p : ℕ → PlaneH} {a : ℕ → ℂ}
    (hp : ∀ n, Width (a n) (p n)) {M : ℝ} (hM : 0 < M)
    (ht : Tendsto (fun n => ‖⟪f,p n⟫_ℂ‖) atTop (𝓝 M)) :
    ∃ (b : ℂ) (G : PlaneH), Width b G ∧ M ≤ ‖⟪f,G⟫_ℂ‖ := by
  choose u v hu hv he using fun n => plane_lift (hp n)
  have ht' := ht.eventually (lt_mem_nhds (half_lt_self hM))
  have hh : ∀ᶠ n in atTop, M/2 ≤ ‖⟪f,Cube.separatedInput (u n) (v n)⟫_ℂ‖ := by
    filter_upwards [ht'] with n hn
    rw [← he]
    exact hn.le
  obtain ⟨q,ε,hε,hq⟩ := line_test (fun n => (hu n).1) (fun n => (hv n).1) (half_pos hM) hh
  obtain ⟨K,hK,hg,hk⟩ := level_compact (separatedInput f q) (mul_pos (half_pos hM) hε)
  let z := fun n => separatedInput (p n) (u n)
  have hz : ∃ᶠ n in atTop, z n ∈ K := by
    refine (hq.and_eventually ht').mono ?_
    intro n hn
    apply hk _ ((hp n).product (hu n))
    rw [factor_inner,norm_mul]
    exact mul_le_mul hn.2.le hn.1 hε.le (norm_nonneg _)
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hK.tendsto_subseq' hz
  obtain ⟨b,G,w,hG,hw,rfl⟩ := split_gaussian (hg x hx)
  have hzero := (hlim.sub (tendsto_const_nhds (x := separatedInput G w))).norm
  rw [sub_self,norm_zero] at hzero
  have hlim' := hzero.const_add ‖⟪f,G⟫_ℂ‖
  rw [add_zero] at hlim'
  exact ⟨b,G,hG,le_of_tendsto_of_tendsto' (ht.comp hφ.tendsto_atTop) hlim'
    (fun n => factor_compare hf (hu (φ n)).1 hw.1)⟩

theorem attained : Attainment := by
  intro f hf
  let S : Set ℝ := {r | ∃ (a : ℂ) (p : PlaneH), Width a p ∧ ‖⟪f,p⟫_ℂ‖ = r}
  obtain ⟨a,G,v,hG,_,_⟩ := split_gaussian
    (wave_gaussian (show (0:ℝ) < 1 by norm_num) 0 0 0 (c := 1) norm_one)
  have hne : S.Nonempty := ⟨_,a,G,hG,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨b,p,hp,rfl⟩
    simpa only [hf,hp.1,one_mul] using norm_inner_le_norm (𝕜 := ℂ) f p
  have hm (b : ℂ) (p : PlaneH) (hp : Width b p) : ‖⟪f,p⟫_ℂ‖ ≤ sSup S :=
    le_csSup hbd ⟨b,p,hp,rfl⟩
  suffices hex : ∃ (b : ℂ) (p : PlaneH), Width b p ∧ sSup S ≤ ‖⟪f,p⟫_ℂ‖ by
    obtain ⟨b,p,hp,he⟩ := hex
    exact ⟨b,p,hp,fun hq => pow_le_pow_left₀ (norm_nonneg _) ((hm _ _ hq).trans he) 2⟩
  rcases le_or_gt (sSup S) 0 with hl|hl
  · exact ⟨a,G,hG,hl.trans (norm_nonneg _)⟩
  obtain ⟨r,_,hr,hrS⟩ := exists_seq_tendsto_sSup hne hbd
  change ∀ n, ∃ (b : ℂ) (p : PlaneH), Width b p ∧ ‖⟪f,p⟫_ℂ‖ = r n at hrS
  choose b p hp he using hrS
  apply attain_seq hf hp hl
  simpa only [he] using hr

/-- Proposition 3 for the leading planar factor, conditional only on the
six-copy and two-copy estimates in Section 9. -/
theorem proposition_three (h₂ : SixCopy) (h₃ : TwoCopy)
    {F : H} {ι : Type} (d : Decomposition F ι)
    (hd : 1 - d.headPlane < 29/200) : d.StablePlane :=
  stable_head attained h₂ h₃ d hd

end Strichartz.Free.Stability
