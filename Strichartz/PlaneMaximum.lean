module

public import Strichartz.PlaneCompact
import all Strichartz.PlaneCompact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The plane optimum is attained, even though the line variable
in this optimization ranges over the entire unit sphere. -/
noncomputable section
open Set Filter Real
open scoped InnerProductSpace Topology
namespace Strichartz.Free.Gauss
open Stability
variable {F : H}

theorem plane_limit (hf : ‖F‖ = 1) {p : ℕ → PlaneH} {a : ℕ → ℂ} {q : ℕ → LineH}
    (hp : ∀ n, Width (a n) (p n)) (hq : ∀ n, ‖q n‖ = 1)
    {M : ℝ} (hm : 0 < M)
    (ht : Tendsto (fun n => ‖⟪F,separatedInput (p n) (q n)⟫_ℂ‖) atTop (𝓝 M)) :
    ∃ (b : ℂ) (G : PlaneH), Width b G ∧
      ∀ C : ℝ, (∀ v : LineH, ‖v‖ = 1 → ‖⟪F,separatedInput G v⟫_ℂ‖ ≤ C) → M ≤ C := by
  have he := ht.eventually (lt_mem_nhds (half_lt_self hm))
  obtain ⟨f,δ,hδ,hf'⟩ := plane_test (fun n => (hp n).1) hq (half_pos hm)
    (he.mono fun _ h => h.le)
  obtain ⟨ψ,hψ,hs⟩ := extraction_of_frequently_atTop hf'
  choose u v hu hv hvv using fun n => plane_lift (hp (ψ n))
  have hh : ∀ᶠ n in atTop, δ ≤ ‖⟪f,Cube.separatedInput (u n) (v n)⟫_ℂ‖ :=
    Eventually.of_forall fun n => by rw [← hvv]; exact hs n
  obtain ⟨r,ε,hε,hr⟩ := line_test (fun n => (hu n).1) (fun n => (hv n).1) hδ hh
  obtain ⟨K,hK,hg,hk⟩ := level_compact (separatedInput f r) (mul_pos hδ hε)
  let z := fun n => separatedInput (p (ψ n)) (u n)
  have hz : ∃ᶠ n in atTop, z n ∈ K := by
    refine hr.mono ?_
    intro n hn
    apply hk _ ((hp _).product (hu n))
    rw [factor_inner,norm_mul]
    exact mul_le_mul (hs n) hn hε.le (norm_nonneg _)
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hK.tendsto_subseq' hz
  obtain ⟨b,G,w,hG,hw,rfl⟩ := split_gaussian (hg x hx)
  refine ⟨b,G,hG,fun C hC => ?_⟩
  have hzero := (hlim.sub (tendsto_const_nhds (x := separatedInput G w))).norm
  rw [sub_self,norm_zero] at hzero
  have hlim' := hzero.const_add C
  rw [add_zero] at hlim'
  refine le_of_tendsto_of_tendsto' ((ht.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop) hlim' ?_
  intro n
  exact (lift_diff hf hG.1 (hu (φ n)).1 (hq (ψ (φ n))) hw.1).trans
    (add_le_add (hC _ (hq _)) le_rfl)

def BestPlane (F : H) (p : PlaneH) (v : LineH) :=
  ∀ (b : ℂ) (r : PlaneH) (q : LineH), Width b r → ‖q‖ = 1 →
    ‖⟪F,separatedInput r q⟫_ℂ‖^2 ≤ ‖⟪F,separatedInput p v⟫_ℂ‖^2

theorem PlaneLarge.attain (h : PlaneLarge F) (hf : ‖F‖ = 1) :
    ∃ (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), PlaneComponent F a p v c ∧ BestPlane F p v := by
  let S : Set ℝ := {x | ∃ (a : ℂ) (p : PlaneH) (v : LineH), Width a p ∧
    ‖v‖ = 1 ∧ ‖⟪F,separatedInput p v⟫_ℂ‖ = x}
  have hs : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,p,q,hp,hq,rfl⟩
    simpa only [hf,factor_norm,hp.1,hq,one_mul] using
      norm_inner_le_norm (𝕜 := ℂ) F (separatedInput p q)
  obtain ⟨b,r,w,hr,hw,hb⟩ := h
  have hmem : ‖⟪F,separatedInput r w⟫_ℂ‖ ∈ S := ⟨b,r,w,hr,hw,rfl⟩
  have hp : √(639/1000) < sSup S :=
    (Real.sqrt_lt (by norm_num) (norm_nonneg _)).mpr hb |>.trans_le (le_csSup hs hmem)
  obtain ⟨t,_,ht,htS⟩ := exists_seq_tendsto_sSup (nonempty_of_mem hmem) hs
  change ∀ n, ∃ (a : ℂ) (p : PlaneH) (v : LineH), Width a p ∧
    ‖v‖ = 1 ∧ ‖⟪F,separatedInput p v⟫_ℂ‖ = t n at htS
  choose a p q ha hq he using htS
  obtain ⟨d,G,hG,hmax⟩ := plane_limit hf ha hq ((sqrt_nonneg _).trans_lt hp)
    (by simpa only [he] using ht)
  have hex : ∃ v : LineH, ‖v‖ = 1 ∧ 639/1000 < ‖⟪F,separatedInput G v⟫_ℂ‖^2 := by
    by_contra! hn
    exact hp.not_ge (hmax _ fun v hv => (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (hn v hv))
  obtain ⟨v,hv,hh⟩ := hex
  obtain ⟨u,c,hc⟩ := hG.component hf hv hh
  have hbest := hmax ‖⟪F,separatedInput G u⟫_ℂ‖ (fun y hy =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hc.dominates hy))
  exact ⟨d,G,u,c,hc,fun j z x hj hx =>
    pow_le_pow_left₀ (norm_nonneg _) ((le_csSup hs ⟨j,z,x,hj,hx,rfl⟩).trans hbest) 2⟩

end Strichartz.Free.Gauss
