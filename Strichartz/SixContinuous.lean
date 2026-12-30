module

public import Strichartz.SixLift
import all Strichartz.SixLift
public import Strichartz.SixProbeWave
import all Strichartz.SixProbeWave
public import Strichartz.SixRatio
import all Strichartz.SixRatio

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact continuous frame identities on the original plane. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six

def level (g : PlaneH) (i : Fin 4) (q : Params) :=
  ‖⟪g,family q.1 q.2 i⟫_ℂ‖^2

def U (g : PlaneH) := level g 0
def B (g : PlaneH) (q : Params) := level g 1 q + level g 2 q + level g 3 q

theorem probes (g : PlaneH) : ∀ᵐ q ∂nu, Nonempty (Curve g (U g q) (B g q)) := by
  filter_upwards [nu_positive] with q hq
  simp only [U,B,level,family_eq hq]
  exact wave_curve _ _ _

def momentTerm (g : PlaneH) (n : ℕ) (i : Fin 4) (q : Params) :=
  if i = 0 then (U g q)^(n+3) else ((n:ℝ)+3)*(U g q)^(n+2)*level g i q

theorem continuous_frame (g : PlaneH) (n : ℕ) (i : Fin 4) :
    Integrable (momentTerm g n i) nu ∧
      (∫ q, momentTerm g n i q ∂nu) = C g (n+3) / (((n:ℝ)+3)^2*(n+1)) := by
  obtain ⟨F,hF⟩ := embed_onto n g
  have he : (fun q : Params => ‖⟪test n q.1 q.2 i,F⟫_ℂ‖^2) =ᵐ[nu] momentTerm g n i := by
    filter_upwards [nu_positive] with q hq
    rw [← (embed n).inner_map_map,hF,embed_test n hq]
    have hi := test_project (insert_mem (n+2) hq q.2 i) ((stack (n+2)).pure g)
    rw [Pack.projected,Pack.P,hi,insert_squared,momentTerm]
    rw [show (↑(n+2:ℕ):ℝ)+1 = n+3 by push_cast; ring]
    rfl
  obtain ⟨hi,hj⟩ := test_frame n F i
  have hnorm : ‖F‖^2 = C g (n+3) := by
    rw [← (embed n).norm_map F,hF]
    rfl
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans (by rw [hj,hnorm])⟩

theorem ground_frame (g : PlaneH) (n : ℕ) :
    (∫ q, U g q ^ (n+3) ∂nu) = C g (n+3) / (((n:ℝ)+3)^2*(n+1)) := by
  simpa only [momentTerm,if_pos rfl,ite_true] using (continuous_frame g n 0).2

theorem tangent_frame (g : PlaneH) (n : ℕ) :
    ((n:ℝ)+3)*(∫ q, U g q ^ (n+2)*B g q ∂nu) = 3*(∫ q, U g q ^ (n+3) ∂nu) := by
  rw [← integral_const_mul,ground_frame]
  have h : (fun q => ((n:ℝ)+3)*(U g q ^ (n+2)*B g q)) =
      momentTerm g n 1 + momentTerm g n 2 + momentTerm g n 3 := by
    funext q
    simp only [momentTerm,B,Pi.add_apply,if_neg (by decide : (1:Fin 4) ≠ 0),
      if_neg (by decide : (2:Fin 4) ≠ 0),if_neg (by decide : (3:Fin 4) ≠ 0)]
    ring
  have h1 := continuous_frame g n 1
  have h2 := continuous_frame g n 2
  have h3 := continuous_frame g n 3
  rw [h,integral_add' (h1.1.add h2.1) h3.1,integral_add' h1.1 h2.1,h1.2,h2.2,h3.2]
  ring

theorem six_of_limits (h : Limits) : SixCopy := by
  intro g m hg hd hm
  have hc := compression h hg
  refine ⟨C g,hc,Params,inferInstance,nu,U g,B g,
    Frame.of_curves hd hm hc (probes g) ?_ ?_ ?_⟩
  · convert ground_frame g 2 using 1; norm_num
  · convert ground_frame g 3 using 1; norm_num
  · convert tangent_frame g 3 using 1; norm_num

end Strichartz.Free.Stability.Six
