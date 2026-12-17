import ScalarFrameTree
import ScalarFrameLive

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {P : Prism v.resPrime K} {b : Budget v.resPrime}
  {T : Jets.Frame L.series P b} {τ : Gal(K/ℚ)}
  {m : ℕ} {I : Sector} {D : Band} {t : ℝ}
  {x : W.Val (fun _ => 𝓞 K)} {j : ℕ} {g : Strip b} [Profiles]

set_option maxHeartbeats 480000 in
theorem Emits.has (r : Ready T) (hm : m ≤ b.shifts) (ht : 0 ≤ t) (hj : 2*j ≤ b.n)
    (h : Emits L W τ I D j t x) (hg : g.Wants (freq v κ m) D t) :
    W.Has (T.jet I (m,emb v τ) j g).raw (T.push W x) := by
  induction h generalizing g with
  | idle hx hf =>
    rw [T.jet_zero _ (s:=(m,emb v τ)) hm]
    exact World.has_tap.mpr ⟨hx.map (fun i => T.global i),hf.map (fun i => T.global i)⟩
  | @tap I D j t x hx =>
    exact World.supplies_full.mp (Jets.Frame.supply_exact (T:=T) (T.ceil_jet I (m,emb v τ) j hg.1) hx)
  | leaf hx =>
    exact World.supplies_full.mp (r.of_realizesProfile hm hx (Band.window_up ..) hg.le)
  | add _ _ ih jh =>
    rw [map_add]
    exact (ih ht hj hg).add (jh ht hj hg)
  | @smul I D j t x _ z ih =>
    exact World.supplies_full.mp (Jets.Frame.supply_smul (T:=T) (c:=.full I) (W:=W) (x:=x) (A:=T.jet I (m,emb v τ) j g) (T.stable_jet I (m,emb v τ) j g)
      (World.supplies_full.mpr (ih ht hj hg)) z)
  | @gate a D j l t n x y z hx hy hz hc ih jh =>
    have ht' : 0 ≤ 3*t := by positivity
    have hq : 0 < freq v κ m := freq_pos r.pos
    have hw := leaf_request b hq a D ht'
    have hr : t ≤ (1-a.η)/2 * (3*t) := by
      nlinarith [mul_le_mul_of_nonneg_right a.small ht]
    refine gate_emit (T:=T) (a:=a) (τ:=τ) (j:=j) (l:=l) (x:=x) (y:=y) (z:=z)
      (f:=Strip.leaf b hq a D (3*t)) (g:=Strip.leaf b hq a D (3*t)) hm hj ?_ ?_ hg.1 (fun i => ih i ht' (by omega) hw)
      (fun i => jh i ht' (by omega) hw) hz hc
    · exact hg.gate (by simpa using hr) (Strip.lit_leaf hq ht') Strip.lit_bot
    exact hg.gate (by simpa using hr) Strip.lit_bot (Strip.lit_leaf hq ht')

theorem Emits.actual (r : Ready T) (hm : m ≤ b.shifts) (ht : 0 ≤ t) (hj : 2*j ≤ b.n)
    (h : Emits L W τ I D j t x) (hg : g.Wants (freq v κ m) D t)
    (hx : W.Typed I x) (hf : W.At 0 x) :
    Polar.actual T W (.full I) (m,emb v τ) g j x :=
  Jets.Frame.supply_lit (T:=T) (c:=.full I) (A:=T.jet I (m,emb v τ) j g) hx hf (World.supplies_full.mpr (h.has r hm ht hj hg))

end
end Erdos137.Scalar.Frame.Cold
