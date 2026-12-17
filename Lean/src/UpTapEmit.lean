import UpTapGenerator
import ScalarFrameTreeSupply
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField Profile ProbeCalculus.BProbe
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Jets.Frame L.series P b} {x : W.Val (fun _ => 𝓞 K)}
variable {c : Cut} {f : ℝ → ℝ}

open Erdos137.Scalar.Frame.Cold
variable [Profiles] [IsGalois ℚ K] {s : OAI.NumberTheory.Beal.Slot K}
  {j : ℕ} {t : ℝ} {y : W.Val (fun _ => 𝓞 K)}

theorem Feed.of_emit (ht : 0 ≤ t) (h : Emits L W s.σ c.J s.band j t x) :
    Feed W c s j t x := by
  intro P b T r hn g hg
  have h₁ := h.has r (Nat.zero_le _) ht hn hg
  have hb := World.has_res (x:=T.push W x)
    (P:=(T.jet c.J (0,emb v s.σ) j g).raw.focus c.I 0) c.le
  rw [Probe.res_focus _ _ c.le] at hb
  exact (hb.mp h₁).2

theorem Feed.of_tap (h : W.HasTapMod c t 0 x) :
    Feed W c s j t x := by
  intro P b T r hn g hg
  exact Jets.Frame.supply_exact (T.ceil_jet c.J (0,emb v s.σ) j hg.1) h

theorem Feed.add (hx : Feed W c s j t x) (hy : Feed W c s j t y) :
    Feed W c s j t (x+y) := by
  intro P b T r hn g hg
  rw [map_add]
  exact (hx T r hn g hg).add (hy T r hn g hg)

theorem Feed.mul (hx : Feed W c s j t x) (z : 𝓞 K) :
    Feed W c s j t (z • x) := by
  intro P b T r hn g hg
  exact Jets.Frame.supply_smul (T.stable_jet c.J (0,emb v s.σ) j g) (hx T r hn g hg) z

theorem Feed.sub (hx : Feed W c s j t x) (hy : Feed W c s j t y) :
    Feed W c s j t (x-y) := by
  rw [sub_eq_add_neg,← one_smul (𝓞 K) y,← neg_smul]
  exact hx.add (hy.mul (-1))

theorem Feed.lower (hx : Feed W c s j t x) {u : ℝ} (hu : u ≤ t) :
    Feed W c s j u x := by
  intro P b T r hn g hg
  exact hx T r hn g ⟨fun w hw => (hg.1 w hw).trans hu,hg.2⟩

end
end Erdos137.Taps
#print axioms Erdos137.Taps.Feed.of_emit
#print axioms Erdos137.Taps.Feed.of_tap
#print axioms Erdos137.Taps.Feed.sub
#print axioms Erdos137.Taps.Feed.lower
