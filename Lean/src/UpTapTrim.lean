import UpTapEmit
import ScalarFrameLive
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

open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
variable {s : OAI.NumberTheory.Beal.Slot K} {t : ℝ} {j : ℕ}

set_option maxHeartbeats 700000 in
theorem trim {τ : Gal(K/ℚ)} {I : Sector} {D : Band}
    (h : Emits L W τ I D j t x) {k : ℕ} (hk : k ≤ j) :
    Emits L W τ I D k t x := by
  induction h generalizing k with
  | idle ht hf =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact .idle ht hf
  | tap hx => exact .tap hx
  | @leaf I D t x hx =>
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact .idle (Ready.typed (L:=L) (W:=W) (c:=.full I) (f:=Band.up D 0 t) (τ:=τ) (x:=x) hx) (Ready.floor (L:=L) (W:=W) (c:=.full I) (f:=Band.up D 0 t) (τ:=τ) (x:=x) hx)
    obtain rfl : k = 1 := by omega
    exact .leaf hx
  | add _ _ ih jh => exact .add (ih hk) (jh hk)
  | smul _ z ih => exact .smul (ih hk) z
  | @gate a D j l t n x y z hx hy hz hc ih jh =>
    have h₁ : k-min k j ≤ l := by omega
    have h₂ := Emits.gate (a:=a) (D:=D) (j:=min k j) (l:=k-min k j) (t:=t)
      (x:=x) (y:=y) (fun i => ih i (min_le_right ..)) (fun i => jh i h₁) hz hc
    rwa [Nat.add_sub_of_le (min_le_left ..)] at h₂

variable {α : Type} (Φ : (α → 𝓞 K) →ₗ[𝓞 K] (W.Val (fun _ => 𝓞 K)))

theorem Feed.span {S : Set (α → 𝓞 K)} {y : α → 𝓞 K}
    (h : ∀ n : ℕ, ∃ x ∈ Submodule.span (𝓞 K) S, ∃ z : α → 𝓞 K,
      y = x + (v.resPrime.val:𝓞 K)^n • z)
    (hs : ∀ x ∈ S, Feed W c s j t (Φ x))
    (hy : ∀ x ∈ S, W.Typed c.I (Φ x) ∧ W.At 0 (Φ x)) :
    Feed W c s j t (Φ y) := by
  intro P b T r hn g hg
  obtain ⟨x,hx,z,he⟩ := h b.n
  have hA : actual T W c (0,emb v s.σ) g j (Φ y) :=
    actual_span T Φ (fun a ha => Jets.Frame.supply_lit (hy a ha).1 (hy a ha).2
      (hs a ha T r hn g hg)) hx he
  exact World.Supplies.image hA

end
end Erdos137.Taps
#print axioms Erdos137.Taps.trim
#print axioms Erdos137.Taps.Feed.span
