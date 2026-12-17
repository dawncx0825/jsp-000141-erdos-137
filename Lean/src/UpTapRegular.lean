import UpTapTrim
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

variable [IsGalois ℚ K] {α : Type} [Fintype α]

def Clears (v : FinPlace K) (S : Set (α → 𝓞 K)) : Prop :=
  ∀ y : α → 𝓞 K, liftRows (algebraMap (𝓞 K) K) y ∈ Submodule.span K
    (liftRows (algebraMap (𝓞 K) K) '' S) →
  ∀ n : ℕ, ∃ x ∈ Submodule.span (𝓞 K) S, ∃ z : α → 𝓞 K,
      y = x + (v.resPrime.val:𝓞 K)^n • z

theorem clears_cofinite {S : Set (α → 𝓞 K)} (hs : S.Finite) :
    ∀ᶠ v : FinPlace K in cofinite, Clears v S := by
  letI := hs.fintype
  let f : S × (K →ₐ[ℚ] ℂ) × α → ℝ := fun a => ‖a.2.1 (a.1.val a.2.2:K)‖
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hu => Set.Finite.preimage' hu fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ht).eventually
    (eventually_gt_atTop ((2*max 1 B)^(3^(Fintype.card α)*Module.finrank ℚ K)))] with v hv
  intro y hy
  exact Clear.reduce S y hy (le_max_left 1 B)
    (fun x hx w i => (hB (Set.mem_range_self (f:=f) (⟨x,hx⟩,w,i))).trans (le_max_right ..))
    v.resPrime.property hv

end
end Erdos137.Taps
#print axioms Erdos137.Taps.clears_cofinite
