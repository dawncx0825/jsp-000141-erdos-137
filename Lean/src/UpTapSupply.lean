import UpTapTransfer
import UpTapCheap
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
namespace Bundle
variable {X : Type} {A : Env X} (Y : Bundle K I A)
  {J : Type} [Fintype J] (D' : Gal(K/ℚ) → J → Band)
  (M : Gal(K/ℚ) → J → Matrix I I K)
  {d : ℝ} (hd : 0 ≤ d) (hk : 0 < κ)

open Erdos364.Relative
variable [Finite X] [Nonempty X]
theorem supplies [DecidableEq I] [IsGalois ℚ K] [JetAPI K] [Profiles]
    (P : WindowPrice.System K) (p : Nat.Primes)
    (h : ∀ σ j, (M σ j).det ≠ 0)
    (hc : ∀ σ, Neutral.OrbitCover (Fintype.card Gal(K/ℚ)) p (D' σ)) :
    Y.supplied P p ((Y.star D' M hd).test hk) := by
  rw [Y.star_eq]
  refine ⟨J,inferInstance,fun σ j => (D' σ j).scale κ hk,fun σ => (hc σ).scale hk,?_⟩
  intro L k
  exact Y.covered _ M _ _ h k

theorem supplies_mono [IsGalois ℚ K] [JetAPI K] [Profiles]
    {P : WindowPrice.System K} {p : Nat.Primes}
    {U V : Test K A} (h : Y.supplied P p U) (hle : U ≤ V) :
    Y.supplied P p V := by
  obtain ⟨J,inst,D,hc,hw⟩ := h
  refine ⟨J,inst,D,hc,fun L k W x hx => ?_⟩
  obtain ⟨u,rfl⟩ := exists_add_of_le hle
  rw [Test.read_add, World.sees_sup] at hx
  exact hw L k W x hx.1

theorem pure (d : ℝ) : (Y.taps d).Pure := by
  unfold taps
  refine sum_induction _ (fun t : Test K A => t.Pure) (fun _ _ h₁ h₂ =>
    (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  simp [Test.Pure,Test.tap]

theorem scaled_taps {a : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) a) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) a ↔
      ∀ k, W.HasTapMod Y.cut (r * Y.top) 0 (Y.values a k) := by
  simp only [taps, map_sum, Test.tap, Test.scale_run, sub_zero, Test.read_sum,
    World.sees_finset_sup,Test.read_run,Cmd.read,Tap.sees_read,ha,true_and,mem_univ,forall_true_left]
  rfl

theorem scaled [L.WindowLaws] (r : ℝ) (h : ∀ σ j i k, v.abv (M σ j i k) ≤ 1) :
    (((Y.star D' M hd).test hk).scale r).read L ≤ ((Y.taps 0).scale r).read L := by
  rw [Y.star_eq]
  refine Read.le_iff.mpr fun W x hx => ?_
  simp only [tests, map_sum, Test.win, Test.scale_run]
  exact (Y.seen _ _ _ _ hx.assigns (r*Y.top)).mpr fun σ j l =>
    plain σ _ ((Y.scaled_taps hx.assigns r).mp hx) (.inr (h σ j l))

end Bundle
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Bundle.supplies
#print axioms Erdos137.Taps.Bundle.supplies_mono
#print axioms Erdos137.Taps.Bundle.scaled
