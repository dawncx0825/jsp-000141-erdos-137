import ScalarFramePriorTiledStep
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}


variable {I : Type} [Fintype I] (s : Step v I)

theorem Step.lift_bound (d : s.Digit) (i) :
    (RingOfIntegers.basis K).equivFun (s.lift d) i ∈ Set.Ico 0 (v.resPrime.val : ℤ) := by
  let _ : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  exact ModO.rep_bound _ _ _

theorem test_allowed {P : Type} (m : P → 𝓞 K) (T : Finset P) (r : ℕ)
    (h : ∀ i ∈ T, m i ∣ (v.resPrime.val : 𝓞 K)) (hr : r = 0 ∨ ¬ v.resPrime.val ∣ r) :
    Allowed (∏ i ∈ T, m i) r := by
  rcases hr with rfl|hr
  · left
    refine ⟨rfl,Finset.prod_ne_zero_iff.mpr fun i hi => ?_⟩
    exact fun he => (show (v.resPrime.val : 𝓞 K) ≠ 0 by exact_mod_cast v.resPrime.property.ne_zero)
      (zero_dvd_iff.mp (he ▸ h i hi))
  have hp := v.resPrime.property.coprime_iff_not_dvd.mpr hr
  have hh : IsCoprime (v.resPrime.val : 𝓞 K) (r : 𝓞 K) := by
    simpa only [map_natCast] using hp.isCoprime.map (Int.castRingHom (𝓞 K))
  have hl : IsCoprime (∏ i ∈ T, m i) (r : 𝓞 K) :=
    IsCoprime.prod_left fun i hi => hh.of_isCoprime_of_dvd_left (h i hi)
  obtain ⟨u,w,he⟩ := hl
  right
  refine ⟨u,-w,?_⟩
  linear_combination he

theorem step_allowed {P : Type} {ix : P → Type} [∀ i, Fintype (ix i)]
    (S : ∀ i, Step v (ix i)) (T : Finset P) (r : ℕ)
    (hr : r = 0 ∨ ¬ v.resPrime.val ∣ r) :
    Allowed (∏ i ∈ T, (S i).factor) r :=
  test_allowed (fun i => (S i).factor) T r (fun i _ => (S i).factor_dvd) hr

end
end Erdos137.Scalar.Frame.Cold.Prior
