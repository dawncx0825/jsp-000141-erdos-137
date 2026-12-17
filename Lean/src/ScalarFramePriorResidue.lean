import ScalarFramePriorSplitCheck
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

omit [Finite X] [Nonempty X] in
theorem Track.mult_le (u : Track K A) (hb : u.mult ∣ (v.resPrime.val : 𝓞 K)) :
    -log (v.abv u.mult) ≤ log v.resPrime.val := by
  obtain ⟨b,hb⟩ := hb
  have h : (v.resPrime.val:ℝ)⁻¹ ≤ v.abv u.mult := by
    rw [← v.abv_resPrime,← map_natCast (algebraMap (𝓞 K) K),hb,map_mul,map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)
  have hp := log_le_log (inv_pos.mpr (show 0 < (v.resPrime.val:ℝ) by exact_mod_cast v.resPrime.property.pos)) h
  rw [log_inv] at hp
  linarith

namespace DigitLabel
variable {n : ℕ} (he : v.e = 1) (hf : v.f = 1) (hx : A.Typed J x)
  (B : Fin n → Band)
  (cover : ∀ r : ℝ, 0 < r → ∃ (i : Fin n) (m : ℤ), (v.resPrime.val : ℝ)^m * r ∈ B i)
  (low : ∀ i, t * (B i).hi ≤ κ * log v.resPrime.val)

def atSplit : DigitLabel v κ t A where
  sector := J
  x := x
  typed := hx
  a := representative hf ∘ x
  tag := hx.post _
  fixed := by
    intro σ y
    simp [representative]
    exact map_natCast (MulSemiringAction.toRingHom _ _ σ) _
  close := fun y => representative_close he hf _
  n := n
  band := B
  cover := cover
  low := low

omit [Finite X] [Nonempty X] in
theorem split_value (i j : X) :
    (atSplit he hf hx B cover low).value i = (atSplit he hf hx B cover low).value j ↔
      Ideal.Quotient.mk v.asIdeal (x i) = Ideal.Quotient.mk v.asIdeal (x j) := by
  change modO v.resPrime.val (representative hf (x i)) =
    modO v.resPrime.val (representative hf (x j)) ↔ _
  constructor
  · intro h
    rw [← sub_eq_zero,← map_sub,modO_eq_zero] at h
    rw [← representative_eq hf (x i),← representative_eq hf (x j)]
    apply Ideal.Quotient.eq.mpr
    obtain ⟨d,hd⟩ := h
    rw [hd]
    exact v.asIdeal.mul_mem_right _ v.resPrime_mem
  · intro h
    exact congrArg (fun u => modO v.resPrime.val ((red_onto hf u).choose.val:𝓞 K)) h

end DigitLabel

end
end Erdos137.Scalar.Frame.Cold.Prior
