import UpTensorInverse

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

open Matrix

omit [IsGalois ℚ K] in
theorem prime_taps (h : ∀ i, IsUnit (M i)) (ha : ∀ j, A.Typed c.I (datum Φ j))
    (t : ℝ) (k : ℕ) :
    univ.sup (fun j => Read.tapMod (L:=L.series) (A:=A) c t k (wordForm M Φ j)) =
    univ.sup (fun j => Read.tapMod (L:=L.series) (A:=A) c t k (datum Φ j)) := by
  have ht (i) : A.Typed c.I (wordForm M Φ i) := datum_typed Φ ha _
  obtain ⟨U,hU⟩ := restore M Φ h
  apply le_antisymm
  · refine Read.le_iff.mpr fun W x hx => World.sees_finset_sup.mpr ⟨hx.assigns,?_⟩
    intro i _
    refine (World.sees_tapMod (ht i)).mpr ⟨hx.assigns,?_⟩
    refine datum_tap L c Φ (W:=W) (x:=x) ?_ _
    exact fun j => ((World.sees_tapMod (ha j)).mp
      ((World.sees_finset_sup.mp hx).2 j (mem_univ _))).2
  refine Read.le_iff.mpr fun W x hx => World.sees_finset_sup.mpr ⟨hx.assigns,?_⟩
  intro j _
  refine (World.sees_tapMod (ha j)).mpr ⟨hx.assigns,?_⟩
  simp_rw [hU]
  exact World.hasTapMod_pointwise_sum (s:=univ)
    (x:=fun i l w => U j i * wordForm M Φ i (x l w))
    (fun i _ => ((World.sees_tapMod (ht i)).mp
      ((World.sees_finset_sup.mp hx).2 i (mem_univ _))).2.mul_left _)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.prime_taps

