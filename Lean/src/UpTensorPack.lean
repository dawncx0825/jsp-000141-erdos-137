import UpTensorBare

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

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)

include ha in
theorem pack_typed (u : Fin b) (j : Word m) : A.Typed (c u).I (wordForm M (Φ u) j) :=
  (datum_typed (Φ u) (ha u) (fun a => ∏ i, M i (j i) (a i))).mono (c u).le

def pack (H : Word m → ℝ) :=
  batch c (fun u => wordForm M (Φ u))
    (pack_typed M c Φ ha) T H

theorem pack_pure (ht : T.Pure) (H : Word m → ℝ) :
    (pack M c Φ ha T H).Pure := by
  unfold pack batch
  refine (Test.all_add ..).mpr ⟨ht,?_⟩
  refine sum_induction _ (fun t : Test K A => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  intro u _
  refine sum_induction _ (fun t : Test K A => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  simp [Test.Pure,Test.tap]

variable [Nonempty (Word m)] {κ : ℝ} (L : ScaledModel v κ)

theorem pack_sees (H : Word m → ℝ) {W : World L.series} {x : W.Val (fun _ => Y)}
    (h : W.Sees ((pack M c Φ ha T H).read L) x) :
    W.Sees (T.read L) x ∧ ∀ u j, W.HasTapMod (c u) (H j) 0
      (fun i w => wordForm M (Φ u) j (x i w)) := by
  unfold pack at h
  rw [batch_read,World.sees_sup] at h
  refine ⟨h.1,fun u j => ?_⟩
  have hs := (World.sees_finset_sup.mp h.2).2 u (mem_univ _)
  have hj := (World.sees_finset_sup.mp hs).2 j (mem_univ _)
  have ht : A.Typed (c u).I (wordForm M (Φ u) j) := (datum_typed (Φ u) (ha u) _).mono (c u).le
  exact ((World.sees_tapMod ht).mp hj).2

theorem pack_mono : Monotone (fun H => W₀.C.cost (pack M c Φ ha T H)) := by
  intro d H h
  refine W₀.C_transfer.cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hs,hb⟩ := pack_sees M c Φ ha T L H hx
  unfold pack
  rw [batch_read,World.sees_sup]
  refine ⟨hs,World.sees_finset_sup.mpr ⟨hx.assigns,fun u _ =>
    World.sees_finset_sup.mpr ⟨hx.assigns,fun j _ => ?_⟩⟩⟩
  have ht : A.Typed (c u).I (wordForm M (Φ u) j) := (datum_typed (Φ u) (ha u) _).mono (c u).le
  exact (World.sees_tapMod ht).mpr ⟨hx.assigns,(hb u j).mono (h j)⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pack_pure
#print axioms Erdos137.Calibration.pack_mono

