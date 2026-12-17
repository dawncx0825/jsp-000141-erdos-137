import OAI.NumberTheory.Beal.WindowPrice.Sees
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.SectorTap.Casting

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {K X J S : Type} [Field K] [NumberField K]
  [Finite X] [Nonempty X] [Fintype J] [Finite S]
  {A : Env X} {c : Cut} {f : X → J → 𝓞 K}
  (b : Module.Basis S ℤ (𝓞 K)) (hf : A.Typed c.I f)
  (r : J → ℝ) (ℓ : ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {H : ℝ}


abbrev Fresh (S : Type) := Box S (fun j => r j + ℓ + ℓ + ℓ)

abbrev ambient (A : Env X) (c : Cut) (S : Type) :=
  A.prod (Env.atom c.J (Fresh r ℓ S))

def raw (f : X → J → 𝓞 K) (j : J) (z : X × Fresh r ℓ S) :=
  f z.1 j - z.2.val b j

include hf in
omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] in
theorem raw_typed (j : J) :
    (ambient r ℓ A c S).Typed c.I (raw b r ℓ f j) := by
  intro z z' h
  simp only [raw,hf h.1,h.2 c.le]

def tests (h : ℝ) : Test K (ambient r ℓ A c S) :=
  ∑ j, Test.tap ⟨c,raw b r ℓ f j,raw_typed b hf r ℓ j,0⟩ h

omit [NumberField K] [Finite X] [Nonempty X] in
theorem tests_taps (h : ℝ) : (tests b hf r ℓ h).Taps := by simp [tests,Test.Taps]

omit [Nonempty X] in
theorem tests_fee (h : ℝ) : (tests b hf r ℓ h).fee = 0 :=
  (tests_taps b hf r ℓ h).fee

omit [NumberField K] [Finite X] [Nonempty X] in
theorem scaled (a h : ℝ) : (tests b hf r ℓ h).scale a = tests b hf r ℓ (a*h) := by
  simp [tests,Test.tap]

theorem see {W : World L.series} {z : W.Val (fun _ => X × Fresh r ℓ S)} :
    W.Sees ((tests b hf r ℓ H).read L) z ↔ W.Assigns (fun _ => ambient r ℓ A c S) z ∧
      ∀ j, W.HasTapMod c H 0 (fun i w => raw b r ℓ f j (z i w)) := by
  simp only [tests,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    mem_univ,forall_true_left]
  exact ⟨fun h => ⟨h.1,fun i => (h.2 i).2⟩,fun h => ⟨h.1,fun i => ⟨h.1,h.2 i⟩⟩⟩


end
end Erdos137.Scalar.Frame.Cold.Shadow
