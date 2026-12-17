import ScalarFrameShadowCharge
import OAI.NumberTheory.Beal.WindowPrice.Local

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {A : Env X} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {a : ℝ} {W : World L.series}


structure Stage (K : Type) [Field K] [NumberField K] (A : Env X) where
  Y : Type
  [fin : Finite Y]
  [ne : Nonempty Y]
  env : Env Y
  proj : Y → X
  loc : env.Local A proj
  aux : Test K env
  taps : aux.Taps
  base : ℝ
  err : ℝ
  extn : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {a : ℝ}, 0 ≤ a →
    Extension A proj ((aux.scale a).read L) (a*err)
  balance : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {a : ℝ}, 0 ≤ a →
    ∀ V : Read L.series (fun _ => A),
    V.cost + Asymptotic.const L.U (a*base) ≤
      (V.comap (fun _ => proj) ⊔ (aux.scale a).read L).cost ∧
    (V.comap (fun _ => proj) ⊔ (aux.scale a).read L).cost ≤
      V.cost + Asymptotic.const L.U (a*(base+err))

attribute [instance] Stage.fin Stage.ne

namespace Stage
variable (P : Stage K A) (Q : Stage K P.env)

theorem free : P.aux.fee = 0 := P.taps.fee

def start (K : Type) [Field K] [NumberField K] (A : Env X) : Stage K A where
  Y := X
  env := A
  proj := id
  loc := Env.local_id
  aux := 0
  taps := Test.all_zero _
  base := 0
  err := 0
  extn L _ _ := by
    simp only [map_zero,Test.read_zero,mul_zero]
    refine ⟨Env.local_id,fun h => ?_,fun h => ?_⟩ <;> simpa [Read.comap_id] using h
  balance L _ _ V := by simp [Read.comap_id]

variable {J S : Type} [Fintype J] [Finite S] {c : Cut} {f : X → J → 𝓞 K}
  (b : Module.Basis S ℤ (𝓞 K)) (hf : A.Typed c.I f) (r : J → ℝ) (ℓ : ℝ)
  {H R : ℝ}

def box (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) : Stage K A where
  Y := X × Fresh r ℓ S
  env := ambient r ℓ A c S
  proj := Prod.fst
  loc := Env.local_fst
  aux := tests b hf r ℓ H
  taps := tests_taps b hf r ℓ H
  base := seed r ℓ c S H
  err := overhead c (Nat.card (J × S)) H R ℓ
  extn L _ ha := by
    rw [scaled,← overhead_scale]
    exact extend b hf r ℓ L (mul_nonneg ha hH) hR hℓ hr hub hx
  balance L _ ha V := by
    rw [scaled,mul_add,← seed_scale,← overhead_scale]
    exact ⟨lower b hf r ℓ L (mul_nonneg ha hH) V,
      upper b hf r ℓ L (mul_nonneg ha hH) hR hℓ hr hub hx V⟩

end Stage

end
end Erdos137.Scalar.Frame.Cold.Shadow
