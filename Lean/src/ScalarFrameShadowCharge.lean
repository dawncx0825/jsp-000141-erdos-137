import ScalarFrameShadowBudget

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


theorem overhead_scale (c : Cut) (n a H R ℓ : ℝ) :
    overhead c n (a*H) R ℓ = a * overhead c n H R ℓ := by
  unfold overhead fee
  ring

def seed (c : Cut) (S : Type) (H : ℝ) :=
  c.J.mass * H * log (Nat.card (Fresh r ℓ S))

omit [Fintype J] in
theorem seed_scale (c : Cut) (S : Type) (a H : ℝ) :
    seed r ℓ c S (a*H) = a * seed r ℓ c S H := by unfold seed; ring

theorem lower (hH : 0 ≤ H) (V : Read L.series (fun _ => A)) :
    V.cost + Asymptotic.const L.U (seed r ℓ c S H) ≤
      (V.comap (fun _ => Prod.fst) ⊔ (tests b hf r ℓ H).read L).cost := by
  unfold seed
  rw [← Read.cost_tap_id_atom_up (L:=L.series) hH]
  refine Read.cost_decouple' le_sup_left (Read.tap (up H) (fun _ => f)) ?_
  exact (recover b hf r ℓ L).trans (sup_le_sup le_sup_right le_rfl)

theorem upper {R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j))
    (V : Read L.series (fun _ => A)) :
    (V.comap (fun _ => Prod.fst) ⊔ (tests b hf r ℓ H).read L).cost ≤
      V.cost + Asymptotic.const L.U (seed r ℓ c S H +
        overhead c (Nat.card (J × S)) H R ℓ) := by
  have hu := (cheap b hf r ℓ L hH hR hℓ hr hub hx).sup_left (V.left (fun _ =>
    Env.atom c.J (Fresh r ℓ S)))
  rw [sup_bot_eq] at hu
  have hv := hu.cost
  rw [Read.cost_left] at hv
  exact hv

end
end Erdos137.Scalar.Frame.Cold.Shadow
