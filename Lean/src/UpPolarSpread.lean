import UpPolarScatter
import UpPolarSweep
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
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]


open Cold
variable {X σ : Type} [Finite X] [Nonempty X] {A₀ : Env X} [Fintype σ] [Nonempty σ]
  {P₁ P₂ : σ → Read L.series (fun _ => A₀.prod A)}

variable {b : Budget v.resPrime} {P₀ : Prism v.resPrime K}
    (T : Jets.Frame L.series P₀ b) (C : Chart b κ R.envelope B)
    (d H : Word m → ℝ) (V : Read L.series (fun _ => A))
    (f : ∀ i, 𝓞 K →+ F i) {γ : Type} [Fintype γ] (E : γ × Fin n ≃ Word m)
    (U : Finset β)

omit [DecidableEq P] [IsGalois ℚ K] [Profiles] in
theorem zero_slot {w : ℕ} (A : Matrix (Fin w) (Fin w) (𝓞 K))
    (q : Fin w → ℕ) (hq : ∀ i, q i = 0) (i : Fin w) :
    pivotSum A (selectors K q) N i = 0 := by
  unfold pivotSum
  refine sum_eq_zero fun j _ => ?_
  have hh : selectors K q (j+1) = ∅ := by
    ext x
    exact ⟨fun ⟨i,_⟩ => by simpa [hq] using i.property,fun h => h.elim⟩
  have hs (z : ℕ) : fieldSpan (selectors K q (j+1)) ⊓ fieldSpan (initial A z) = ⊥ := by
    rw [hh,fieldSpan,Set.image_empty,Submodule.span_empty,bot_inf_eq]
  erw [hs,hs,sub_self]

def jetOk (P₁ P₂ : σ → Read L.series (fun _ => A₀.prod A))
    (i : Word m) (k : β) (a : α) (j : ℕ) (z : ℝ) :=
  Pool P₁ P₂ V (fun Z => ∀ W : World L.series, ∀ x, W.Sees Z x →
    (∀ y < i, W.HasTapMod c (H i) 0 (fun l w => wordForm M Φ y (x l w))) →
    actual T W c (R.shift k,emb v (R.τ k a)) (C.rect (R.D k a) (d i+z))
      (j+1) (fun l w => wordForm M Φ i (x l w)))

def gateOk (P₁ P₂ : σ → Read L.series (fun _ => A₀.prod A))
    (i : Word m) (u : ξ) (z : ℝ) :=
  Pool P₁ P₂ V (fun Z => ∀ W : World L.series, ∀ x, W.Sees Z x →
    (∀ j < i, W.HasTapMod c (H i) 0 (fun l w => wordForm M Φ j (x l w))) →
    W.Has (gate L.series c (d i+z) (F u))
      (fun l w => f u (wordForm M Φ i (x l w))))

local notation "Jet₀" => jetOk M R L c Φ T C d H V P₁ P₂
local notation "Gate₀" => gateOk M L c Φ F d H V f P₁ P₂

theorem spread_lanes (hU : U ⊆ R.U) (h0 : ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ i, R.q k a i = 0)
    (hH : ∀ i, d i ≤ H i) (x y : ℝ) (price : Word m → ℝ) (t : ℝ)
    (ht : ∀ i, H i = d i + t)
    (hjet : ∀ g, ∃ Δ : Fin n → β → α → ℕ → ℝ,
      (∀ i, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ z, 0 ≤ Δ i k a z ∧ d (E (g,i)) + Δ i k a z ≤ H (E (g,i))) ∧
      (∑ i, ∑ k ∈ U, gain (R.D k) (R.slots k) N (Δ i k)) = x ∧
      ∀ i, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ z, Jet₀ (E (g,i)) k a z (Δ i k a z))
    (hgate : ∀ g, ∃ δ : Fin n → ξ → ℝ,
      (∀ i u, 0 ≤ δ i u ∧ d (E (g,i)) + δ i u ≤ H (E (g,i))) ∧
      (∑ i, ∑ u, δ i u * Real.log (Nat.card (F u))) = y ∧
      ∀ i u, Gate₀ (E (g,i)) u (δ i u)) :
    ∃ (Δ : Word m → β → α → ℕ → ℝ) (δ : Word m → ξ → ℝ),
      (∀ i u, 0 ≤ δ i u ∧ d i + δ i u ≤ H i) ∧
      (∀ i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j < N, 0 ≤ Δ i k a j ∧ d i + Δ i k a j ≤ H i) ∧
      (∀ i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j < N,
        j < ⌊pivotSum (M (R.pos k)) (selectors K (R.q k a)) N (i (R.pos k))⌋₊ → Δ i k a j = 0) ∧
      (∀ i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j ∈ range N, Δ i k a j ≠ 0 → Jet₀ i k a j (Δ i k a j)) ∧
      (∀ i u, δ i u ≠ 0 → Gate₀ i u (δ i u)) ∧
      (∑ i, ((H i-d i)*price i -
        (∑ k ∈ R.U, gain (R.D k) (R.slots k) N (Δ i k)) -
        ∑ j, δ i j * Real.log (Nat.card (F j)))) =
          t * (∑ i, price i) - Fintype.card γ * (x+y) := by
  choose Δ hΔ hx hj using hjet
  choose δ hδ hy hg using hgate
  refine ⟨distribute E U Δ, scatter E δ,?_,?_,?_,?_,?_,
    sweep_tally E R.U U R.slots R.D Δ δ _ hU x y hx hy d H price t ht⟩
  · intro i u
    simpa only [scatter,Prod.mk.eta,Equiv.apply_symm_apply] using
      hδ (E.symm i).1 (E.symm i).2 u
  · intro i k _ a ha z _
    by_cases hk : k ∈ U
    · simpa only [distribute,ite_eq_left hk,Prod.mk.eta,Equiv.apply_symm_apply] using
        hΔ (E.symm i).1 (E.symm i).2 k hk a ha z
    simp [distribute,hk,hH i]
  · intro i k _ a ha z _ hz
    by_cases hk : k ∈ U
    · simp [zero_slot N _ _ (h0 k hk a ha)] at hz
    simp [distribute,hk]
  · intro i k _ a ha z _ hz
    by_cases hk : k ∈ U
    · simpa only [distribute,ite_eq_left hk,Prod.mk.eta,Equiv.apply_symm_apply] using
        hj (E.symm i).1 (E.symm i).2 k hk a ha z
    simp [distribute,hk] at hz
  intro i u _
  simpa only [scatter,Prod.mk.eta,Equiv.apply_symm_apply] using
    hg (E.symm i).1 (E.symm i).2 u

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.spread_lanes
