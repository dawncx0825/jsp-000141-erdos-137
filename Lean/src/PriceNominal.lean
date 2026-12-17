import PriceLogMarks
import PriceIntegrated
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up Real Erdos137.Relative
open Erdos137.Scalar Erdos137.Scalar.Frame OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  (v : FinPlace E) (N X : ℕ) {t : ℝ} (U : Whole m k → Actual E)

def panelMass (top : Option (Whole m k) → ℝ) :=
  (∑ i, galLog 1 t (U i) * top (some i)) +
    (2*(N:ℝ)+1) * galLog 1 X (traceRow (E:=E) (2*N)) * top none

set_option maxHeartbeats 1200000 in
theorem mesh_nominal (hX : 9 ≤ (X:ℝ)) (a : Mesh t) (b : Mesh X) (p : Mesh v.resPrime.val) {r : ℕ}
    (hr : 3 ≤ r) (hd : Nat.log v.resPrime.val ⌊t⌋₊ ≤ r)
    (hd' : Nat.log v.resPrime.val ⌊(X:ℝ)⌋₊ ≤ r)
    (ha : ∀ x ∈ anchors a r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ p.s)
    (hb : ∀ x ∈ anchors b r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ p.s)
    (hk : ∀ i σ, knots 1 t (U i σ) ⊆ a.s)
    (hk' : ∀ σ, knots 1 X (traceRow (E:=E) (2*N) σ) ⊆ b.s)
    (hn : ∀ i σ u, 0 < u → (cutVal t σ u (U i) : ℝ) = observe t (U i) σ u)
    (τ : ↥p.s → ℝ) (ht₀ : ∀ l, 0 < τ l) (ht₁ : ∀ l, τ l ≤ 1)
    (ht : ∀ l, τ l ∈ Set.Ioo (1/(p.band l).hi) (1/(p.band l).lo))
    (top : Option (Whole m k) → ℝ) :
    (∑ l, nominal v U r t p.band τ
      (fun i => principalOrder hF v N X (ht₀ i) (ht₁ i)) top l) =
        panelMass (t:=t) N X U top := by
  have h₁ := mesh_galLog v b p hb _ hk' (fun σ u hu => by
    rw [cutVal,trace_observe _ _ _ _ hu,Nat.floor_natCast]) hd' τ ht
  have h₂ (i) := mesh_galLog v a p ha (U i) (hk i) (hn i) hd τ ht
  simp only [nominal,scalarMass,principal_total hF v hr N X hX,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_add,sum_add_distrib,panelMass]
  congr 1
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← h₂ i,sum_mul]
    exact sum_congr rfl fun l _ => by ring
  rw [← h₁,mul_sum,sum_mul]
  exact sum_congr rfl fun l _ => by ring
end
end Erdos137.Price
#print axioms Erdos137.Price.mesh_nominal
