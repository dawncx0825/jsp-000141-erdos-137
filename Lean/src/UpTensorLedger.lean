import UpTensorJet
import ScalarFramePhysicalSweep
import ScalarFramePadTotal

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

/-- One cluster per disjoint band. Each cluster only needs one factor's pivots. -/
structure Ledger (K P α β : Type) [Field K] [NumberField K] (m : P → ℕ) where
  U : Finset β
  cluster : β → Band
  envelope : Band
  bound : ∀ k ∈ U, cluster k ≤ envelope
  sep : (U : Set β).Pairwise fun k l => Disjoint (cluster k : Set ℝ) (cluster l : Set ℝ)
  slots : β → Finset α
  pos : β → P
  D : β → α → Band
  inside : ∀ k ∈ U, ∀ a ∈ slots k, D k a ≤ cluster k
  τ : β → α → Gal(K/ℚ)
  apart : ∀ k ∈ U, (slots k : Set α).Pairwise fun a l => τ k a = τ k l →
    Disjoint (D k a : Set ℝ) (D k l : Set ℝ)
  shift : β → ℕ
  q : ∀ k, α → Fin (m (pos k)) → ℕ

variable (R : Ledger K P α β m) (N : ℕ)
def deduction (j : Fin n) :=
  ∑ k ∈ R.U, ∑ a ∈ R.slots k,
    pivotSum (M (R.pos k)) (selectors K (R.q k a)) N (e j (R.pos k)) * (R.D k a).len

variable [IsGalois ℚ K] {v : FinPlace K} {B : ℝ}
structure Sound (v : FinPlace K) (B : ℝ) : Prop where
  unit : ∀ i, IsUnit (M i)
  basic : 1 ≤ B
  small : ∀ i k (σ : K →ₐ[ℚ] ℂ) l, ‖σ (M i k l:K)‖ ≤ B
  prime : ∀ i, (2*B)^(3^(m i)*Module.finrank ℚ K) < v.resPrime.val
  disc : v.abv (discr K) = 1
  short : R.envelope.hi ≤ v.resPrime.val * R.envelope.lo
  order : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N

omit [DecidableEq P] [Fintype P] in
theorem deduction_eq (h : Sound M R N v B) (j : Fin n) :
    deduction M e R N j = ∑ k ∈ R.U, ∑ a ∈ R.slots k,
      (extent M e j (R.pos k) (R.q k a) N : ℝ) * (R.D k a).len := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => congrArg (· * (R.D k a).len) ?_
  exact (extent_spec M e j (R.pos k) (R.q k a) N (p:=v.resPrime)
    (h.unit _) h.basic (h.small _) (h.prime _) 0).2.1

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.deduction_eq
