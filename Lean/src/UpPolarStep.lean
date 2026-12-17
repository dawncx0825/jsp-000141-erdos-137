import ScalarFrameLiveSteps

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {d : ℝ}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (c : Cut)
variable {κ H : ℝ} {B : Band} (C : Chart b κ B H)
  {α β : Type} (U : Finset β) (m : β → ℕ) (E : β → Band)
  (S : β → Finset α) (σ : β → α → K →+* ℂ_[p]) (D : β → α → Band)
  (N : ℕ) (ρ : β → α → ℕ)



def gain (E : α → Band) (S : Finset α) (N : ℕ) (Δ : α → ℕ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ range N, (E i).len * Δ i j

def lifted (q : α → ℕ) (d H : ℝ) (Δ : α → ℕ → ℝ) (i : α) (j : ℕ) :=
  steps q d H i j + Δ i j

theorem income_lift (E : α → Band) (S : Finset α) (q : α → ℕ)
    (Δ : α → ℕ → ℝ) (hΔ : ∀ i ∈ S, ∀ j < N, 0 ≤ Δ i j)
    (hd : d ≤ H) (hq : ∀ i ∈ S, q i ≤ N) :
    income S E N (lifted q d H Δ) d =
      (H-d) * (∑ i ∈ S, (q i:ℝ)*(E i).len) + gain E S N Δ := by
  rw [← steps_eq N S E q hd hq,income,income,gain,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hb : d ≤ steps q d H i j := by unfold steps; split <;> first | assumption | exact le_rfl
  have ha : d ≤ lifted q d H Δ i j := le_add_of_le_of_nonneg hb (hΔ i hi j (mem_range.mp hj))
  rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb),lifted]
  ring

end
end Erdos137.Scalar.Frame.Cold
#print axioms Erdos137.Scalar.Frame.Cold.income_lift
