import UpPolarStep
import ScalarFrameCutLower

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Polar
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {K : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {κ H : ℝ} {B : Band} (C : Chart b κ B H)
  {α β : Type} (U : Finset β) (m : β → ℕ)
  (S : β → Finset α) (σ : β → α → K →+* ℂ_[p]) (D : β → α → Band)
  (N : ℕ) (ρ : β → α → ℕ) {d : ℝ}

variable (Δ : β → α → ℕ → ℝ)
theorem lifted_supply (hm : ∀ k ∈ U, m k ≤ b.shifts) (hN : 2*N ≤ b.n)
    (hq : ∀ k ∈ U, ∀ i ∈ S k, ρ k i ≤ N)
    (hd : 0 ≤ d)
    {x : W.Val (fun _ => 𝓞 K)} (hx : W.HasTapMod c d 0 x)
    (ha : ∀ k ∈ U, ∀ i ∈ S k, 0 < ρ k i →
      actual T W c (m k,σ k i) (C.rect (D k i) H) (ρ k i) x)
    (hz : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, j < ρ k i → Δ k i j = 0)
    (he : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, Δ k i j ≠ 0 →
      actual T W c (m k,σ k i) (C.rect (D k i) (d+Δ k i j)) (j+1) x) :
    W.Supplies c ((tower T c.J C U m S σ D N (fun k => lifted (ρ k) d H (Δ k))).pull T.lit)
      (fun i w => modO _ (x i w)) := by
  have h₀ : W.Supplies c ⊥ (fun i w => modO (p.val^b.n) (x i w)) :=
    World.supplies_bot.mpr (World.has_tap.mpr ⟨hx.typed.map _,hx.floor.map _⟩)
  unfold tower Shifted.allLayers Shifted.bandLayers stack
  simp only [pull_finset_sup,World.supplies_finset_sup h₀]
  intro k hk i hi j hj'
  have hjN := mem_range.mp hj'
  unfold lifted steps
  split
  next hj =>
      rw [hz k hk i hi j hjN hj,add_zero]
      refine World.Supplies.mono (ha k hk i hi (Nat.zero_le j |>.trans_lt hj))
        (pull_mono T.lit (jet_order T c.J (hm k hk) ?_ hj _))
      exact le_trans (Nat.mul_le_mul_left 2 (hq k hk i hi)) hN
  by_cases hh : Δ k i j = 0
  · rw [hh,add_zero]
    exact hx.hasResidue_exact
      ((T.ceil_jet c.J (m k,σ k i) (j+1) (C.wants (D:=D k i) hd).1).pull hd T.lit)

  exact he k hk i hi j hjN hh
end
end Erdos137.Scalar.Frame.Cold
#print axioms Erdos137.Scalar.Frame.Cold.lifted_supply

