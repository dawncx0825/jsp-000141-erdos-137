import ScalarFrameLive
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

/-- Only the first ρ layers rise above the prior. -/
def steps (ρ : α → ℕ) (d H : ℝ) (i : α) (j : ℕ) := if j < ρ i then H else d

theorem steps_eq (A : Finset α) (E : α → Band) (q : α → ℕ)
    (h : d ≤ H) (hq : ∀ i ∈ A, q i ≤ N) :
    income A E N (steps q d H) d =
      (H-d) * ∑ i ∈ A, (q i:ℝ) * (E i).len := by
  rw [income,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hf : (range N).filter (fun j => j < q i) = range (q i) := by
    ext j
    simp only [mem_filter,mem_range]
    have := hq i hi
    omega
  have hc : (∑ j ∈ range N, (E i).len * max (steps q d H i j - d) 0) =
      ∑ j ∈ range N, if j < q i then (E i).len * (H-d) else 0 := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j < q i <;> simp [steps,hj,max_eq_left (sub_nonneg.mpr h)]
  rw [hc,← sum_filter,hf,sum_const,card_range,nsmul_eq_mul]
  ring

theorem live_supply (hm : ∀ k ∈ U, m k ≤ b.shifts) (hN : 2*N ≤ b.n)
    (hq : ∀ k ∈ U, ∀ i ∈ S k, ρ k i ≤ N)
    (hd : 0 ≤ d)
    {x : W.Val (fun _ => 𝓞 K)} (hx : W.HasTapMod c d 0 x)
    (ha : ∀ k ∈ U, ∀ i ∈ S k, 0 < ρ k i →
      actual T W c (m k,σ k i) (C.rect (D k i) H) (ρ k i) x) :
    W.Supplies c ((tower T c.J C U m S σ D N (fun k => steps (ρ k) d H)).pull T.lit)
      (fun i w => modO _ (x i w)) := by
  have h₀ : W.Supplies c ⊥ (fun i w => modO (p.val^b.n) (x i w)) :=
    World.supplies_bot.mpr (World.has_tap.mpr ⟨hx.typed.map _,hx.floor.map _⟩)
  unfold tower Shifted.allLayers Shifted.bandLayers stack
  simp only [pull_finset_sup,World.supplies_finset_sup h₀]
  intro k hk i hi j _
  unfold steps
  split
  next hj =>
      refine World.Supplies.mono (ha k hk i hi (Nat.zero_le j |>.trans_lt hj))
        (pull_mono T.lit (jet_order T c.J (hm k hk) ?_ hj _))
      exact le_trans (Nat.mul_le_mul_left 2 (hq k hk i hi)) hN
  exact hx.hasResidue_exact
    ((T.ceil_jet c.J (m k,σ k i) (j+1) (C.wants (D:=D k i) hd).1).pull hd T.lit)

end
end Erdos137.Scalar.Frame.Cold
