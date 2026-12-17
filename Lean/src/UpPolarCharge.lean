import UpPolarLifted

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


variable {ξ : Type} [Fintype ξ] (F : ξ → Type)
    [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

variable [Fact (¬ CountableInterFilter u.toFilter)]

variable (Δ : β → α → ℕ → ℝ)
theorem lift_charge
    (hm : ∀ k ∈ U, m k ≤ b.shifts) (hn : 1 ≤ N) (hN : 2*N ≤ b.n)
    (hE : ∀ k ∈ U, E k ≤ B)
    (hD : ∀ k ∈ U, ∀ i ∈ S k, D k i ≤ E k)
    (hq : ∀ k ∈ U, ∀ i ∈ S k, ρ k i ≤ N)
    (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hs : (U : Set β).Pairwise fun k l => Disjoint (E k : Set ℝ) (E l : Set ℝ))
    (hd : ∀ k ∈ U, (S k : Set α).Pairwise fun i l => σ k i = σ k l →
      Disjoint (D k i : Set ℝ) (D k l : Set ℝ))
    (hd₀ : 0 ≤ d)
    (hH : d ≤ H) (δ : ξ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ d + δ i ≤ H)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (p.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L (fun _ => A)) (a : Y → 𝓞 K) (ha : A.Typed c.I a)
    {k : ℕ} (hk : k.Coprime (Nat.card (ModO K (p.val^b.n) × (∀ i, F i))))
    (hb : ∀ W : World L, ∀ x, W.Sees V x →
      W.HasTapMod c d 0 (fun i w => a (x i w)))
    (hj : ∀ W : World L, ∀ x, W.Sees V x →
      ∀ k ∈ U, ∀ i ∈ S k, 0 < ρ k i →
      Polar.actual T W c (m k,σ k i) (C.rect (D k i) H) (ρ k i) (fun l w => a (x l w)))
    (hΔ : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, 0 ≤ Δ k i j ∧ d + Δ k i j ≤ H)
    (hz : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, j < ρ k i → Δ k i j = 0)
    (he : ∀ W : World L, ∀ x, W.Sees V x →
      ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, Δ k i j ≠ 0 →
      Polar.actual T W c (m k,σ k i) (C.rect (D k i) (d+Δ k i j)) (j+1) (fun l w => a (x l w)))
    (hr : ∀ W : World L, ∀ x, W.Sees V x →
      W.Supplies c (auxTaps F L c.J d δ) (fun i w l => f l (a (x i w)))) :
    (V ⊔ Read.tapMod c H 0 a).cost - V.cost +
      scale u c.J ((H-d) * (∑ k ∈ U, ∑ i ∈ S k, (ρ k i:ℝ) * (D k i).len) +
        (∑ k ∈ U, gain (D k) (S k) N (Δ k)) + ∑ i, δ i * Real.log (Nat.card (F i))) ≤
      (sectorPad V c d H a (fun w => k • y w)).cost -
        (V.prod (Read.tap (up d) (fun _ => id) :
          Read L (fun _ => Env.atom c.J (ModO K (p.val^N) × (∀ i, F i))))).cost := by
  let t := fun k => lifted (ρ k) d H (Δ k)
  have ht : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, 0 ≤ t k i j ∧ t k i j ≤ H := by
    intro k hk i hi j hj
    unfold t lifted steps
    split
    next h => rw [hz k hk i hi j hj h,add_zero]; exact ⟨C.height,le_rfl⟩
    exact ⟨add_nonneg hd₀ (hΔ k hk i hi j hj).1,(hΔ k hk i hi j hj).2⟩
  have hsum : (H-d) * (∑ k ∈ U, ∑ i ∈ S k, (ρ k i:ℝ) * (D k i).len) +
      (∑ k ∈ U, gain (D k) (S k) N (Δ k)) = ∑ k ∈ U, income (S k) (D k) N (t k) d := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun k hk => (income_lift N (D k) (S k) (ρ k) (Δ k)
      (fun i hi j hj => (hΔ k hk i hi j hj).1) hH (hq k hk)).symm
  rw [hsum]
  exact cost_of_cut T c C U m E S σ D N t F hm hn hN hE hD ht hu hs hd hd₀ hH δ hδ
    f y hy hy' V a ha hk (fun W x hx =>
      lifted_supply T C U m S σ D N ρ Δ hm hN hq hd₀ (hb W x hx) (hj W x hx) hz (he W x hx)) hr

end
end Erdos137.Scalar.Frame.Cold
#print axioms Erdos137.Scalar.Frame.Cold.lift_charge
