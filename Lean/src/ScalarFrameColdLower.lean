import ScalarFrameReadPair
import ScalarFrameFreshPrefix

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {d : ℝ}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector)
variable {κ H : ℝ} {B : Band} (C : Chart b κ B H)
  {α β : Type} (U : Finset β) (m : β → ℕ) (E : β → Band)
  (S : β → Finset α) (σ : β → α → K →+* ℂ_[p]) (D : β → α → Band)
  (N : ℕ) (t : β → α → ℕ → ℝ)


variable {ξ : Type} [Fintype ξ] (F : ξ → Type)
    [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

def record (n : ℕ) (f : ∀ i, 𝓞 K →+ F i) : 𝓞 K →+ ModO K n × (∀ i, F i) where
  toFun x := (modO n x,fun i => f i x)
  map_zero' := by simp; rfl
  map_add' := by intros; ext <;> simp


theorem cold_lower
    (hm : ∀ k ∈ U, m k ≤ b.shifts) (hn : 1 ≤ N) (hN : 2*N ≤ b.n)
    (hE : ∀ k ∈ U, E k ≤ B)
    (hD : ∀ k ∈ U, ∀ i ∈ S k, D k i ≤ E k)
    (ht : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, 0 ≤ t k i j ∧ t k i j ≤ H)
    (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hs : (U : Set β).Pairwise fun k l => Disjoint (E k : Set ℝ) (E l : Set ℝ))
    (hd : ∀ k ∈ U, (S k : Set α).Pairwise fun i l => σ k i = σ k l →
      Disjoint (D k i : Set ℝ) (D k l : Set ℝ))
    (hd₀ : 0 ≤ d)
    (hH : d ≤ H) (δ : ξ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ d + δ i ≤ H)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (p.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L (fun _ => A)) (a : Y → 𝓞 K) (ha : A.Typed I a)
    {k : ℕ} (hk : k.Coprime (Nat.card (ModO K (p.val^b.n) × (∀ i, F i))))
    (hj : ∀ W : World L, ∀ x, W.Sees V x →
      W.Has (((tower T I C U m S σ D N t).pull T.lit)).raw (fun i w => modO _ (a (x i w))))
    (hr : ∀ W : World L, ∀ x, W.Sees V x →
      W.Has (auxTaps F L I d δ).raw (fun i w l => f l (a (x i w)))) :
    (V ⊔ Read.tap (up H) (fun _ => a)).cost - V.cost +
      scale u I ((∑ k ∈ U, income (S k) (D k) N (t k) d) +
        ∑ i, δ i * Real.log (Nat.card (F i))) ≤
      (pad V I d H a (fun w => k • y w)).cost -
        (V.prod (Read.tap (up d) (fun _ => id) :
          Read L (fun _ => Env.atom I (ModO K (p.val^N) × (∀ i, F i))))).cost := by
  have hqt := ceil_tower T I C U m S σ D N t C.height ht
  have hqa := ceil_aux F L I δ hd₀ hH hδ
  let r := record F (p.val^b.n) f
  refine prefix_lower V a y (two ((tower T I C U m S σ D N t).pull T.lit) (auxTaps F L I d δ)) r ha
    (ceil_two C.height hqt hqa) hk ?_ ?_
  · intro W x hx
    have h₀ : W.Has (Probe.tap 0 : Probe L I _) (fun i w => r (a (x i w))) :=
      World.has_tap.mpr ⟨(hx.assigns.typed (.of_forall fun _ => ha)).map (fun _ => r),
        hx.assigns.zero.map (fun _ z => r (a z))⟩
    rw [two,raw_sup,World.has_sup]
    exact ⟨has_pull.mpr ⟨h₀,hj W x hx⟩,has_pull.mpr ⟨h₀,hr W x hx⟩⟩
  have he : (fun _ : ι => fun w => r (y w)) =
      (fun _ => fun w => (modO (p.val^b.n) (y w), w.2)) := by
    funext i w
    exact Prod.ext rfl (funext (hy' w))
  rw [he,read_two ((tower T I C U m S σ D N t).pull T.lit) (auxTaps F L I d δ) (fun w => modO _ (y w)) Prod.snd,← sup_assoc]
  have hp := sweep_fold T I C U m E S σ D N t hm hn hN hE hD ht hu hs hd hd₀ y hy
    (auxTaps F L I d δ)
  rw [aux_cap F L I δ hd₀ (fun i => (hδ i).1)] at hp
  exact hp

end
end Erdos137.Scalar.Frame.Cold
