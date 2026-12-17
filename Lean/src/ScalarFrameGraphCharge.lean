import ScalarFrameLiveMesh
namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Up
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K I J Y : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Finite Y] [Nonempty Y] {A : Env Y}
  {t : ℝ} (m : Mesh t) {p : Nat.Primes}
  {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (c : Cut)
  {κ H d : ℝ} {B : Band} (C : Chart b κ B H)
  (σ : Gal(K/ℚ) → K →+* ℂ_[p]) (s : ℕ) {w : ℝ} (hw : 0 < w)
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (q : Gal(K/ℚ) → ↥m.s → I → ℕ)
  (r : Gal(K/ℚ) → ↥m.s → FeeIndex I n J → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]
  [Fact (¬ CountableInterFilter u.toFilter)]

theorem graph_charge (N : ℕ) (hn : 1 ≤ N) (hN : 2*N ≤ b.n)
    (hr : ∀ τ x, Due M o (q τ x) N p.val b.n (r τ x))
    (hin : Function.Injective σ) (hs : s ≤ b.shifts) (he : zone m w hw ≤ B)
    (hu : ‖(discr K : ℂ_[p])‖ = 1) (hd : 0 ≤ d) (hH : d ≤ H)
    (δ : ξ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ d + δ i ≤ H)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (p.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L (fun _ => A)) (i : FeeIndex I n J)
    (ha : A.Typed c.I (serial M o Φ i))
    {k : ℕ} (hk : k.Coprime (Nat.card (ModO K (p.val^b.n) × (∀ i, F i))))
    (hb : ∀ W : World L, ∀ x, W.Sees V x →
      W.HasTapMod c d 0 (fun l z => serial M o Φ i (x l z)))
    (hp : ∀ W : World L, ∀ x, W.Sees V x → ∀ j < i,
      W.HasTapMod c H 0 (fun l z => serial M o Φ j (x l z)))
    (hm : ∀ W : World L, ∀ x, W.Sees V x → ∀ τ e a, 0 < q τ e a →
      2*q τ e a ≤ b.n ∧
      actual T W c (s,σ τ) (C.rect ((m.band e).scale w hw) H)
        (q τ e a) (fun l z => Φ (Pi.single (.inl a) 1) (x l z)))
    (haux : ∀ W : World L, ∀ x, W.Sees V x →
      W.Supplies c (Cold.auxTaps F L c.J d δ)
        (fun l z a => f a (serial M o Φ i (x l z)))) :
    (V ⊔ Read.tapMod c H 0 (serial M o Φ i)).cost - V.cost +
      scale u c.J ((H-d) * weight m r i +
        ∑ a, δ a * Real.log (Nat.card (F a))) ≤
      (Cold.sectorPad V c d H (serial M o Φ i) (fun z => k • y z)).cost -
        (V.prod (Read.tap (up d) (fun _ => id) :
          Read L (fun _ => Env.atom c.J (ModO K (p.val^N) × (∀ a, F a))))).cost := by
  let D := fun _ : Unit => fun j : MeshSlot K m => (m.band j.2).scale w hw
  let ρ := fun _ : Unit => fun j : MeshSlot K m => r j.1 j.2 i
  have hcost : weight m r i = ∑ a : Unit, ∑ j : MeshSlot K m, (ρ a j:ℝ)*(D a j).len := by
    simp [D,ρ,weight,MeshSlot,Fintype.sum_prod_type]
  rw [hcost]
  refine Cold.charge T c C (univ : Finset Unit) (fun _ => s) (fun _ => zone m w hw)
    (fun _ => univ) (fun _ j => σ j.1) D N ρ F
    (fun _ _ => hs) hn hN (fun _ _ => he) (fun _ _ j _ => fits_zone m hw j.2)
    (fun _ _ j _ => (hr j.1 j.2 i).1) hu ?_ ?_ hd hH δ hδ f y hy hy'
    V (serial M o Φ i) ha hk hb ?_ haux
  · exact fun _ _ _ _ h => (h (Subsingleton.elim ..)).elim
  · intro a _
    rw [coe_univ]
    exact zone_sep m σ hw hin
  intro W x hx a _ j _ hpos
  exact actual_due T M o Φ i (q j.1 j.2) N (r j.1 j.2) (hr j.1 j.2)
    hs hN C.height (C.wants C.height).1 x (hp W x hx) (hm W x hx j.1 j.2) hpos

end
end Erdos137.Scalar.Frame.Polar
