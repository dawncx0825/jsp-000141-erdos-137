import ScalarFramePhysicalCharge
import ScalarFrameProgress

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {K I J Y : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Finite Y] [Nonempty Y] {A : Env Y} [Profiles]
  {t : ℝ} (m : Mesh t) {v : FinPlace K}
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (s : ℕ) {w : ℝ} (hw : 0 < w)
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (q : Gal(K/ℚ) → ↥m.s → I → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

def serialRead (H : FeeIndex I n J → ℝ) (i : FeeIndex I n J) :
    Read L.series (fun _ => A) := Read.tapMod c (H i) 0 (serial M o Φ i)

theorem physical_sweep (N : ℕ) (hn : 1 ≤ N)
    (hκ : 0 < κ) (hband : t ≤ v.resPrime.val)
    {R : ℝ} (hb : 1 ≤ R) (hM : ∀ i (e : K →ₐ[ℚ] ℂ) j, ‖e (M i j:K)‖ ≤ R)
    (hp : (2*R)^(3^(Fintype.card (I ⊕ Coordinates n J))*Module.finrank ℚ K) < v.resPrime.val)
    (hq : ∀ τ e a, q τ e a ≤ N) (hu : v.abv (discr K) = 1)
    (d H : FeeIndex I n J → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (δ : FeeIndex I n J → ξ → ℝ) (hδ : ∀ i a, 0 ≤ δ i a ∧ d i + δ i a ≤ H i)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.I (serial M o Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => serial M o Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i τ e a, 0 < q τ e a →
      Cold.Emits L W τ c.J (Cold.physical v.resPrime s ((m.band e).scale w hw))
        (q τ e a) (H i) (fun l z => Φ (Pi.single (.inl a) 1) (x l z)))
    (htype : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ τ e a, 0 < q τ e a →
      W.Typed c.J (fun l z => Φ (Pi.single (.inl a) 1) (x l z)))
    (haux : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i,
      W.Supplies c (Cold.auxTaps F L.series c.J (d i) (δ i))
        (fun l z a => f a (serial M o Φ i (x l z)))) :
    (V ⊔ univ.sup (serialRead L c M o Φ H)).cost - V.cost +
      scale L.U c.J (∑ i, ((H i-d i) * serialWeight m M o q N i +
        ∑ a, δ i a * Real.log (Nat.card (F a)))) ≤
      ∑ i : FeeIndex I n J,
        let U := Cold.progress V (serialRead L c M o Φ H) i.val
        (Cold.sectorPad U c (d i) (H i) (serial M o Φ i) (fun z => k • y z)).cost -
          (U.prod (Read.tap (up (d i)) (fun _ => id) :
            Read L.series (fun _ => Env.atom c.J (ModO K (v.resPrime.val^N) × (∀ a, F a))))).cost := by
  rw [← Cold.progress_cost, map_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let U := Cold.progress V (serialRead L c M o Φ H) i.val
  have old : ∀ W : World L.series, ∀ x, W.Sees U x → W.Sees V x :=
    fun _ _ hx => (World.sees_sup.mp hx).1
  exact physical_charge m L c s hw M o q Φ F N hn hκ hband hb hM hp hq hu
    (hd i) (hH i) (δ i) (hδ i) f y hy hy' U i (ha i) hk hf
    (fun W x hx => hbase W x (old W x hx) i)
    (fun _ _ hx => Cold.previous V ha hmono hx)
    (fun W x hx => hm W x (old W x hx) i)
    (fun W x hx => htype W x (old W x hx))
    (fun W x hx => haux W x (old W x hx) i)

end
end Erdos137.Scalar.Frame.Polar
