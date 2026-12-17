import UpTensorCharge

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

def rows (H : Fin n → ℝ) (i : Fin n) :
    Read L.series (fun _ => A) := Read.tapMod c (H i) 0 (output M e Φ i)

theorem tensor_physical (hn : 1 ≤ N) (hκ : 0 < κ)
    (he : Monotone e.symm) (h : Sound M R N v B)
    (d H : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (δ : Fin n → ξ → ℝ) (hδ : ∀ i a, 0 ≤ δ i a ∧ d i + δ i a ≤ H i)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.I (output M e Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => output M e Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      let z := fun t w => Φ (sliceRow M e i (R.pos u) (Pi.single l 1)) (x t w)
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) z ∧ W.Typed c.J z)
    (haux : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i,
      W.Supplies c (Cold.auxTaps F L.series c.J (d i) (δ i))
        (fun l z a => f a (output M e Φ i (x l z)))) :
    (V ⊔ univ.sup (rows M e L c Φ H)).cost - V.cost +
      scale L.U c.J (∑ i, ((H i-d i) * deduction M e R N i +
        ∑ a, δ i a * Real.log (Nat.card (F a)))) ≤
      ∑ i : Fin n,
        let U := Cold.progress V (rows M e L c Φ H) i.val
        (Cold.sectorPad U c (d i) (H i) (output M e Φ i) (fun z => k • y z)).cost -
          (U.prod (Read.tap (up (d i)) (fun _ => id) :
            Read L.series (fun _ => Env.atom c.J (ModO K (v.resPrime.val^N) × (∀ a, F a))))).cost := by
  rw [← Cold.progress_cost, map_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let U := Cold.progress V (rows M e L c Φ H) i.val
  have old : ∀ W : World L.series, ∀ x, W.Sees U x → W.Sees V x :=
    fun _ _ hx => (World.sees_sup.mp hx).1
  exact tensor_charge M e R N L c Φ F hn hκ he h
    (hd i) (hH i) (δ i) (hδ i) f y hy hy' U i (ha i) hk hf
    (fun W x hx => hbase W x (old W x hx) i)
    (fun _ _ hx => Cold.previous V ha hmono hx)
    (fun W x hx => hm W x (old W x hx) i)
    (fun W x hx => haux W x (old W x hx) i)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tensor_physical
