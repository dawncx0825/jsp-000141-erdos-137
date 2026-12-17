import UpTensorPhysical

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

theorem tensor_predict (hn : 1 ≤ N) (hκ : 0 < κ)
    (he : Monotone e.symm) (h : Sound M R N v B)
    (d H : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (δ : Fin n → ξ → ℝ) (hδ : ∀ i a, 0 ≤ δ i a ∧ d i + δ i a ≤ H i)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.J (output M e Φ i))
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
        (fun l z a => f a (output M e Φ i (x l z))))
    (hk0 : 0 < k)
    (a : Fin n → Y → (K →+* ℂ) → ℂ)
    (len : Fin n → (K →+* ℂ) → ℝ)
    (hpast : Cold.PriorOnly (output M e Φ) a) (hlen : ∀ i σ, 0 ≤ len i σ)
    (hprior : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (H i) k (fun l z => output M e Φ i (x l z)))
    [Fintype (ModO K (v.resPrime.val^N) × (∀ i, F i))]
    (hvar : ∀ i σ, (𝔼 x : Y × (ModO K (v.resPrime.val^N) × (∀ i, F i)),
      ‖Cold.adjusted k σ (output M e Φ i x.1 + k • y x.2) (a i x.1 σ)‖^2)
      ≤ Real.exp (len i σ) ^ 2) :
    (V ⊔ univ.sup (rows M e L c Φ H)).cost - V.cost ≤
      scale L.U c.J (∑ i, ((H i-d i) * ((∑ σ, (len i σ+7)) - deduction M e R N i) -
        ∑ u, δ i u * Real.log (Nat.card (F u)))) := by
  have hcut := tensor_physical M e R N L c Φ F hn hκ he h
    d H hd hH hmono δ hδ f y hy hy' V (fun i => (ha i).mono c.le) hk hf
    hbase hm haux
  have hupper := Cold.pad_total V (c:=c) hk0 d H hH hmono (output M e Φ) y a len
    ha hpast hlen hbase hprior hvar
  have h₀ := le_sub_iff_add_le.mpr (hcut.trans hupper)
  rw [← map_sub,← sum_sub_distrib] at h₀
  refine h₀.trans_eq (congrArg (scale L.U c.J) (sum_congr rfl fun i _ => ?_))
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tensor_predict
