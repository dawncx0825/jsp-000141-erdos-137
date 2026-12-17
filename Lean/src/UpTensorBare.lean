import UpTensorBatch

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

open Matrix
theorem bare_sweep (hn : 1 ≤ N) (hκ : 0 < κ)
    (h : Sound M R N v B)
    (d H : Word m → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (y : ModO K (v.resPrime.val^N) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.J (datum Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val)
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => wordForm M Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t w => datum Φ j (x t w)))
    (hk0 : 0 < k)
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    {D : Word m → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (E : Y ≃ ∀ j, D j) (z : ∀ j, D j → 𝓞 K) (hz : ∀ j x, datum Φ j x = z j (E x j))
    (hsize : ∀ (σ : K →+* ℂ) j t, ‖σ (z j t)‖ ≤ size r S σ j / 2)
    (hwide : ∀ σ j, G*k ≤ size r (lengthAt M S) σ j)
    (hprior : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, ∀ j, W.HasTapMod c (H i) k (fun l w => datum Φ j (x l w))) :
    (V ⊔ univ.sup (taps M L c Φ H)).cost - V.cost ≤
      scale L.U c.J (∑ i, (H i-d i) * (expected M R N r S k i + overhead K)) := by
  have haux (W : World L.series) (x) (hx : W.Sees V x) (i : Word m) :
      W.Supplies c (Cold.auxTaps (fun _ : Empty => ZMod 1) L.series c.J (d i) (fun _ => 0))
        (fun l z _ => (0:ZMod 1)) := by
    simp only [Cold.auxTaps,Cold.tuple,univ_eq_empty,Finset.sup_empty]
    have hh : A.Typed c.I (fun _ => fun _ : Empty => (0:ZMod 1)) := fun _ _ _ => rfl
    exact World.supplies_bot.mpr (World.has_tap.mpr
      ⟨hx.assigns.typed (.of_forall fun _ => hh),
        hx.assigns.zero.map (fun _ _ => fun _ : Empty => (0:ZMod 1))⟩)
  have h₁ := word_sweep M R N L c Φ (fun _ : Empty => ZMod 1) hn hκ h d H hd hH hmono
    (fun _ _ => 0) (fun _ a => a.elim) (fun _ => 0) (fun x => y x.1)
    (fun x => hy _) (fun _ i => i.elim) V ha hk (by simp) hbase hm haux hk0
    hG (fun σ z => hnoise σ z.1) r S hr hS E z hz hsize hwide hprior
  simpa only [nominal_eq,univ_eq_empty,Finset.sum_empty,sub_zero] using h₁
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.bare_sweep
