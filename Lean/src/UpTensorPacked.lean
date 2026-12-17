import UpTensorPack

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

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)

def measured (ω base : ℝ) (d : Word m → ℝ) :=
  W₀.C.cost (pack M c Φ ha T d) / (b * (Fintype.card (Word m):ℝ) * ω) - base

theorem pack_sweep
    [Nonempty (Word m)] (hn : 1 ≤ N) (h : Sound M R N v B)
    (ht : T.Pure)
    (d H : Word m → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (y : ModO K (v.resPrime.val^N) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hk0 : 0 < k)
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    {D : Word m → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (E : Y ≃ ∀ j, D j) (z : Fin b → ∀ j, D j → 𝓞 K)
    (hz : ∀ u j x, datum (Φ u) j x = z u j (E x j))
    (hsize : ∀ u (σ : K →+* ℂ) j t, ‖σ (z u j t)‖ ≤ size r S σ j / 2)
    (hwide : ∀ σ j, G*k ≤ size r (lengthAt M S) σ j)
    (hm : ∀ κ > 0, ∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ x, W.Sees (T.read L) x →
      ∀ u i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j : Word m, 0 < R.q k a (j (R.pos k)) →
      Cold.Emits L W (R.τ k a) (c u).J (Cold.physical v.resPrime (R.shift k) (R.D k a))
        (R.q k a (j (R.pos k))) (H i) (fun t w => datum (Φ u) j (x t w)))
    (hp : ∀ κ > 0, ∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ x, W.Sees (T.read L) x →
      ∀ u i j, W.HasTapMod (c u) (H i) k (fun l w => datum (Φ u) j (x l w)))
    {ω : ℝ} (hω : ∀ u, (c u).J.mass = ω) (hω₀ : 0 < ω) (hb : 0 < b) (base : ℝ) :
    sweep (expected M R N r S k) (measured M c Φ ha T W₀ ω base) (overhead K) 0 d H := by
  refine world_sweep W₀ v (pack M c Φ ha T) d H (expected M R N r S k)
    _ base _ _ le_rfl (by positivity) (pack_pure M c Φ ha T ht d)
    (pack_pure M c Φ ha T ht H) ?_
  intro κ hκ L
  refine batch_cost v c (fun u => wordForm M (Φ u)) (pack_typed M c Φ ha) T L
    d H _ _ ω hω ?_
  intro u V hv
  have old (W : World L.series) (x) (hx : W.Sees V x) :=
    pack_sees M c Φ ha T L d (hx.mono hv)
  refine bare_sweep M R N L (c u) (Φ u) hn hκ h d H hd hH hmono y hy V (ha u) hk
    (fun W x hx => (old W x hx).2 u) ?_ hk0 hG hnoise r S hr hS E (z u) (hz u)
    (hsize u) hwide (fun W x hx => hp κ hκ L W x (old W x hx).1 u)
  intro W x hx i t ht' a ha' l hl j hj
  subst l
  exact hm κ hκ L W x (old W x hx).1 u i t ht' a ha' j hl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pack_sweep
