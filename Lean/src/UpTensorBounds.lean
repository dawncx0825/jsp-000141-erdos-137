import UpTensorMix
import UpTensorClip

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P]
  {w : ℕ} [NeZero w]
variable (M : P → Matrix (Fin w) (Fin w) (𝓞 K))

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β (fun _ => w)) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((P → Fin w) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)

theorem pack_bounds
    (hn : 1 ≤ N) (h : Sound M R N v B)
    (ht : T.Pure)
    (top : ℝ)
    (y : ModO K (v.resPrime.val^N) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hk0 : 0 < k)
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → P → Fin w → ℝ)
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    {D : (P → Fin w) → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (E : Y ≃ ∀ j, D j) (z : Fin b → ∀ j, D j → 𝓞 K)
    (hz : ∀ u j x, datum (Φ u) j x = z u j (E x j))
    (hsize : ∀ u (σ : K →+* ℂ) j t, ‖σ (z u j t)‖ ≤ size r S σ j / 2)
    (hwide : ∀ σ j, G*k ≤ size r (lengthAt (m:=fun _ : P => w) M S) σ j)
    (hm : ∀ κ > 0, ∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ x, W.Sees (T.read L) x →
      ∀ u, ∀ t ∈ Set.Icc 0 top, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j : (P → Fin w), 0 < R.q k a (j (R.pos k)) →
      Cold.Emits L W (R.τ k a) (c u).J (Cold.physical v.resPrime (R.shift k) (R.D k a))
        (R.q k a (j (R.pos k))) t (fun t w => datum (Φ u) j (x t w)))
    (hp : ∀ κ > 0, ∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ x, W.Sees (T.read L) x →
      ∀ u, ∀ t ∈ Set.Icc 0 top, ∀ j, W.HasTapMod (c u) t k (fun l w => datum (Φ u) j (x l w)))
    {ω : ℝ} (hω : ∀ u, (c u).J.mass = ω) (hω₀ : 0 < ω) (hb : 0 < b) (base : ℝ)
    {height n L δ start : ℝ} (step : P → Fin w → ℝ)
    (hh : ∀ i j, step i j ∈ Set.Icc 0 height) (hanti : ∀ i, Antitone (step i))
    (hpF : ∀ j, |expected M R N r S k j| ≤ L)
    (hH : 0 < height) (hn' : 1 ≤ n) (h₀ : 2*height*n^3 ≤ start)
    (hT : start+Fintype.card P * height + 2*height*n^3 ≤ top)
    (hc : ∀ t ∈ Set.Icc 0 top,
      |(W₀.C.cost (plain c Φ ha T t) / (b * (Fintype.card (P → Fin w):ℝ) * ω) - base) -
       t * (𝔼 j, original R r S k j)| ≤ δ) :
    Bounds start step (expected M R N r S k)
      (measured (m:=fun _ : P => w) M c Φ ha T W₀ ω base) height n L (overhead K) 0 δ := by
  refine clip_ready start step _ _ hh hanti hpF
    (measured_mono M c Φ ha T W₀ hω₀ base) hH hn' h₀ hT ?_ ?_
  · intro t ht'
    unfold discrepancy measured
    rw [uniform_cost M c Φ ha T W₀ h.unit,common_price M R N r S k h.unit hr hS h.order]
    exact hc t ht'
  intro l u hl hlu hu hanti'
  have hu' (i) : u i ∈ Set.Icc 0 top := ⟨(hl i).trans (hlu i),hu i⟩
  exact pack_sweep M R N c Φ ha T W₀ hn h ht l u hl hlu hanti' y hy hk hk0 hG hnoise
    r S hr hS E z hz hsize hwide
    (fun κ hκ L W x hx j i => hm κ hκ L W x hx j _ (hu' i))
    (fun κ hκ L W x hx j i => hp κ hκ L W x hx j _ (hu' i)) hω hω₀ hb base

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pack_bounds
