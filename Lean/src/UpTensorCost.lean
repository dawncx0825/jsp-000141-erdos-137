import UpTensorLengths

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

open Cold
theorem tensor_cost (hn : 1 ≤ N) (hκ : 0 < κ)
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
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    (μ : (K →+* ℂ) → (∀ i, Fin (m i)) → ℂ)
    (ho : ∀ σ : K →+* ℂ, OrthogonalInputs (fun j x => σ (datum Φ j x) - μ σ j))
    (hmom : ∀ (σ : K →+* ℂ) j, (𝔼 x, ‖σ (datum Φ j x) - μ σ j‖ ^ 2) ≤ size r S σ j ^ 2)
    (hwide : ∀ σ j, G*k ≤ size r (lengthAt M S) σ j)
    (hprior : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (H i) k (fun l z => output M e Φ i (x l z))) :
    (V ⊔ univ.sup (rows M e L c Φ H)).cost - V.cost ≤
      scale L.U c.J (∑ i, ((H i-d i) *
        ((∑ σ, (Real.log (r σ) + (∑ u, gamma M S σ u (e i u)) -
          Real.log k + Real.log 2 + 7)) - deduction M e R N i) -
        ∑ u, δ i u * Real.log (Nat.card (F u)))) := by
  letI : NeZero (v.resPrime.val^N) := ⟨pow_ne_zero N v.resPrime.property.ne_zero⟩
  letI : Fintype (ModO K (v.resPrime.val^N) × (∀ i, F i)) := Fintype.ofFinite _
  obtain ⟨ν,a,hpos,hfront,hpast,hvar⟩ :=
    variance M e Φ r S he h.unit hk0 y hG hnoise hr hS μ ho hmom
  have heq : lengthAt M S = ν :=
    funext fun σ => funext fun i => length_eq M S (ν σ i) (hpos σ i) (hfront σ i)
  rw [← heq] at hvar
  have hu := tensor_predict M e R N L c Φ F hn hκ he h
    d H hd hH hmono δ hδ f y hy hy' V ha hk hf hbase hm haux hk0 a
    (fun i σ => chargeWidth k G (size r (lengthAt M S) σ (e i)))
    hpast (fun i σ => (chargeWidth_spec hk0 hG _).1) hprior hvar
  have hw (i : Fin n) (σ : K →+* ℂ) :=
    chargeWidth_eq hk0 (show 0 < size r (lengthAt M S) σ (e i) from
      mul_pos (hr σ) (prod_pos fun _ _ => Real.exp_pos _)) (hwide σ (e i))
  simp_rw [hw,size_log M r S hr] at hu
  exact hu

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tensor_cost
