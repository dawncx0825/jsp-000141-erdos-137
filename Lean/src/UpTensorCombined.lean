import UpTensorWire
import UpTensorOrder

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


abbrev Word (m : P → ℕ) := ∀ i, Fin (m i)

def wordForm (j : Word m) := Φ (fun a => ∏ u, M u (j u) (a u))

def taps (H : Word m → ℝ) (j : Word m) :
    Read L.series (fun _ => A) := Read.tapMod c (H j) 0 (wordForm M Φ j)

def savings (j : Word m) :=
  ∑ u ∈ R.U, ∑ a ∈ R.slots u, pivotSum (M (R.pos u)) (selectors K (R.q u a)) N
    (j (R.pos u)) * (R.D u a).len

def nominal (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (k : ℕ) (j : Word m) :=
  (∑ σ, (Real.log (r σ) + (∑ u, gamma M S σ u (j u)) - Real.log k + Real.log 2 + 7)) -
    savings M R N j

theorem taps_eq (H : Word m → ℝ) :
    univ.sup (rows M e L c Φ (H ∘ e) (A:=A)) = univ.sup (taps M L c Φ H (A:=A)) := by
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun i _ => Finset.le_sup (f:=taps M L c Φ H) (mem_univ (e i))
  · refine Finset.sup_le_iff.mpr fun j _ => ?_
    obtain ⟨i,rfl⟩ := e.surjective j
    exact Finset.le_sup (f:=rows M e L c Φ (H ∘ e)) (mem_univ i)
open Cold
theorem word_sweep (hn : 1 ≤ N) (hκ : 0 < κ)
    (h : Sound M R N v B)
    (d H : Word m → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (δ : Word m → ξ → ℝ) (hδ : ∀ i a, 0 ≤ δ i a ∧ d i + δ i a ≤ H i)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.J (datum Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => wordForm M Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t w => datum Φ j (x t w)))
    (haux : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i,
      W.Supplies c (Cold.auxTaps F L.series c.J (d i) (δ i))
        (fun l z a => f a (wordForm M Φ i (x l z))))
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
      scale L.U c.J (∑ i, ((H i-d i) * nominal M R N r S k i -
        ∑ u, δ i u * Real.log (Nat.card (F u)))) := by
  obtain ⟨e,he,hord⟩ := descending H hmono
  obtain ⟨μ,ho,hvar⟩ := product_inputs (datum Φ) E z hz (size r S) hsize
  rw [← taps_eq M e L c Φ H,← Equiv.sum_comp e]
  refine tensor_cost M e R N L c Φ F hn hκ he h (d ∘ e) (H ∘ e) (fun i => hd (e i))
    (fun i => hH (e i)) hord (δ ∘ e) (fun i => hδ (e i)) f y hy hy' V
    (fun i => datum_typed Φ ha (productRow M e i)) hk hf
    (fun W x hx i => hbase W x hx (e i)) ?_
    (fun W x hx i => haux W x hx (e i)) hk0 hG hnoise r S hr hS μ ho hvar hwide
    (fun W x hx i => datum_tap L c Φ (hprior W x hx (e i)) (productRow M e i))
  intro W x hx i u hu a ha' l hl
  exact ⟨datum_emits M e L Φ i (R.pos u) l (hm W x hx (e i) u hu a ha' l hl),
    hx.assigns.typed (.of_forall fun _ => datum_typed Φ ha _)⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.word_sweep
