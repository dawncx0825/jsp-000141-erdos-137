import UpTensorWord
import ScalarFrameUnitJet

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
variable [IsGalois ℚ K] {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {p : Nat.Primes} {b : Budget p} {Q : Prism p K}
  (T : Jets.Frame L Q b) {s : Jets.Slot p K} {g : Strip b}
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] W.Val (fun _ => 𝓞 K))
  (j : Fin n) (i : P) (q : Fin (m i) → ℕ) (N : ℕ)

def extent := ⌊pivotSum (M i) (selectors K q) N (e j i)⌋₊

omit [Fintype P] [DecidableEq P] in
theorem extent_spec (hM : IsUnit (M i))
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ k (v : K →ₐ[ℚ] ℂ) l, ‖v (M i k l:K)‖ ≤ B)
    (h : (2*B)^(3^(m i)*Module.finrank ℚ K) < p.val) (D : ℕ) :
    let k := extent M e j i q N
    k ≤ N ∧ pivotSum (M i) (selectors K q) N (e j i) = (k:ℝ) ∧
      (0 < k → ∃ x ∈ Submodule.span (𝓞 K)
        (selectors K q k ∪ initial (M i) (e j i).val),
       ∃ z : Fin (m i) → 𝓞 K, M i (e j i) = x + (p.val:𝓞 K)^D • z) := by
  obtain ⟨k,hk,he,hj⟩ := jet_unit (M i) hM (Equiv.refl _) q N (e j i) hb hu
    p.property (by simpa using h) D
  change pivotSum (M i) _ _ _ = _ at he
  have hr : extent M e j i q N = k := by simp [extent,he]
  rw [hr]
  exact ⟨hk,he,hj⟩

theorem slice_jet (he : Monotone e.symm) (hM : IsUnit (M i))
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ k (v : K →ₐ[ℚ] ℂ) l, ‖v (M i k l:K)‖ ≤ B)
    (h : (2*B)^(3^(m i)*Module.finrank ℚ K) < p.val)
    (hs : s.1 ≤ b.shifts) (hj : 2*N ≤ b.n)
    {t : ℝ} (ht : 0 ≤ t) (hg : g.Ceil t)
    (hp : ∀ l < j, W.HasTapMod c t 0 (Φ (productRow M e l)))
    (hm : ∀ a, 0 < q a → 2*q a ≤ b.n ∧
      actual T W c s g (q a) (Φ (sliceRow M e j i (Pi.single a 1))))
    (hk : 0 < extent M e j i q N) :
    actual T W c s g (extent M e j i q N) (Φ (productRow M e j)) := by
  have hd := extent_spec M e j i q N (p:=p) hM hb hu h b.n
  rw [← slice_self M e j i]
  refine actual_transmit T (Φ.comp (sliceRow M e j i)) (M i) q (e j i)
    hs hj ht hg ?_ hm hk hd.1 (hd.2.2 hk)
  intro l hl
  rw [LinearMap.comp_apply,slice_update]
  exact hp _ (prior_update e he j i hl)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.slice_jet
