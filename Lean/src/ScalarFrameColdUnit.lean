import ScalarFrameColdJet

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {K α β : Type} [Field K] [NumberField K] [Fintype β] [Fintype α] [DecidableEq α]
    (Z : (α → 𝓞 K) →ₗ[𝓞 K] (β → 𝓞 K))
    {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {p : Nat.Primes} {b : Budget p} {P : Prism p K}
    (T : Jets.Frame L P b) (I : Sector) {s : Jets.Slot p K} {g : Strip b}
    (A : BProbe L I (fun _ => β → b.alphabet K))

theorem transmit {n N : ℕ} (R : Fin n → α → 𝓞 K) (q : α → ℕ) (i : Fin n)
    (hs : s.1 ≤ b.shifts) (hj : 2*N ≤ b.n)
    {t : ℝ} (ht : 0 ≤ t) (hg : g.Ceil t)
    (hp : ∀ j < i, readsAt I A t (form Z (p.val^b.n) (R j)))
    (hm : ∀ a, 0 < q a → 2*q a ≤ b.n ∧ hasJet Z T I A s g (q a) (Pi.single a 1))
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ N)
    (h : ∃ x ∈ Submodule.span (𝓞 K) (selectors K q k ∪ initial R i.val),
      ∃ z : α → 𝓞 K, R i = x + (p.val:𝓞 K)^b.n • z) :
    hasJet Z T I A s g k (R i) := by
  obtain ⟨x,hx,z,he⟩ := h
  refine jet_from_span Z T I A hs ?_ hx he
  rintro _ (⟨a,rfl⟩|⟨j,hj',rfl⟩)
  · exact ⟨q a.val,a.property,hm a.val (hk.trans_le a.property)⟩
  exact ⟨k,le_rfl,by omega,tap_gives_jet Z T I A ht hg (R j) (hp j hj') s k⟩

theorem priced_transmit [IsGalois ℚ K] {n N : ℕ} (M : Matrix α α (𝓞 K))
    (hM : IsUnit M) (e : Fin n ≃ α) (q : α → ℕ) (i : Fin n)
    (hs : s.1 ≤ b.shifts) (hj : 2*N ≤ b.n)
    {t : ℝ} (ht : 0 ≤ t) (hg : g.Ceil t)
    (hp : ∀ j < i, readsAt I A t (form Z (p.val^b.n) (M (e j))))
    (hm : ∀ a, 0 < q a → 2*q a ≤ b.n ∧ hasJet Z T I A s g (q a) (Pi.single a 1))
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ k (v : K →ₐ[ℚ] ℂ) j, ‖v (M k j:K)‖ ≤ B)
    (h : (2*B)^(3^(Fintype.card α)*Module.finrank ℚ K) < p.val) :
    ∃ k ≤ N, pivotSum (fun j => M (e j)) (selectors K q) N i = k ∧
      (0 < k → hasJet Z T I A s g k (M (e i))) := by
  obtain ⟨k,hk,he,hw⟩ := jet_unit M hM e q N i hb hu p.property h b.n
  exact ⟨k,hk,he,fun h' => transmit Z T I A (fun j => M (e j)) q i hs hj ht hg hp hm h' hk (hw h')⟩

end
end Erdos137.Scalar.Frame.Polar
