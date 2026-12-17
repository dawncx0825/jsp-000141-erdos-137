import ScalarFrameGraphCharge
import ScalarFramePhysical
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.Jets.PrismConstruction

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
  {κ H d : ℝ} (L : ScaledModel v κ) (c : Cut)
  (s : ℕ) {w : ℝ} (hw : 0 < w)
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (q : Gal(K/ℚ) → ↥m.s → I → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

theorem obtain_data (N : ℕ)
    (hκ : 0 < κ) (hH : 0 ≤ H) (hband : t ≤ v.resPrime.val)
    {R : ℝ} (hb : 1 ≤ R) (hM : ∀ i (e : K →ₐ[ℚ] ℂ) j, ‖e (M i j:K)‖ ≤ R)
    (hp : (2*R)^(3^(Fintype.card (I ⊕ Coordinates n J))*Module.finrank ℚ K) < v.resPrime.val) :
    ∃ (P : Prism v.resPrime K) (b : Budget v.resPrime)
      (T : Jets.Frame L.series P b) (r : Gal(K/ℚ) → ↥m.s → FeeIndex I n J → ℕ),
      Ready T ∧ Chart b κ (zone m w hw) H ∧ s ≤ b.shifts ∧ 2*N ≤ b.n ∧
      (∀ τ x, Due M o (q τ x) N v.resPrime.val b.n (r τ x)) ∧
      deductions m o r = pureBeta m N o (coeRows M) q := by
  obtain ⟨P,hP⟩ := Jets.lower K (Jets.prisms K) v
  obtain ⟨b,T,hT,he,hs,hn⟩ := Jets.available hP L hκ (need κ (zone m w hw) H) s (2*N)
  obtain ⟨r,hr,hr'⟩ := deductions_exist m M o q N _ b.n hb hM v.resPrime.property hp
  have hshort : (zone m w hw).hi ≤ v.resPrime.val * (zone m w hw).lo := by
    change w*t ≤ _ * w
    rw [mul_comm w]
    exact mul_le_mul_of_nonneg_right hband hw.le
  exact ⟨P,b,T,r,hT,⟨hκ,hshort,hH,he⟩,hs,hn,hr,hr'⟩

omit [IsGalois ℚ K] [Profiles] in
theorem coprime_more {p : Nat.Primes} {k n : ℕ}
    (hk : k.Coprime p.val) (hf : k.Coprime (Nat.card (∀ i, F i))) :
    k.Coprime (Nat.card (ModO K (p.val^n) × (∀ i, F i))) := by
  rw [Nat.card_prod,ModO.card]
  exact ((hk.pow_right _).pow_right _).mul_right hf

end
end Erdos137.Scalar.Frame.Polar
