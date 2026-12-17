import PriceTotalOrder
import PriceTagData
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k N : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X : ℝ)
  {B : Type} [Fintype B] (D : B → Band) (t : B → ℝ)
  (d : B → Branch E r → Fin (2*N+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (2*N+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Option (Whole m k) → ℕ) (C : ℝ)

open MeasureTheory Up
set_option maxHeartbeats 1200000 in
theorem integrated_batch (ha : Function.Injective a)
    (hr : 3 ≤ r) {Z : ℕ} (hZ : 9 ≤ (Z:ℝ)) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume (1/v.resPrime.val) 1)
    (h : ∀ t : ℝ, ∀ ht : 0 < t, ∀ ht' : t ≤ 1, ∀ ε : ℝ, 0 < ε →
      ∃ ω : ℝ, f.w/t < ω ∧ ω < f.w/t+ε ∧ SharedPaced v V U r X t
        (principalOrder hF v N Z ht ht') f Y a o P ω (g t - ε))
    (S : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ m : Mesh v.resPrime.val, (∀ x ∈ S, 1 ≤ x → x < v.resPrime.val → x ∈ m.s) ∧
      ∃ (t : ↥m.s → ℝ) (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1),
      (∀ i, t i ∈ Set.Ioo (1/(m.band i).hi) (1/(m.band i).lo)) ∧
      ∃ value : ↥m.s → ℝ, (∫ u in 1/(v.resPrime.val:ℝ)..1, g u) - η ≤ ∑ i, value i ∧
        SharedBatch v V U r X m.band t
          (fun i => principalOrder hF v N Z (ht i) (ht' i)) f Y a o P value := by
  obtain ⟨ε,hε,hρ,herr⟩ := small_error f.w f.w_nonneg (2*N)
    ((2*N+1) * (Fintype.card (Branch E r) * (2*N*8))) hη
  obtain ⟨m,hS,hm⟩ := mesh_small (prime_gt v.resPrime) hε S
  choose t ht ht' using mesh_tag m g hg hε
  have t₀ (i) := (one_div_pos.mpr (m.band i).hi_pos).trans (ht i).1
  have t₁ (i) : t i ≤ 1 := (ht i).2.le.trans (div_le_self one_pos.le (m.ge _ i.property))
  refine ⟨m,hS,t,t₀,t₁,ht,_,mesh_value m g hg hη,batch_gain ha ?_
    (fun i => ⟨m.ge _ i.property,m.top _ i.property⟩) ?_⟩
  · intro i
    obtain ⟨ω,hω,hω',hq⟩ := h (t i) (t₀ i) (t₁ i) ε hε
    have hh : (m.band i).hi ≤ v.resPrime.val * (m.band i).lo :=
      (m.top _ i.property).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (m.ge _ i.property))
    refine hq.improve ha (m.ge _ i.property) hh hε
      (tag_margin _ f.w_nonneg (hm i) (ht i) hω hω') hρ ?_
    have he := herr _ (principal_bound hF v hr N Z hZ (t₀ i) (t₁ i))
    have h₀ := mul_le_mul_of_nonneg_left he (m.band i).width_pos.le
    linarith only [ht' i,h₀]
  intro i j hne
  refine Set.disjoint_left.mpr fun y hi hj => ?_
  rcases m.separation hne with h|h
  · exact hi.2.not_ge (h.trans hj.1)
  exact hj.2.not_ge (h.trans hi.1)
end
end Erdos137.Price
#print axioms Erdos137.Price.integrated_batch
