import PriceNominal
import PriceIntegral
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up
open Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ] {m : α → ℕ} {k N : ℕ}
  (v : FinPlace E) (X : ℕ) {t : ℝ} (V U : Whole m k → Actual E)
  (f : Flag F) (Y : γ → Fin (2*N+1) ⊕ Whole m k → 𝓞 E) (e : Whole m k → γ)
  (o : Option (Whole m k) → ℕ) (P : Prism v.resPrime E)

local notation "r" => levelsFor X t v.resPrime

def LocalBatch (a : Mesh t) (gain : ℝ) : Prop :=
  ∃ p : Mesh v.resPrime.val,
  (∀ x ∈ anchors a r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ p.s) ∧
  ∃ (τ : ↥p.s → ℝ) (d : ↥p.s → Branch E r → Fin (2*N+1) → ℕ) (value : ↥p.s → ℝ),
    (∀ l, τ l ∈ Set.Ioo (1/(p.band l).hi) (1/(p.band l).lo)) ∧
    SharedBatch v V U r t p.band τ d f Y e o P value ∧
    ∀ top, gain + panelMass (t:=t) N X U top ≤
      ∑ l, (value l + nominal v U r t p.band τ d top l)

set_option maxHeartbeats 1400000 in
theorem local_batch (he : Function.Injective e)
    (hX : 9 ≤ (X:ℝ)) (a : Mesh t) (hk : ∀ i σ, knots 1 t (U i σ) ⊆ a.s)
    (hn : ∀ i σ u, 0 < u → (cutVal t σ u (U i) : ℝ) = observe t (U i) σ u)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (1/v.resPrime.val) 1)
    (h : ∀ y : ℝ, ∀ hy : 0 < y, ∀ hy' : y ≤ 1, ∀ ε : ℝ, 0 < ε →
      ∃ ω : ℝ, f.w/y < ω ∧ ω < f.w/y+ε ∧ SharedPaced v V U r t y
        (principalOrder hF v N X hy hy') f Y e o P ω (g y - ε))
    {η : ℝ} (hη : 0 < η) :
    LocalBatch v X V U f Y e o P a ((∫ u in 1/(v.resPrime.val:ℝ)..1, g u) - η) := by
  have hr : 3 ≤ r := le_max_left _ _
  obtain ⟨b,hk'⟩ := shared_mesh (show 1 < (X:ℝ) by linarith) (traceRow (E:=E) (2*N))
  obtain ⟨p,hp,τ,hτ,hτ',ht,value,hv,hb⟩ := integrated_batch hF v V U r t f Y e o he hr hX g hg h
    (anchors a r v.resPrime.val ∪ anchors b r v.resPrime.val) hη
  have ha := fun x hx => hp x (mem_union_left _ hx)
  have hc := fun x hx => hp x (mem_union_right _ hx)
  refine ⟨p,ha,τ,_,value,ht,hb,fun top => ?_⟩
  rw [sum_add_distrib,mesh_nominal hF v N X U hX a b p hr (levelsFor_rows ..)
    (levelsFor_mean ..) ha hc hk hk' hn τ hτ hτ' ht]
  exact add_le_add hv le_rfl
end
end Erdos137.Price
#print axioms Erdos137.Price.local_batch
