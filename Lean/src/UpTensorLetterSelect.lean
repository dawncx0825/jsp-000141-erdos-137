import UpTensorLetterBounds
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile Real
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Price
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ α β : Type} [Field K] [NumberField K] {G n b : ℕ}
    [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] [Fintype Λ] [Nonempty Λ]
    (C : Menu K α β σ G n) (k : Λ → ℕ)
    (P : History G σ → Packets K Λ G n b) (W : WindowPrice.System K)

set_option maxHeartbeats 1500000 in
theorem select_physical {B H D top cap η δ ρ : ℝ} {g : ℕ}
    (s : SweepScale C k B top cap)
    (data : ∀ i ≤ G, ∀ a : History G σ, (∀ q, a q = none ↔ i ≤ q.val) →
      PacketData C k P W s a δ)
    (grow : ∀ (p : Fin G) (a : History G σ), (∀ q, a q = none ↔ p.val ≤ q.val) →
      ∀ z : σ, GrowthStep p (P a) (P (Function.update a p (some z))) D H ρ)
    (hH : 0 < H) (hg : 1 ≤ (g:ℝ)) (hG : G = g^8)
    (hcap : (G:ℝ)*H ≤ cap) (hcap' : 2*H*((g:ℝ)^2)^3 ≤ cap)
    (hD : 2*H*((g:ℝ)^2)^3 ≤ D) (ht : D+G*H+2*H*((g:ℝ)^2)^3 ≤ top)
    (hgap : 2 * remainder H ((g:ℝ)^2) cap (overhead K) 0 δ < (G:ℝ)*η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k) (pay P W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ (n:ℝ)*(η+ρ) + ξ := by
  have hr : 0 ≤ overhead K :=
    sum_nonneg fun _ _ => add_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have hy : 1 ≤ (g:ℝ)^2 := one_le_pow₀ hg
  obtain ⟨p,x,hx,_,he⟩ := selected P W C k s.hB hH hg hG hcap hcap' hr
    (fun i hi x hx l => sweep_bounds C k P W s hx (data i hi x.history hx.used) l hH hy hD ht)
    (comparison_of_growth W P grow) hgap
  exact ⟨p,x,hx,by simpa using he⟩

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.select_physical
