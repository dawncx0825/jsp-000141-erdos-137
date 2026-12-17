import UpTensorLetterSelect
import UpTensorLetterHistory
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
/-- It suffices to calibrate the midpoint once at the empty history, and
upper bound the two endpoints at each occupied history. -/
theorem select_three {B H D top cap η ε ζ ρ : ℝ} {g : ℕ}
    (s : SweepScale C k B top cap)
    (data : ∀ i ≤ G, ∀ a : History G σ, (∀ q, a q = none ↔ i ≤ q.val) →
      RawPacket C k P s a)
    (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ) (hmid : top/2 ≤ D+G*H)
    (initial : ∀ l, -ζ ≤ Packets.error W (P (fun _ => none)) l (C.slope (k l)) (top/2))
    (ends : ∀ i ≤ G, ∀ a : History G σ, Filled i a → ∀ l,
      Packets.error W (P a) l (C.slope (k l)) 0 ≤ ε ∧
      Packets.error W (P a) l (C.slope (k l)) top ≤ ε)
    (grow : ∀ (p : Fin G) (a : History G σ), (∀ q, a q = none ↔ p.val ≤ q.val) →
      ∀ z : σ, GrowthStep p (P a) (P (Function.update a p (some z))) D H ρ)
    (hH : 0 < H) (hg : 1 ≤ (g:ℝ)) (hG : G = g^8)
    (hcap : (G:ℝ)*H ≤ cap) (hcap' : 2*H*((g:ℝ)^2)^3 ≤ cap)
    (hD : 2*H*((g:ℝ)^2)^3 ≤ D) (ht : D+G*H+2*H*((g:ℝ)^2)^3 ≤ top)
    (hgap : 2 * remainder H ((g:ℝ)^2) cap (overhead K) 0 (ε + 2*(ζ+G*ρ)) < (G:ℝ)*η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k) (pay P W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ (n:ℝ)*(η+ρ) + ξ := by
  have htop : 0 < top := by
    have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
    exact lt_of_lt_of_le (by positivity) ht
  refine select_physical C k P W s ?_ grow hH hg hG hcap hcap' hD ht hgap
  intro i hi a ha
  let u := data i hi a ha
  refine ⟨u,?_⟩
  intro l t h
  exact full_interval W P l (C.slope (k l)) grow htop hmid hρ hζ i hi a ha u.pos
    (ends i hi a ha l).1 (ends i hi a ha l).2 (initial l) h

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.select_three
