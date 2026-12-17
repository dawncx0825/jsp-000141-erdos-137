import UpJetRateMarked

namespace Erdos137.Price.D5
open Finset NumberField Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith Erdos137.Calibration
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : σ → Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))
set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

variable {G : ℕ} [Fintype σ] [Nonempty σ] {w : Fin G → ℕ}
    (T : Finset (Fin G × σ)) (shift : Fin G × σ → ℕ)
    (C : Fin G × σ → Band) (B : Band)
    (hb : ∀ k ∈ T, C k ≤ B)
    (hs : (T : Set (Fin G × σ)).Pairwise fun k l => Disjoint (C k : Set ℝ) (C l : Set ℝ))
    (ht : ∀ k ∈ T, (C k).lo * t ≤ (C k).hi)
    (q : ∀ k : Fin G × σ, Gal(E/ℚ) × ↥A.m.s → Fin (w k.1) → ℕ)
    (L : σ → Matrix (Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J) +
        Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)))
      (Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J) +
        Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))) (𝓞 E))
    (p : Fin G)
local notation "R₀" => meshLedger A.m T Prod.fst shift C B hb hs ht q
local notation "T₀" => T.filter (fun k => k.1 = p)
local notation "J₀" => jetRate R₀ N₀ T₀ Prod.snd (fun k => meshOrder A.m q₀ (e k.2)) L

/-- The current fiber gives one cluster per candidate, independently of
the orders stored at other positions and of the candidates' column permutations. -/
theorem fiber_jetRate (s : σ) (h : (p,s) ∈ T) :
    J₀ s = physicalJet A.m q₀ N₀ (e s) (L s) := by
  have hu : Set.InjOn Prod.snd (T₀ : Set (Fin G × σ)) := by
    intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  funext i
  rw [jetRate_one R₀ T₀ Prod.snd _ L s (p,s) (mem_filter.mpr ⟨h,rfl⟩) rfl hu i]
  simp only [meshLedger,Band.len_scale]
  exact mesh_pivots A.m q₀ N₀ (e s) (L s) i

theorem fiber_net (s : σ) (h : (p,s) ∈ T) (hL : IsUnit (L s)) (D₀ b : ℝ) :
    (∑ i, (rowRate (L s) (fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e s) (Real.exp (-D₀))) b i -
        J₀ s i)) = ((rk+rk:ℕ):ℝ)*b - rk*(Module.finrank ℚ E:ℝ)*D₀ := by
  rw [fiber_jetRate A e T shift C B hb hs ht q L p s h]
  exact rate_total A (e s) (L s) hL D₀ b

theorem fiber_extra (h : ∀ s, (p,s) ∈ T) (H : ℝ) (d : Fin (rk+rk) → ℝ)
    (Q : σ → Fin (rk+rk) → ℝ) :
    (𝔼 s, extraBill H d (J₀ s) (Q s)) =
      𝔼 s, extraBill H d (physicalJet A.m q₀ N₀ (e s) (L s)) (Q s) := by
  refine expect_congr rfl fun s _ => ?_
  rw [fiber_jetRate A e T shift C B hb hs ht q L p s (h s)]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.fiber_jetRate
#print axioms Erdos137.Price.D5.fiber_net
#print axioms Erdos137.Price.D5.fiber_extra
