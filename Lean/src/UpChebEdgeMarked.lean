import UpChebEdgeMesh

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Scalar.Frame.Polar Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical
noncomputable section
variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))
set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "r₂" => (rk+rk)
local notation "r₄" => (r₂+r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

def asks (a : slots₀) := D5.transport (Equiv.refl _) (meshOrder A.m q₀ e a)

def discount (w : ℕ) (D₀ : ℝ) : Fin ((w+w)+(w+w)) → ℝ :=
  D5.transport (Equiv.refl _) (jointSizes (fun _ : Fin w => 0) (-D₀))

theorem asks_le (a : slots₀) (j : Fin r₄) : asks A e a j ≤ N₀ := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m:=r₂) (n:=r₂)).surjective j
  cases u with
  | inl u => simpa [asks,D5.transport] using marked_order_le A e a u
  | inr u => simp [asks,D5.transport]

variable (D₀ : ℝ) (J₀ : Grid G σ t)
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)
  (h : History G σ) (p : Fin G) (s : σ)

def marked : Menu E slots₀ (Fin G × σ) σ G r₄ :=
  J₀.menu A.m (asks A e) (asks_le A e) (discount rk D₀) r hr

local notation "C" => marked A e D₀ J₀ r hr
local notation "new₀" => Function.update h p (some s)

theorem marked_scale (τ : E →+* ℂ) :
    (C).scale new₀ τ p = doubled (jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))) := by
  funext j
  unfold marked
  rw [Grid.active_scale]
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m:=r₂) (n:=r₂)).surjective j
  cases u with
  | inr u => simp [discount,asks,D5.transport,doubled]
  | inl u =>
    obtain ⟨v,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective u
    cases v with
    | inr v => simp [discount,asks,D5.transport,doubled,jointSizes,meshOrder]
    | inl v =>
      rcases hv : e v with (j|j)|j <;>
        simp [discount,asks,D5.transport,doubled,jointSizes,meshOrder,baseSizes,
          outerOrder,graphOrder,hv,marked_integral A]

theorem marked_pivot (L : Factor E r₂) (Y : Fin G → Factor E r₄)
    (hY : Y p = couple false L) (j : Fin r₂) :
    localJet (m:=fun _ : Fin G => r₄) Y ((C).ledger new₀) N₀ p (j.castAdd r₂) =
      physicalJet A.m q₀ N₀ e L j := by
  refine localJet_padded A.m q₀ N₀ e ((C).ledger new₀) Y p (p,s)
    (J₀.full p s) rfl
    (J₀.order_else A.m (asks A e) (asks_le A e) (discount rk D₀) r hr h p s)
    rfl (fun a => Band.len_scale (A.m.band a.2) _ (J₀.band (p,s)).pos) ?_ L hY j
  intro a
  unfold marked
  rw [Grid.order_here]
  rfl

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.marked_scale
#print axioms Erdos137.Calibration.Edge.marked_pivot
