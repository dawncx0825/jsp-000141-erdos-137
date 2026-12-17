import UpJetMarkTape
import UpChebEdgeMarked

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Scalar.Frame.Polar Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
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


/-- Only the twice-left injection of the original graph letters has a
positive request. The two independent reserve alphabets have order zero. -/
theorem live_letter (a : slots₀) (i : Fin r₄) (hi : 0 < asks A e a i) :
    ∃ (j : Fin rk) (l : J), i = (j.castAdd rk).castAdd r₂ ∧ e j = .inl (.inl l) ∧
      asks A e a i = A.orders l a.1 a.2 := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=r₂) (n:=r₂)).surjective i
  simp only [asks,D5.transport,Function.comp_apply,Equiv.symm_apply_apply] at hi ⊢
  rcases j with j|j
  · simp only [Sum.elim_inl,Function.comp_apply,Equiv.refl_apply] at hi ⊢
    obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective j
    simp only [meshOrder,D5.transport,Function.comp_apply,Equiv.symm_apply_apply] at hi ⊢
    rcases k with k|k
    · simp only [Sum.elim_inl,Function.comp_apply] at hi ⊢
      cases he : e k with
      | inl y =>
        cases y with
        | inl l => exact ⟨k,l,rfl,he,by simp [outerOrder,graphOrder]⟩
        | inr l => simp [outerOrder,graphOrder,he] at hi
      | inr y => simp [outerOrder,he] at hi
    simp at hi
  simp at hi

variable (D₀ : ℝ) (J₀ : Grid G σ t)
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "C" => marked A e D₀ J₀ r hr

theorem on_history (h : History G σ) (q : Fin G × σ) (a : slots₀) (i : Fin r₄)
    (hi : 0 < ((C).ledger h).q q a i) :
    h q.1 = some q.2 ∧ ((C).ledger h).q q a i = asks A e a i := by
  change 0 < (h q.1).elim 0 ((C).ask q) a i at hi
  change _ ∧ (h q.1).elim 0 ((C).ask q) a i = _
  cases he : h q.1 with
  | none => simp [he] at hi
  | some z =>
    by_cases hz : q.2 = z
    · simp [marked,Grid.menu,hz]
    simp [he,marked,Grid.menu,hz] at hi

theorem count_image {P I : Type} [Fintype I] (f : I ↪ P)
    (T : Finset P) (hf : ∀ i, f i ∈ T) (Q : I → Prop) :
    countAt (fun l => ∃ i, Q i ∧ f i = l) T = (univ.filter Q).card := by
  have he : T.filter (fun l => ∃ i, Q i ∧ f i = l) = (univ.filter Q).map f := by
    ext l
    simp only [mem_filter,mem_map,mem_univ,true_and]
    constructor
    · exact And.right
    rintro ⟨i,hi,rfl⟩
    exact ⟨hf i,i,hi,rfl⟩
  refine Eq.trans ?_ ((congrArg Finset.card he).trans (card_map ..))
  unfold countAt
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]

end
end Erdos137.Calibration.Edge
open Erdos137.Calibration.Edge
#print axioms live_letter
#print axioms on_history
#print axioms count_image
