import PriceFactorKey

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open Erdos137.Shift OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

private theorem same_all {I : Type} {a b : Fintype I} : @Finset.univ I a = @Finset.univ I b := by
  rw [Subsingleton.elim a b]

set_option maxHeartbeats 480000 in
theorem sum_quote (l : ℕ) (w₀ : FinPlace E) {v : ℝ} (hv : 1 ≤ v) :
    (∑ σ, ∑ b ∈ range Z, price (slotMap w₀ σ (quoteFactor (hu:=hu) P l σ hv (b+1)))) =
      ∑ i, ∑ j, (fixed (detCell (hu:=hu) P l (action hζ hF) w₀ i j)).eval v := by
  rw [← (galIndex hζ hF).sum_comp (fun σ => ∑ b ∈ range Z,
    price (slotMap w₀ σ (quoteFactor (hu:=hu) P l σ hv (b+1)))),Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr same_all fun j _ => ?_
  rcases lt_or_ge v (X:ℝ) with hx | hx
  · rw [fixed_inside _ hv hx _ (inside_current hv hx)]
    refine Eq.trans ?_ (detCell_eq (hu:=hu) P l (action hζ hF) w₀ i j (currentCell hv hx)).symm
    refine sum_congr rfl fun b _ => ?_
    rw [factor_at (hu:=hu) P l i j hv hx]
    rfl
  rw [fixed_outside _ (zero_lt_one.trans_le hv) (.inr hx)]
  simp [quoteFactor,not_lt.mpr hx,price]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.sum_quote
