import PriceFactor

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


def factorCharge (l : ℕ) (w₀ : FinPlace E) (σ : Gal(E/ℚ)) (v : ℝ) :=
  if hv : 1 ≤ v then ∑ b ∈ range Z,
    price (slotMap w₀ σ (quoteFactor (hu:=hu) P l σ hv (b+1)))
  else 0

theorem pull_det (l : ℕ) (w₀ : FinPlace E) (D : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    localDetRate (hu:=hu) P l (action hζ hF) w₀ D a =
      ∑ b ∈ range (D+1), (∑ σ, factorCharge (hu:=hu) P l w₀ σ
        ((w₀.resPrime.val:ℝ)^b/a))/(w₀.resPrime.val:ℝ)^b := by
  have hp : 1 ≤ (w₀.resPrime.val:ℝ) := by exact_mod_cast w₀.resPrime.prop.one_lt.le
  have hx (b : ℕ) : 1 ≤ (w₀.resPrime.val:ℝ)^b/a :=
    (one_le_div ha).mpr (ha'.trans (one_le_pow₀ hp))
  simp only [factorCharge,dite_eq_left (hx _),sum_quote (hu:=hu) P l w₀ (hx _)]
  unfold localDetRate cellRate
  simp only [sum_div]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_comm

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.pull_det
