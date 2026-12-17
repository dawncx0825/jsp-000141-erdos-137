import PriceLocalDet
import PriceActualRoad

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

def galIndex (hζ : IsPrimitiveRoot ζ M) (hF : finrank ℚ F = 2) :
    (Σ i, Fiber hζ hF i) ≃ Gal(E/ℚ) :=
  (Equiv.sigmaFiberEquiv (fun j => owner hζ (baseEquiv hF j))).trans (baseEquiv hF)

def factorAt (l : ℕ) (c : Cell X) (b : ℕ) (z : Σ i, Fiber hζ hF i) :=
  (steps (hu:=hu) P l z.1 (z.2,c) b).factor

def quoteFactor (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v) (b : ℕ) : E :=
  if hx : v < X then
    factorAt (hu:=hu) P l (currentCell hv hx) b ((galIndex hζ hF).symm σ)
  else 1



theorem factor_at (l : ℕ) (i : Clusters hζ) (j : Fiber hζ hF i)
    {v : ℝ} (hv : 1 ≤ v) (hx : v < X) (b : ℕ) :
    quoteFactor (hu:=hu) P l (galIndex hζ hF ⟨i,j⟩) hv b =
      (steps (hu:=hu) P l i (j,currentCell hv hx) b).factor := by
  rw [quoteFactor,dite_eq_left hx,Equiv.symm_apply_apply]
  rfl

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.factor_at
