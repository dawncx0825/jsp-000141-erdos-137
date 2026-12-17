import UpPolarFlag
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
open Finset Submodule Module NumberField
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (A M : Matrix (Fin n) (Fin n) (𝓞 K))
open Matrix

variable [IsGalois ℚ K]

theorem match_layers (hl : A.IsLowerTriangular) (ha : A.det ≠ 0) (hm : IsUnit M)
    (q : Fin n → ℕ) (N : ℕ)
    (d : ℕ → ℝ) (hd : Antitone d) (hn : ∀ i, 0 ≤ d i)
    {B : ℝ} (hb : 1 ≤ B)
    (hu : ∀ i (v : K →ₐ[ℚ] ℂ) j, ‖v ((A*M) i j:K)‖ ≤ B)
    {p : ℕ} (hp : p.Prime) (hB : (2*B)^(3^n*finrank ℚ K) < p) (L : ℕ) :
    ∃ (a : ℕ → Fin n → Fin n → 𝓞 K) (k : ℕ → Fin n → ℕ),
      (∀ l i, Match (A*M) (selectors K q (l+1)) d p L i (a l i) (k l i)) ∧
      (∑ l ∈ range N, ∑ i, (d (k l i)-d (i.val+1))/2) =
        (∑ j, (d 0-d (j.val+1)) * pivotSum M (selectors K q) N j)/2 := by
  have hM : M.det ≠ 0 := (hm.map Matrix.detMonoidHom).ne_zero
  obtain ⟨T,hT⟩ := matrix_chart (A*M) (by rw [det_mul]; exact mul_ne_zero ha hM)
  choose a k hmatch hsum using fun l => integral_match T (A*M) hT (selectors K q (l+1))
    d hd hn hb hu (fun _ hx v j => (selectors_bound q hx v j).trans hb) hp hB L
  refine ⟨a,k,hmatch,?_⟩
  simp_rw [hsum,← sum_div]
  rw [sum_comm]
  refine congrArg (· / 2) (sum_congr rfl fun j _ => ?_)
  unfold pivotSum increase
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  erw [triangular_flag A M hl ha hM (j.val+1),triangular_flag A M hl ha hM j.val]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.match_layers

