import UpChebEdgePrice
namespace Erdos137.Calibration.Edge.Menu
open NumberField Finset Erdos137.Scalar.Frame Polar Real
open scoped Classical BigOperators
noncomputable section
variable {K α β σ : Type} [Field K] [NumberField K] {G n : ℕ} [NeZero n]
  (C : Menu K α β σ G n) (d : History G σ)
  (M : Fin G → Factor K n) (k : ℕ)
local notation "wd" => (fun _ : Fin G => n)
local notation "R₀" => C.ledger d
local notation "S₀" => C.scale d

def baseRate (p : Fin G) := 𝔼 j, ∑ τ, C.weight τ p j

omit [NeZero n] in
theorem rate_mean (hu : ∀ i, IsUnit (M i)) (p : Fin G) :
    (𝔼 j, localRate (m:=wd) M R₀ C.N S₀ p j) = C.baseRate p := by
  unfold baseRate
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,
    localRate_total M R₀ C.N S₀ (fun _ => 1) hu (fun _ => isUnit_one)
      (C.scale_pos _) (C.order _) p]
  simp_rw [C.rate_one d (fun _ => 1) p rfl]

theorem original_eq (w : Fin G → Fin n) :
    original R₀ C.r S₀ k w = (∑ τ, (log (C.r τ) - log k)) +
      ∑ i, ∑ τ, C.weight τ i (w i) := by
  have eq : ∑ i, C.credit d i (w i) = units R₀ w := by
    unfold credit units
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by simp [ledger]
  have h := C.pos
  have hdim : (Module.finrank ℚ K:ℝ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have hsize (τ : K →+* ℂ) : Real.log (size (m:=wd) C.r S₀ τ w) =
    Real.log (C.r τ) + ∑ i, (C.weight τ i (w i) + C.credit d i (w i)/Module.finrank ℚ K) := by
    rw [size,Real.log_mul (h τ).ne' (prod_pos (fun i _ => C.scale_pos d τ i (w i))).ne',
      Real.log_prod (fun i _ => (C.scale_pos d τ i (w i)).ne')]
    simp only [scale,Real.log_exp]
  unfold original
  simp only [hsize,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  rw [sum_comm (f:=fun τ i => C.weight τ i (w i)),← sum_div,eq,mul_div_cancel₀ _ hdim]
  ring

def slope (k : ℕ) := (∑ τ, (log (C.r τ) - log k)) + ∑ i, C.baseRate i

theorem original_mean :
    (𝔼 w, original R₀ C.r S₀ k w) = C.slope k := by
  simp_rw [C.original_eq d k]
  rw [expect_add_distrib,expect_const univ_nonempty,expect_sum_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  exact coord_average (m:=wd) i (fun j => ∑ τ, C.weight τ i j)

def offset (p : Fin G) (k : ℕ) := C.slope k - C.baseRate p

theorem offset_eq (hu : ∀ i, IsUnit (M i)) (p : Fin G) :
    offsetPrice (m:=wd) M R₀ C.N C.r S₀ p k = C.offset p k := by
  rw [offsetPrice,C.rate_mean d M hu p,C.original_mean,offset]

end
end Erdos137.Calibration.Edge.Menu
#print axioms Erdos137.Calibration.Edge.Menu.original_eq
#print axioms Erdos137.Calibration.Edge.Menu.offset_eq
