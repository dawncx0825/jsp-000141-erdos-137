import ScalarBlockMetric
import UpGrowing

/- A common graph scale for the entire schedule. A bound of the form
C (n+1)^d on each input energy is allowed, uniformly in the cut. -/
namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Erdos137.Up Erdos137.Scalar.Sink
open NumberField Real Finset Filter Matrix
open scoped Classical MatrixOrder ComplexOrder Topology
noncomputable section

def growth (B : ℝ) (d n : ℕ) := (1+|B|)*(max 1 (n:ℝ))^d

theorem growth_ge (B : ℝ) (d n : ℕ) : 1 ≤ growth B d n :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
    (one_le_pow₀ (le_max_left _ _))

theorem growth_slow (B : ℝ) (d : ℕ) : Slow (growth B d) := by
  refine ⟨Eventually.of_forall (growth_ge B d),?_⟩
  have ha : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => log (1+|B|)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := hb.add (ha.const_mul (d:ℝ))
  rw [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [growth,max_eq_right hn',Real.log_mul (by positivity) (by positivity),Real.log_pow,
    add_div,mul_div_assoc]

variable {G K I : Type} [Field K] [Fintype I] {X : ℕ} (F : Family G K I X)

abbrev Inputs (r n k : ℕ) := Σ i, Fin (spanLines r n (Fintype.card (F.J i))) × Fin (6*k+3)

def factor (r k : ℕ) := ∑ i, (1+r*(2*Fintype.card (F.J i)))*(6*k+3)

theorem inputs_card (r n k : ℕ) :
    Fintype.card (Inputs F r n k) = factor F r k * (n+1) := by
  rw [Fintype.card_sigma,factor,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,spanLines,mul_right_comm]

def allowance (r k : ℕ) (C : ℝ) (d : ℕ) :=
  growth ((factor F r k:ℝ)*C*2^(d+1)) (d+1)

theorem allowance_slow (r k : ℕ) (C : ℝ) (d : ℕ) :
    Slow (allowance F r k C d) := growth_slow _ _

theorem allowance_sq (r k n : ℕ) (C : ℝ) (d : ℕ) (hc : 0 ≤ C) :
    (Fintype.card (Inputs F r n k):ℝ) * (C*((n:ℝ)+1)^d) ≤ (allowance F r k C d n)^2 := by
  let a := max 1 (n:ℝ)
  have h : (n:ℝ)+1 ≤ 2*a := by
    unfold a
    linarith [le_max_left (1:ℝ) n,le_max_right (1:ℝ) n]
  have ha : 1 ≤ allowance F r k C d n := growth_ge .. 
  refine le_trans ?_ (le_self_pow₀ ha (by decide : (2:ℕ) ≠ 0))
  rw [inputs_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ = (factor F r k:ℝ)*C*((n:ℝ)+1)^(d+1) := by rw [pow_succ]; ring
    _ ≤ (factor F r k:ℝ)*C*(2*a)^(d+1) := by gcongr
    _ = ((factor F r k:ℝ)*C*2^(d+1))*a^(d+1) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one)) (by unfold a; positivity)

variable {E J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]

omit [NumberField E] in
theorem schedule_frame (r k n : ℕ) (C : ℝ) (d : ℕ) (hc : 0 ≤ C)
    (A : InfinitePlace E → Matrix (Fin 2) (Fin 2) ℂ) (ha : ∀ v, ‖(A v).det‖ = 1)
    (rows : Inputs F r n k → Coordinates n J → E)
    (h : ∀ v i, cost v (blocks J (mainBlock n (A v))) (rows i) ≤ C*((n:ℝ)+1)^d)
    (v : InfinitePlace E) :
    let R := targetRows v (allowance F r k C d n) rows
    (blockForm n J A v - Rᴴ*R).PosSemidef :=
  fits v _ (blocks_det J _ (main_ne n _ (ha v))) _ _ rows
    (zero_lt_one.trans_le (growth_ge ..)) (h v) (allowance_sq F r k n C d hc)

end
end Erdos137.Scalar.Frame
