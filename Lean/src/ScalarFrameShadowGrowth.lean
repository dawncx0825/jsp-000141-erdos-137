import ScalarFrameShadowFactors

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

open Real
section
omit [NumberField K]
variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K))

def Within (w : ℝ) (x : 𝓞 K) := ∀ i, |(b.equivFun x i : ℝ)| ≤ exp w

def expandCost (S : Type) := log ((Nat.card S:ℝ)+1)

theorem expand_nonneg (S : Type) : 0 ≤ expandCost S :=
  log_nonneg (by simp)

theorem Within.mono {w u : ℝ} {x : 𝓞 K}
    (hx : Within b w x) (hw : w ≤ u) : Within b u x :=
  fun i => (hx i).trans (exp_le_exp.mpr hw)

theorem Within.addMany {T : Type} [Fintype T] {w : ℝ} {x : T → 𝓞 K}
    (hx : ∀ t, Within b w (x t)) : Within b (expandCost T+w) (∑ t, x t) := by
  intro i
  rw [map_sum,Finset.sum_apply,Int.cast_sum,exp_add,expandCost,exp_log (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun t _ => hx t i)).trans ?_)
  rw [sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

theorem Within.smulZ {w u : ℝ} {k : ℤ} {x : 𝓞 K} (hx : Within b w x)
    (hk : |(k:ℝ)| ≤ exp u) : Within b (u+w) (k • x) := by
  intro i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,Int.cast_mul,abs_mul,exp_add]
  exact mul_le_mul hk (hx i) (abs_nonneg _) (exp_pos _).le

def table (p : S × S) : Vec K 1 := fun _ => b p.1 * b p.2

def multCost := expandCost S + (expandCost S + radius b (table b))

theorem mult_nonneg : 0 ≤ multCost b := add_nonneg (expand_nonneg S)
  (add_nonneg (expand_nonneg S) (radius_nonneg b _))

theorem reconstruct (x : 𝓞 K) : x = ∑ i, b.equivFun x i • b i := by
  rw [← Module.Basis.equivFun_symm_apply,b.equivFun.symm_apply_apply]

theorem Within.mul {w u : ℝ} {x y : 𝓞 K}
    (hx : Within b w x) (hy : Within b u y) :
    Within b (w+u+multCost b) (x*y) := by
  rw [show w+u+multCost b =
    expandCost S+(expandCost S+(w+(u+radius b (table b)))) by unfold multCost; ring]
  conv => arg 3; rw [reconstruct b x,reconstruct b y,Finset.sum_mul]
  refine Within.addMany b fun i => ?_
  rw [Finset.mul_sum]
  refine Within.addMany b fun j => ?_
  rw [smul_mul_assoc,mul_smul_comm]
  exact Within.smulZ b (Within.smulZ b (fits b (table b) (i,j) 0) (hy j)) (hx i)

def coeffCost (p : Vec K n) := radius b (fun _ : Unit => p) + multCost b + expandCost (Fin n)

theorem coeff_nonneg (p : Vec K n) : 0 ≤ coeffCost b p :=
  add_nonneg (add_nonneg (radius_nonneg b _) (mult_nonneg b)) (expand_nonneg _)

theorem within_lin (p : Vec K n) {w : ℝ} {y : Vec K n} (hy : ∀ i, Within b w (y i)) :
    Within b (w+coeffCost b p) (lin p y) := by
  rw [show w+coeffCost b p = expandCost (Fin n) +
    (radius b (fun _ : Unit => p)+w+multCost b) by unfold coeffCost;ring]
  exact Within.addMany b fun i => Within.mul b (fits b (fun _ : Unit => p) () i) (hy i)
end

end
end Erdos137.Scalar.Frame.Cold.Shadow
