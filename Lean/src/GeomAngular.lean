import GeomOrdinaryModel

/- The affine correction for an ordinary path leaves precisely the
   barycentre times the common small deformation variable. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (s : Strand G D n) {κ M : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E)
  {b : ℕ} (z : (routing G P g n).Vars b → ℂ) [Fintype X]
  (σ : AlgebraicClosure E →+* ℂ) (hσ : σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)

attribute [local instance] seedFinite

def output (T : ℝ) (x : ((G.mux P).grid g n).Assign b) :=
  let R := routing G P g n
  (exp (-C) : ℂ) * MvPolynomial.eval₂Hom σ z
    (R.ordinary T b (path G s) x + warp (R.subtract b (path G s)))

def residual :=
  (exp (-C) : ℂ) * (z none * (routing G P g n).shift b (path G s) σ z)

include hσ
set_option maxHeartbeats 800000 in
theorem output_eq (T : ℝ) (x : ((G.mux P).grid g n).Assign b) :
    output G P g s C z σ T x = centered G P g s C v z σ x + residual G P g s C z σ := by
  unfold output
  dsimp only
  rw [Routing.translate_eval,mul_add]
  congr 1
  unfold centered Ordinary.column
  rw [Fintype.sum_prod_type_right,Fintype.sum_option,mul_add]
  congr 1
  · rw [Fin.sum_univ_castSucc,Routing.terminal,mul_zero,add_zero,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Routing.sample _ _ v σ hσ]
    unfold letter Routing.wave
    simp only [mul_assoc]
    rfl
  · rw [Fintype.sum_prod_type_right,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Routing.noise_sample _ _ v σ hσ]
    unfold letter Routing.wave
    simp only [mul_assoc]
    rfl

omit hσ

def cap (w : Win E A) (v : InfinitePlace E) : ℝ :=
  v (w.d : E) * max 1 ‖v.embedding (Routing.mean w)‖

omit [Fintype D] [DecidableEq D] in
theorem expected_le (w : Win E A) (d : ℕ) (o : Option (↥w.cut.parts)) (j : Fin (d+1))
    (b : ℕ) : ‖v.embedding ((w.d:E) * (if o.isSome then (Nat.card (Seed b) : E)⁻¹
      else if j = Fin.last d then 0 else Routing.mean w))‖ ≤ cap w v := by
  rw [map_mul,norm_mul,cap,← InfinitePlace.norm_embedding_eq]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split
  · rw [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.card_pos (α := Seed b)))).trans
      (le_max_left _ _)
  split
  · simp only [map_zero,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · exact le_max_right _ _

def envelope (ρ : Routing.Radii ((G.mux P).grid g n)) :=
  let R := routing G P g n
  exp (-C) * ∑ t, exp (∑ j ∈ R.path (path G s) (R.slot (path G s) t),
    adjust G P g C ρ (path G s) j) * cap (P.win s.1) v

include hσ
theorem residual_le (ρ : Routing.Radii ((G.mux P).grid g n))
    (hz : OnTorus G P g C z κ M ρ) :
    ‖residual G P g s C z σ‖ ≤ exp (-M/κ)*envelope G P g s C v ρ := by
  have hh : ‖z none‖ = exp (-M/κ) := hz none
  rw [residual,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),hh,envelope]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (exp_pos _).le
  unfold Routing.shift
  refine (norm_sum_le ..).trans (sum_le_sum fun t _ => ?_)
  rw [norm_mul]
  refine mul_le_mul (le_of_eq ?_) ?_ (norm_nonneg _) (exp_pos _).le
  · unfold OnTorus at hz
    simp only [Routing.wave,norm_prod,hz,← Real.exp_sum]
    rfl
  · have he (a : E) : σ (algebraMap E (AlgebraicClosure E) a) = v.embedding a :=
      DFunLike.congr_fun hσ a
    rw [he]
    exact expected_le v (P.win s.1) (n+1) t.2 t.1 b

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.output_eq
#print axioms Erdos137.Relative.Multiplex.Gather.residual_le
