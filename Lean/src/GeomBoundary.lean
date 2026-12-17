import GeomClock

/- Uniform control of the terminal costs on the rectangular grid.
   In the i-th coordinate the terminal contributions have relative
   mass at most r_i^n. This does not require generic endpoints. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice WindowPrice.Mux Sensor Finset Filter
open scoped Classical BigOperators Topology
variable {K X D : Type} [Field K] {A : Env X}
  [Fintype D] [DecidableEq D] (P : Mux K A Unit D 1) (g : Factor) (n : ℕ)

def mass : ℝ := ∑ s : WindowProtocol D n, (P.factor g s).val
def tip (p : Path D n) : ℝ := (P.factor g (page p (Fin.last n))).val

theorem tip_eq (p : Path D n) :
    tip P g n p = (P.factor g (page p 0)).val * ratio (P.base p.1)^n :=
  line_val P g p.1 p.2 (Fin.last n)

theorem starts_le (i : D) :
    (∑ f : Fiber n i, (P.factor g (line i (0,f))).val) ≤ mass P g n := by
  unfold mass
  rw [← (line i).sum_comp (fun s => (P.factor g s).val),Fintype.sum_prod_type_right]
  refine sum_le_sum fun f _ => ?_
  exact single_le_sum (f := fun j => (P.factor g (line i (j,f))).val)
    (fun j _ => (P.factor g (line i (j,f))).property.le) (mem_univ 0)

theorem terminal_le (i : D) :
    (∑ f : Fiber n i, tip P g n ⟨i,f⟩) ≤ mass P g n * ratio (P.base i)^n := by
  simp only [tip_eq,← sum_mul]
  exact mul_le_mul_of_nonneg_right (starts_le P g n i) (pow_nonneg (ratio_pos _).le _)

def tail (c : D → ℝ) := ∑ i, |c i| * ratio (P.base i)^n

theorem charge (c : D → ℝ) :
    (∑ p : Path D n, tip P g n p * c p.1) ≤ mass P g n * tail P n c := by
  rw [Fintype.sum_sigma,tail,mul_sum]
  refine sum_le_sum fun i _ => ?_
  change (∑ f : Fiber n i, tip P g n ⟨i,f⟩ * c i) ≤ _
  rw [← sum_mul]
  have hn : 0 ≤ ∑ f : Fiber n i, tip P g n ⟨i,f⟩ :=
    sum_nonneg fun f _ => (P.factor g (line i (Fin.last n,f))).property.le
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) hn).trans
    ((mul_le_mul_of_nonneg_right (terminal_le P g n i) (abs_nonneg _)).trans_eq ?_)
  ring

omit [DecidableEq D] in
theorem tail_limit (c : D → ℝ) : Tendsto (fun a => tail P a c) atTop (𝓝 0) := by
  have he := tendsto_finsetSum univ (fun i (_ : i ∈ univ) =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos (P.base i)).le
      (ratio_lt (P.base i))).const_mul |c i|)
  simpa only [tail,mul_zero,sum_const_zero] using he

theorem small (c : D → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t : Factor, (∑ p : Path D m, tip P t m p * c p.1) ≤ mass P t m * ε := by
  filter_upwards [(tail_limit P c).eventually_le_const he] with m hm t
  exact (charge P t m c).trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun s _ => (P.factor t s).property.le))

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.small
