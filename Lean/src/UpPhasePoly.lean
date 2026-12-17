import UpPhaseClosed
import UpPhaseTaylor
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.UniformSpace.UniformApproximation
namespace Erdos137.Relative.Hermite
open Finset Filter MvPolynomial
open scoped Classical
noncomputable section
variable {X α : Type} [TopologicalSpace X] (z : X → α → ℂ)

def PolyLimit (f : X → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : MvPolynomial α ℂ, ∀ x, ‖eval (z x) P - f x‖ < ε

theorem PolyLimit.poly (P : MvPolynomial α ℂ) :
    PolyLimit z (fun x => eval (z x) P) :=
  fun _ h => ⟨P,fun x => by simpa using h⟩

variable {z}

theorem PolyLimit.continuous (hz : Continuous z) {f : X → ℂ} (hf : PolyLimit z f) :
    Continuous f := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε,hε,h⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨P,hP⟩ := hf ε hε
  refine ⟨_,(MvPolynomial.continuous_eval P).comp hz,fun x => h ?_⟩
  change dist (f x) (eval (z x) P) < ε
  rw [dist_comm,dist_eq_norm]
  exact hP x

variable [CompactSpace X]

theorem PolyLimit.mul (hz : Continuous z) {f g : X → ℂ}
    (hf : PolyLimit z f) (hg : PolyLimit z g) : PolyLimit z (fun x => f x * g x) := by
  intro ε hε
  have approx (u v : X → ℂ) (hu : PolyLimit z u) (hv : Continuous v) :
      ∃ P : MvPolynomial α ℂ, ∀ x, ‖(eval (z x) P - u x) * v x‖ < ε/2 := by
    obtain ⟨B,hB⟩ := (isCompact_range hv.norm).bddAbove
    have hp : 0 < |B|+1 := by positivity
    obtain ⟨P,hP⟩ := hu (ε/2 / (|B|+1)) (by positivity)
    refine ⟨P,fun x => ?_⟩
    rw [norm_mul]
    have hle : ‖v x‖ ≤ |B|+1 := (hB (Set.mem_range_self x)).trans
      ((le_abs_self B).trans (by linarith))
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hp).mp (hP x))
  obtain ⟨P,hP⟩ := approx f g hf (hg.continuous hz)
  obtain ⟨Q,hQ⟩ := approx g _ hg ((MvPolynomial.continuous_eval P).comp hz)
  refine ⟨P*Q,fun x => ?_⟩
  rw [map_mul,show eval (z x) P * eval (z x) Q - f x*g x =
    (eval (z x) P - f x)*g x + (eval (z x) Q - g x)*eval (z x) P by ring]
  exact (norm_add_le ..).trans_lt ((add_lt_add (hP x) (hQ x)).trans_eq (add_halves ε))

theorem poly_closed (hz : Continuous z) : ClosedFamily (PolyLimit z) where
  const c ε he := ⟨C c, fun _ => by simpa using he⟩
  add := by
    intro f g hf hg ε he
    obtain ⟨P,hP⟩ := hf _ (half_pos he)
    obtain ⟨Q,hQ⟩ := hg _ (half_pos he)
    refine ⟨P+Q,fun x => ?_⟩
    rw [map_add,add_sub_add_comm]
    exact (norm_add_le ..).trans_lt ((add_lt_add (hP x) (hQ x)).trans_eq (add_halves ε))
  mul := PolyLimit.mul hz
  cont := PolyLimit.continuous hz
  approx := by
    intro f h ε he
    obtain ⟨g,hg,hg'⟩ := h _ (half_pos he)
    obtain ⟨P,hP⟩ := hg _ (half_pos he)
    exact ⟨P,fun x => (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans_lt
      ((add_lt_add (hP x) (hg' x)).trans_eq (add_halves ε))⟩

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.poly_closed
