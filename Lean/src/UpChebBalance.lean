import UpChebLimit
import UpBalanced
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open scoped Topology Classical
noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J] [Nonempty J] {b : ℝ} (m : Mesh b) (φ : J → Gal(E/ℚ))
    (A : ↥m.s → ℕ) (h : Distribution E) (hin : Function.Injective φ)

def halfRate (E J : Type) [Field E] [NumberField E] [Fintype J] :=
  (Fintype.card J:ℝ) * nominal m E A / 2

theorem rescale {ε s M a x : ℝ} (hM : 0 < M) (hs : 0 < s)
    (h : |x/s - a| < ε/2/M) :
    |M*x - 2*(M*a/2)*s| ≤ ε/2*s := by
  have hh := (lt_div_iff₀ hM).mp h
  have hr := mul_le_mul_of_nonneg_right hh.le hs.le
  rw [show M*x - 2*(M*a/2)*s = (x/s-a)*M*s by field_simp,
    abs_mul,abs_mul,abs_of_pos hM,abs_of_pos hs]
  exact hr

include h hin in
theorem balanced_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝 1, 1 ≤ ρ → ∀ᶠ s : ℝ in atTop,
      balanced (chosen m φ ρ s) (poleOrder m φ (fun _ => A) ρ s)
        (indexOf m φ ρ s) (2 * halfRate m A E J * s) (ε/2*s) := by
  have hm : (0:ℝ) < Fintype.card J := by positivity
  have hp := eventually_all.mpr fun j =>
    part_approx m φ (fun _ => A) h hin j (div_pos (half_pos he) hm)
  filter_upwards [hp] with ρ ht
  intro hρ
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun j => ht j hρ] with s hs h'
  exact fun j => rescale hm hs (h' j)

theorem all_large {ρ : ℝ} (hρ : 0 < ρ) {P : FinPlace E → Prop}
    (hgood : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ s : ℝ in atTop, ∀ v ∈ chosen m φ ρ s, P v := by
  have hv := over_cofinite hgood
  have hc := eventually_all.mpr fun x : ↥m.s => cut_away (m.band x) hρ hv
  filter_upwards [hc] with s hs
  intro v hmem
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hmem
  exact hs i.2 _ ((selected_iff ..).mp hi).1 v rfl

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.balanced_limit
#print axioms Erdos137.PrimeSplit.all_large
