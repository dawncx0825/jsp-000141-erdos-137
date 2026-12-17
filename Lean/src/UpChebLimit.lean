import UpChebPortion
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open scoped Topology Classical
noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J] [Nonempty J] {b : ℝ} (m : Mesh b) (φ : J → Gal(E/ℚ))
    (A : J → ↥m.s → ℕ) (h : Distribution E) (hin : Function.Injective φ)

def yieldAt (E : Type) [Field E] [NumberField E] (B : ↥m.s → ℕ) (ρ : ℝ) :=
  ∑ x, (B x:ℝ)*(1 / (Fintype.card Gal(E/ℚ):ℝ)*thick (m.band x) ρ)

def nominal (E : Type) [Field E] [NumberField E] (B : ↥m.s → ℕ) :=
  (∑ x, (B x:ℝ)*(m.band x).width) / (Fintype.card Gal(E/ℚ):ℝ)

theorem yield_limit (B : ↥m.s → ℕ) :
    Tendsto (yieldAt m E B) (𝓝 1) (𝓝 (nominal m E B)) := by
  unfold yieldAt nominal
  rw [sum_div]
  apply tendsto_finsetSum
  intro x _
  have ht := ((thick_limit (m.band x)).const_mul (1/(Fintype.card Gal(E/ℚ):ℝ))).const_mul (B x:ℝ)
  convert ht using 2
  ring

include h hin in
theorem part_limit (j : J) :
    ∀ᶠ ρ in 𝓝 1, 1 ≤ ρ →
      Tendsto (fun s : ℝ => polePortion (chosen m φ ρ s) (poleOrder m φ A ρ s)
        (indexOf m φ ρ s) j / s) atTop (𝓝 (yieldAt m E (A j) ρ)) := by
  have hb' : ∀ᶠ ρ in 𝓝 1, ∀ x : ↥m.s, 0 ≤ thick (m.band x) ρ :=
    eventually_all.mpr fun x => (thick_limit (m.band x)).eventually
      (le_mem_nhds (m.band x).width_pos)
  filter_upwards [hb'] with ρ hw
  intro hρ
  have ht := tendsto_finsetSum univ fun (x : ↥m.s) _ =>
    (selected_limit (φ j) (m.band x) ρ h (zero_lt_one.trans_le hρ) (hw x)).const_mul (A j x:ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [part_eval m φ A ρ s hin hρ hs,sum_div]
  simp only [chunk, mul_div_assoc]

include h hin in
theorem part_approx (j : J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝 1, 1 ≤ ρ → ∀ᶠ s : ℝ in atTop,
      |polePortion (chosen m φ ρ s) (poleOrder m φ A ρ s)
        (indexOf m φ ρ s) j / s - nominal m E (A j)| < ε := by
  filter_upwards [part_limit m φ A h hin j,
    (Metric.tendsto_nhds.mp (yield_limit (E:=E) m (A j)) _ (half_pos he))] with ρ ht hρ
  intro hle
  filter_upwards [Metric.tendsto_nhds.mp (ht hle) _ (half_pos he)] with s hs
  rw [← Real.dist_eq]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hs hρ).trans_eq (add_halves _))

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.part_approx
#print axioms Erdos137.PrimeSplit.yield_limit
