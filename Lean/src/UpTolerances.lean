import UpUniformEdge
import UpMassError

namespace Erdos137.Up
open Filter Real Erdos137.Price
open scoped Classical Topology
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

theorem tolerances {β : Type} {f : Filter β} (q : β → Padding) (R s : β → ℝ)
    (b : β → ℕ) (K : ℝ)
    (hz : Tendsto (fun a => (q a).z) f (𝓝 1))
    (hr : Tendsto (fun a => (1-(q a).z)*R a) f (𝓝 0))
    (hb : Tendsto (fun a => (1-(q a).z)*log (1+(b a:ℝ))) f (𝓝 0))
    (hs : Tendsto (fun a => s a*(1+R a)) f (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ a in f,
      (∀ i l (hi : live A.m (fun i => (D i).V l) i),
        edges (A.m.pieces ((D i).V l) hi (portion_pos l)) (q a) (R a+log (1+(b a:ℝ))/2) ≤ d) ∧
      rowCount I X Z * (2*d+s a*(K*(1+R a))) ≤ δ/4 := by
  let N := rowCount I X Z
  have hN : 0 ≤ N := by unfold N rowCount; positivity
  let d := δ/(16*(N+1))
  have hd' : 0 < d := by unfold d; positivity
  have he : Tendsto (fun a => (1-(q a).z)*(R a+log (1+(b a:ℝ))/2)) f (𝓝 0) := by
    simpa only [mul_add,← mul_div_assoc,zero_div,add_zero] using hr.add (hb.div_const 2)
  have hh : ∀ᶠ a in f, ∀ l i (hi : live A.m (fun i => (D i).V l) i),
        edges (A.m.pieces ((D i).V l) hi (portion_pos l)) (q a) (R a+log (1+(b a:ℝ))/2) ≤ d :=
    eventually_all.mpr fun l => all_edges A.m (fun i => (D i).V l) (fun _ => portion l)
      (fun _ => portion_pos l) q _ hz he hd'
  have hp : N*(2*d+0) < δ/4 := by
    dsimp only [d]
    field_simp
    nlinarith
  have hlim : Tendsto (fun a => N*(2*d+s a*(K*(1+R a)))) f (𝓝 (N*(2*d+0))) := by
    have hs' : Tendsto (fun a => s a*(K*(1+R a))) f (𝓝 0) := by
      simpa only [mul_zero,mul_left_comm K] using hs.const_mul K
    exact (hs'.const_add _).const_mul _
  refine ⟨d,hd',?_⟩
  filter_upwards [hh,hlim.eventually (gt_mem_nhds hp)] with a ha hb'
  exact ⟨fun i l => ha l i,le_of_lt hb'⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.tolerances
