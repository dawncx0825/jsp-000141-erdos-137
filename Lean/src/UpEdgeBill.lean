import UpRms
import UpCatalog

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice Finset NumberField Real Filter Erdos137.Relative.Joint
open scoped Classical BigOperators Topology
noncomputable section

theorem Padding.mono (p : Padding) {x y : ℝ} (h : x ≤ y) : p.edgeRate x ≤ p.edgeRate y :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (sub_nonneg.mpr p.small.le)

def border (B : Band) (p : Padding) (R : ℝ) :=
  (1/(p.z*B.lo)+1/B.hi)*p.edgeRate R

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {b : ℕ} {ω : ℝ} (C : Current E A b ω)
  (i : Fin b) (g : Gal(E/ℚ)) (B : Band) (p : Padding) (H : ℝ)
  [Finite X] {κ Y : ℝ}

theorem edge_one (h : C.square ≤ Y^2) (hk : 0 < κ) :
    κ * (p.extra (C.mark i g) (B.scale κ hk) H).fee ≤
      ω * border B p (log (1 + Y^2*b)/2) := by
  rw [p.scale_extra,p.extra_fee]
  change (C.I i).mass * _ * _ ≤ _
  conv => rhs; lhs; rw [← C.mass i]
  rw [border,← mul_assoc]
  apply mul_le_mul_of_nonneg_left (p.mono (C.rms_cap i g h))
  exact mul_nonneg (C.I i).mass_pos.le (add_nonneg
    (one_div_nonneg.mpr (mul_pos p.pos B.pos).le) (one_div_nonneg.mpr B.hi_pos.le))

def edges (J : Pieces E) (p : Padding) (R : ℝ) :=
  ∑ j, border (J.band j) p R

omit [Finite X] in
theorem edges_zero (J : Pieces E) {β : Type} {f : Filter β} (d : β → Padding) (R : β → ℝ)
    (hz : Tendsto (fun a => (d a).z) f (𝓝 1))
    (hr : Tendsto (fun a => (1-(d a).z)*R a) f (𝓝 0)) :
    Tendsto (fun a => edges J (d a) (R a)) f (𝓝 0) := by
  simpa only [edges,border,sum_const_zero] using
    tendsto_finsetSum univ fun i _ => Padding.extra_limit d R (J.band i) hz hr

theorem edge_batch {t c : ℝ} (m : Mesh t) (W : Price.Actual E)
    (hn : Nonempty (m.Marked W)) (hb : 0 < b) (hc : 0 < c)
    (hk : 0 < κ) (hy : 0 ≤ Y) (h : C.square ≤ Y^2) :
    let J := m.pieces W hn (mul_pos hc hk)
    κ * (edgeTest (C.batch J H hb hy) p).fee ≤
      ω * b * edges (m.pieces W hn hc) p (log (1 + Y^2*b)/2) := by
  intro J
  unfold edgeTest
  simp only [map_sum,mul_sum]
  let K := m.pieces W hn hc
  let r := log (1 + Y^2*b)/2
  trans ∑ _i : Fin b, ω * edges K p r
  · refine sum_le_sum fun i _ => ?_
    unfold edges
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have he := edge_one C i (K.label j) (K.band j) p H h hk
    simp only [K,Mesh.pieces,Band.scale_scale,mul_comm κ c] at he
    exact he
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (b:ℝ) * (ω * edges K p r) ≤ ω*b*edges K p r
    exact le_of_eq (by ring)

end
end Erdos137.Up
#print axioms Erdos137.Up.edge_batch
#print axioms Erdos137.Up.edges_zero
