import UpDispersion
import UpElementary
import ShiftBase
import OAI.NumberTheory.Beal.Band

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory Real
open scoped Classical
noncomputable section

theorem shared_mesh {I : Type} [Fintype I] {b : ℝ} (hb : 1 < b)
    (W : I → JumpTest) : ∃ m : Mesh b, ∀ i, knots 1 b (W i) ⊆ m.s := by
  let s := insert 1 (univ.biUnion (fun i => knots 1 b (W i)))
  have hs (x : ℝ) (hx : x ∈ s) : 1 ≤ x ∧ x < b := by
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨le_rfl,hb⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact knots_bounds _ _ _ hi
  obtain ⟨m,hm⟩ := mesh_exists s (mem_insert_self ..) hs
  refine ⟨m,fun i => ?_⟩
  rw [hm]
  exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)

namespace Mesh
variable {b : ℝ} (m : Mesh b) (J : JumpTest)

def band (x : ↥m.s) : OAI.NumberTheory.Beal.Band :=
  ⟨x,m.right x,zero_lt_one.trans_le (m.ge x x.property),m.lt x x.property⟩

theorem separation {x y : ↥m.s} (h : x ≠ y) :
    (m.band x).hi ≤ (m.band y).lo ∨ (m.band y).hi ≤ (m.band x).lo := by
  rcases lt_or_gt_of_ne (fun h' : x.val = y.val => h (Subtype.ext h')) with h'|h'
  · exact Or.inl (m.apart _ x.property _ y.property h')
  · exact Or.inr (m.apart _ y.property _ x.property h')

theorem first_eq (h : knots 1 b J ⊆ m.s) :
    Pair.first 1 b J.eval = ∑ x : ↥m.s, J.eval x * (m.band x).len := by
  rw [Pair.first,m.split _ (fun z hz _ => (Pair.eval_first J one_pos hz).int),
    Finset.sum_subtype (p:=(· ∈ m.s)) m.s (fun _ => Iff.rfl)]
  refine sum_congr rfl fun x _ => ?_
  have hx : 0 < x.val := (m.band x).pos
  have hy : 0 < m.right x := (m.band x).hi_pos
  trans ∫ u in x.val..m.right x, J.eval x * (1/u)
  · refine intervalIntegral.integral_congr_Ioo_of_le (m.lt _ x.property).le fun u hu => ?_
    rw [m.stable J h x.property hu.1.le hu.2,mul_one_div]
  · rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos hx hy]
    rfl

theorem second_eq (h : knots 1 b J ⊆ m.s) :
    Pair.second 1 b J.eval = ∑ x : ↥m.s, J.eval x * (m.band x).width := by
  rw [Pair.second,m.split _ (fun z hz _ => (Pair.eval_second J one_pos hz).int),
    Finset.sum_subtype (p:=(· ∈ m.s)) m.s (fun _ => Iff.rfl)]
  refine sum_congr rfl fun x _ => ?_
  have hx : 0 < x.val := (m.band x).pos
  have hy : 0 < m.right x := (m.band x).hi_pos
  trans ∫ u in x.val..m.right x, J.eval x * (1/u^2)
  · refine intervalIntegral.integral_congr_Ioo_of_le (m.lt _ x.property).le fun u hu => ?_
    rw [m.stable J h x.property hu.1.le hu.2,mul_one_div]
  · rw [intervalIntegral.integral_const_mul,inv_integral hx hy]
    rfl

end Mesh
end
end Erdos137.Up
#print axioms Erdos137.Up.shared_mesh
#print axioms Erdos137.Up.Mesh.first_eq
#print axioms Erdos137.Up.Mesh.second_eq


namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory Real Erdos137.Price NumberField
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M X Z : ℕ}
  [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))

structure Arrangement where
  m : Mesh t
  entry : ∀ i σ, knots 1 t (V i σ) ⊆ m.s
  exit : ∀ i σ, knots 1 t (U i σ) ⊆ m.s
  bits : ∀ i l σ, knots 1 t ((D i).V l σ) ⊆ m.s

theorem arrange (ht : 1 < t) : Nonempty (Arrangement hζ V U fee D) := by
  let W : I × Gal(E/ℚ) × (Bool ⊕ Parts X Z) → JumpTest :=
    fun a => Sum.elim (fun b => if b then V a.1 a.2.1 else U a.1 a.2.1)
      (fun l => (D a.1).V l a.2.1) a.2.2
  obtain ⟨m,hm⟩ := shared_mesh ht W
  exact ⟨m,fun i σ => hm (i,σ,.inl true),fun i σ => hm (i,σ,.inl false),
    fun i l σ => hm (i,σ,.inr l)⟩

namespace Mesh
variable (m : Mesh t) (W : Actual E)
def active (σ : Gal(E/ℚ)) : Finset ↥m.s :=
  univ.filter fun x => (W σ).eval x = 1

theorem is_marked (hb : ∀ σ u, 0 < u → (W σ).eval u = 0 ∨ (W σ).eval u = 1)
    (σ : Gal(E/ℚ)) (f : ↥m.s → ℝ) :
    (∑ x ∈ m.active W σ, f x) = ∑ x : ↥m.s, (W σ).eval x * f x := by
  rw [active,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rcases hb σ x (m.band x).pos with e|e <;> simp [e]

theorem active_log (h : ∀ σ, knots 1 t (W σ) ⊆ m.s)
    (hb : ∀ σ u, 0 < u → (W σ).eval u = 0 ∨ (W σ).eval u = 1)
    (c : ℝ) (hc : 0 < c) :
    (∑ σ, ∑ x ∈ m.active W σ, ((m.band x).scale c hc).len) = (packet hζ 1 t W).B := by
  change _ = galLog 1 t W
  rw [galLog]
  refine sum_congr rfl fun σ _ => ?_
  simp only [OAI.NumberTheory.Beal.Band.len_scale]
  rw [m.is_marked W hb σ,m.first_eq (W σ) (h σ)]

theorem active_rank (h : ∀ σ, knots 1 t (W σ) ⊆ m.s)
    (hb : ∀ σ u, 0 < u → (W σ).eval u = 0 ∨ (W σ).eval u = 1)
    (c : ℝ) (hc : 0 < c) :
    (∑ σ, ∑ x ∈ m.active W σ, ((m.band x).scale c hc).width) = (packet hζ 1 t W).R / c := by
  change _ = galRank 1 t W / c
  rw [galRank,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  simp only [OAI.NumberTheory.Beal.Band.width_scale]
  rw [← sum_div,m.is_marked W hb σ,m.second_eq (W σ) (h σ)]

end Mesh

namespace Arrangement
variable {hζ V U fee D} (a : Arrangement hζ V U fee D)

def orders (i : I) (σ : Gal(E/ℚ)) (x : ↥a.m.s) : ℕ :=
  (univ.filter (fun l => x ∈ a.m.active ((D i).V l) σ)).card

theorem orders_spec (i : I) (σ : Gal(E/ℚ)) (x : ↥a.m.s)
    {u : ℝ} (hu : u ∈ a.m.band x) :
    (a.orders i σ x:ℝ) = (V i σ).eval u := by
  rw [← (D i).exactSum σ u,orders,← sum_boole]
  refine sum_congr rfl fun l _ => ?_
  rw [a.m.stable _ (a.bits i l σ) x.property hu.1 hu.2]
  rcases (D i).bit l σ x (a.m.band x).pos with e|e <;> simp [Mesh.active,e]

end Arrangement
end
end Erdos137.Up
#print axioms Erdos137.Up.arrange
#print axioms Erdos137.Up.Mesh.active_rank
#print axioms Erdos137.Up.Arrangement.orders_spec
