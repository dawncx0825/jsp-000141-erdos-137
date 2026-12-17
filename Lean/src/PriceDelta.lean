import PriceIntegral
import GeomPull
import GeomSelect

namespace Erdos137.Relative
open NumberField Real Finset Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {F E L K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Field K] [NumberField K]

theorem slot_row [Algebra F L] [IsGalois ℚ L] [IsGalois F L]
    (hF : Module.finrank ℚ F = 2) (v : FinPlace L) (g : Gal(L/F)) (x : L) :
    Price.slotMap v (baseEquiv hF (g,true)) (g.symm x) = emb v 1 x := by
  rw [Price.slot_at,baseEquiv_true]
  change emb v 1 (g (g.symm x)) = _
  rw [AlgEquiv.apply_symm_apply]

def rowDelta (v : FinPlace L) (x : L) := -log (max 1 (v.abv x))

def rowRate (v : FinPlace L) (x : L) (t : ℝ) :=
  ∑ s ∈ range 4, ((v.resPrime.val:ℝ)^s)⁻¹ * mixedRate
    (fun _ => rowDelta v x) (fun _ => 2*rowDelta v x) (t/(v.resPrime.val:ℝ)^s)

theorem row_eval (v : FinPlace L) (x : L) :
    Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1 (rowRate v x) ((79/50)*rowDelta v x) := by
  let p : ℝ := v.resPrime.val
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast v.resPrime.prop.two_le
  let g (_ : ℝ) := rowDelta v x
  let h (_ : ℝ) := 2 * rowDelta v x
  have hi := mixedRate_int (g:=g) (h:=h) intervalIntegrable_const intervalIntegrable_const
  have he (s : ℕ) : Shift.Pair.Eval (1/p) 1
      (fun t => (p^s)⁻¹ * mixedRate g h (t/p^s)) (stripIntegral p s g h) :=
    ⟨((hi.comp_div (pow_pos (by linarith : 0 < p) s).ne').const_mul _).intervalIntegrable,
      by rw [intervalIntegral.integral_const_mul];rfl⟩
  have hu := Shift.Pair.Eval.sum (range 4) (fun s _ => he s)
  rw [stripIntegral_sum hp (g:=g) (h:=h) intervalIntegrable_const intervalIntegrable_const] at hu
  have hz : (∫ t in (3/25:ℝ)..3/10, g t) + (∫ t in (3/10:ℝ)..1, h t) =
      79/50 * rowDelta v x := by
    simp only [g,h,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [hz] at hu
  exact hu

def rowSupport (j : E →+* L) (s : Finset (FinitePlace E)) : Finset (FinPlace L) :=
  s.biUnion (fun v => univ.image (fun w : FinPlace.Above j (place v) => w.val))

theorem rowSupport_iff (j : E →+* L) (s : Finset (FinitePlace E)) (w : FinPlace L) :
    w ∈ rowSupport j s ↔ (w.comap j).mathlib ∈ s := by
  constructor
  · intro h
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    rw [u.property,place_mathlib]
    exact hv
  · intro h
    exact mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨⟨w,(place_recover _).symm⟩,mem_univ _,rfl⟩⟩

theorem row_sum (j : E →+* L) (x : E) (s : Finset (FinitePlace E))
    (h : ∀ v : FinitePlace E, v ∉ s → v x ≤ 1)
    (S : Finset (FinPlace L)) (hs : rowSupport j s ⊆ S) :
    ∑ w ∈ S, w.place.weight * rowDelta w (j x) =
      ∑ v ∈ s, delta v 1 x / degree E := by
  have hm : Set.MapsTo (fun w : FinPlace L => (w.comap j).mathlib) (rowSupport j s) s :=
    fun w hw => (rowSupport_iff j s w).mp hw
  have hz (w : FinPlace L) (_ : w ∈ S) (hw : w ∉ rowSupport j s) :
      w.place.weight * rowDelta w (j x) = 0 := by
    have he := (Up.small_iff _ _).mp (h _ (mt (rowSupport_iff j s w).mpr hw))
    rw [FinPlace.abv_comap] at he
    simp [rowDelta,max_eq_left he]
  rw [← sum_subset hs hz,← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun v hv => ?_
  rw [← neg_neg (delta v 1 x / degree E),← delta_weight,measure,
    ← Place.sum_weight_above j (place v).place,← (FinPlace.aboveEquiv j (place v)).sum_comp,
    sum_mul,← sum_neg_distrib,map_one]
  symm
  apply sum_bij (fun w _ => w.val)
  · intro w _
    apply mem_filter.mpr
    rw [rowSupport_iff,w.property,place_mathlib]
    exact ⟨hv,rfl⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro w hw
    have ha : w.comap j = place v := by rw [← (mem_filter.mp hw).2,place_recover]
    exact ⟨⟨w,ha⟩,mem_univ _,rfl⟩
  · intro w _
    rw [rowDelta,← FinPlace.abv_comap,w.property,mul_neg]
    rfl

theorem mark_small {r q : K} (hr : r^2 = 3)
    (hu : form (rootAt r q) (generator r q) ≠ 0)
    (v : FinitePlace (point r q)) (hv : v ∉ markSet (1 : Gal((point r q)/(base r)))) :
    v (generator r q) ≤ 1 := by
  change v ∉ (if h : form (rootAt r q) (generator r q) ≠ 0 then
    places (form (rootAt r q) (generator r q)) h else ∅) at hv
  rw [dite_eq_left hu,mem_places,not_not] at hv
  have hr' : v (rootAt r q) ≤ 1 := by
    have h : (v (rootAt r q))^2 ≤ 1 := by
      rw [← map_pow,rootAt_sq q hr]
      simpa using finite_nat v 3
    nlinarith
  let x := generator r q
  let u := rootAt r q
  have he : x^2 = form u x + u*x + (-1) := by unfold form;ring
  by_contra! h
  change 1 < v x at h
  have hle : v (x^2) ≤ v x := by
    rw [he]
    refine (FinitePlace.add_le v _ _).trans (max_le ((FinitePlace.add_le v _ _).trans
      (max_le (hv.le.trans h.le) ?_)) ?_)
    · rw [map_mul]
      exact mul_le_of_le_one_left (by linarith) hr'
    · simpa using h.le
  rw [map_pow] at hle
  nlinarith

end
end Erdos137.Relative
#print axioms Erdos137.Relative.row_sum
#print axioms Erdos137.Relative.mark_small
