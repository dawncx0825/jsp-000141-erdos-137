import JSP300.Frame
import JSP300.Proximity
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace Erdos364.Stability
open NumberField Real Finset
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- Mathlib's finite absolute values already include the local degree.
To obtain the average over embeddings it suffices to divide by [K:ℚ]. -/
def degree (L : Type*) [Field L] [NumberField L] : ℝ := Module.finrank ℚ L

theorem deg_pos : 0 < degree K :=
  Nat.cast_pos.mpr Module.finrank_pos

def arch (x : K) := ∑ v : InfinitePlace K, (v.mult:ℝ)*log (v x)

theorem arch_nat (n : ℕ) : arch (n:K) = degree K * log n := by
  unfold arch degree
  simp_rw [InfinitePlace.map_natCast]
  rw [← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

def places (x : K) (hx : x ≠ 0) : Finset (FinitePlace K) :=
  (FinitePlace.hasFiniteMulSupport hx).toFinset

@[simp] theorem mem_places {x : K} {hx : x ≠ 0} {v : FinitePlace K} :
    v ∈ places x hx ↔ v x ≠ 1 := by
  exact (FinitePlace.hasFiniteMulSupport hx).mem_toFinset

lemma product_log {x : K} (hx : x ≠ 0) (s : Finset (FinitePlace K))
    (hs : places x hx ⊆ s) :
    (∑ v ∈ s, -log (v x)) = arch x := by
  have hp := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (fun v : FinitePlace K => v x)
    (s := s) (fun _ hv => hs (mem_places.mpr hv))] at hp
  have ha (v : InfinitePlace K) : v x ≠ 0 := (InfinitePlace.pos_iff.mpr hx).ne'
  have hb (v : FinitePlace K) : v x ≠ 0 := (FinitePlace.pos_iff.mpr hx).ne'
  have hl := congrArg Real.log hp
  rw [log_mul (prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (ha v)))
      (prod_ne_zero_iff.mpr (fun v _ => hb v)),
    log_prod (fun v _ => pow_ne_zero _ (ha v)), log_prod (fun v _ => hb v), log_one] at hl
  simp_rw [log_pow] at hl
  rw [sum_neg_distrib,arch]
  exact (eq_neg_of_add_eq_zero_left hl).symm

lemma product_le {x : K} (hx : x ≠ 0) (s : Finset (FinitePlace K))
    (h : ∀ v : FinitePlace K, v x ≤ 1) :
    (∑ v ∈ s, -log (v x)) ≤ arch x := by
  classical
  rw [← product_log hx (s ∪ places x hx) subset_union_right]
  apply sum_le_sum_of_subset_of_nonneg subset_union_left
  intro v _ _
  exact neg_nonneg.mpr (log_nonpos (FinitePlace.pos_iff.mpr hx).le (h v))

lemma finite_nat (v : FinitePlace K) (n : ℕ) : v n ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (map_one v) (FinitePlace.add_le v)

lemma finite_unit (v : FinitePlace K) {t : K} (ht : t^12 = 1) : v t = 1 := by
  let : NormedField K := v.val.toNormedField
  exact Directions.unit_norm (by decide) ht

omit [NumberField K] in
lemma at_infinity (v : InfinitePlace K) {t : K} (ht : t^12 = 1) : v t = 1 := by
  let : NormedField K := v.val.toNormedField
  exact Directions.unit_norm (by decide) ht

lemma finite_cover (v : FinitePlace K) {z I : K} {n : ℕ}
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    v z = 1 ∧ ∀ ζ : K, IsPrimitiveRoot ζ 12 →
      ∃ i < 12, v (z-ζ^i)*v 6 ≤ v n := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have hi' : ‖I‖ = 1 := Directions.unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hi]; norm_num)
  have h2 : ‖(2:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
  have h0 : ‖z‖ = 1 := by
    apply Directions.cover_unit _ he
    rw [norm_mul,norm_mul,hi',mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K n)).trans h2
  refine ⟨h0,?_⟩
  intro ζ hζ
  obtain ⟨t,ht,h⟩ := Directions.active_distance hζ hi h0 he
  obtain ⟨i,hi,rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  exact ⟨i,hi,h⟩

end
end Erdos364.Stability
