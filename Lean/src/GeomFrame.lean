import GeomWedge

namespace Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField NumberField Real Finset
open scoped Classical
noncomputable section

variable (E : Type) [Field E] [NumberField E] (n : ℕ)

def represented := (Mixed.support n).biUnion (above E)

def slotCount := Fintype.card ↥(represented E n)

def slot (v : Fin (slotCount E n)) : FinitePlace E :=
  ((Fintype.equivFin ↥(represented E n)).symm v).val

theorem slot_mem (v : Fin (slotCount E n)) : slot E n v ∈ represented E n :=
  ((Fintype.equivFin ↥(represented E n)).symm v).property

theorem slot_prime (v : Fin (slotCount E n)) : prime (slot E n v) ∈ Mixed.support n := by
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp (slot_mem E n v)
  rwa [prime_unique (prime_prime _) (Mixed.prime_support n p hp) (prime_above _) hv]

theorem slot_sum (f : FinitePlace E → ℝ) :
    (∑ v, f (slot E n v)) = ∑ u ∈ represented E n, f u := by
  rw [sum_subtype (p := (· ∈ represented E n)) (represented E n) (fun _ => Iff.rfl)]
  exact Fintype.sum_equiv (Fintype.equivFin ↥(represented E n)).symm _ _ (fun _ => rfl)

theorem slot_filter (P : FinitePlace E → Prop) [DecidablePred P] (f : FinitePlace E → ℝ) :
    (∑ v with P (slot E n v), f (slot E n v)) =
    ∑ u ∈ represented E n with P u, f u := by
  rw [sum_filter,sum_filter]
  exact slot_sum E n (fun u => if P u then f u else 0)

theorem normalized (p : ℕ) (hp : p ∈ Mixed.support n) :
    (∑ v with prime (slot E n v) = p, measure (slot E n v)) = 1 := by
  have hp' := Mixed.prime_support n p hp
  have e : (represented E n).filter (fun u => prime u = p) = above E p := by
    ext v
    constructor
    · intro hv
      rw [← (mem_filter.mp hv).2]
      exact prime_above v
    · intro hv
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,hv⟩,
        prime_unique (prime_prime v) hp' (prime_above _) hv⟩
  rw [slot_filter E n (fun u => prime u = p) measure,e]
  apply mul_right_cancel₀ (log_pos (by exact_mod_cast hp'.one_lt : (1:ℝ) < p)).ne'
  rw [sum_mul,one_mul]
  conv_rhs => rw [← sum_ell E hp']
  apply sum_congr rfl
  intro v hv
  have he := prime_unique (prime_prime v) hp' (prime_above _) hv
  rw [← he,ell_measure]

variable {E n}
def WedgeBound (n : ℕ) (i : FinitePlace E → Fin 12) : Prop :=
  ∀ j, (∑ v ∈ represented E n with i v = j, proximityMass n v) ≤
    Mixed.pointHeight n + log 2/2

/-- The actual finite places of E with absolute local degree weights. -/
def realFrame (i : FinitePlace E → Fin 12) (hw : WedgeBound n i) : Mixed.Frame n where
  count := slotCount E n
  below v := prime (slot E n v)
  index v := i (slot E n v)
  μ v := measure (slot E n v)
  nonneg v := (measure_pos (slot E n v)).le
  supported := slot_prime E n
  normalized := normalized E n
  wedge j := (slot_filter E n (fun v => i v = j) (proximityMass n)).trans_le (hw j)

theorem realFrame_stable (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) (hb : 2^44 ≤ a+1)
    (i : FinitePlace E → Fin 12) (hw : WedgeBound (a+1) i) :
    (realFrame i hw).Stable :=
  (realFrame i hw).stable_of_numeric (Mixed.stable a ha h hb)

theorem fittedFrame {K : Type} [Field K] [NumberField K] [Algebra E K]
    {u q : E} {r ζ I z : K} (hn : 1 < n) (hu : u^2 = 3) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z) :
    ∃ i : FinitePlace E → Fin 12, (∀ v, projected hu q n v (i v)) ∧ WedgeBound n i := by
  obtain ⟨i,hp,hf⟩ := projected_exists (by omega) hu hr hz hi he hur hq
  have hζ := Directions.primitive (by norm_num) (by norm_num) hr hz
  exact ⟨i,hp,wedgeAt hn hζ hi he i hf (represented E n)⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.realFrame_stable
#print axioms Erdos137.Relative.fittedFrame
