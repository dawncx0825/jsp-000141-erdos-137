import JSP300.StabilityWedge
import JSP300.Active

namespace Erdos364.Stability
open NumberField Real Finset Erdos364.Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {z I ζ : K} {n : ℕ}

/-- The normalized proximity mass nᵥ cᵥ at v over p is
nᵥ (vₚ(n)−vₚ(6)) log p. -/
def mass (n : ℕ) (v : FinitePlace K) := (log (v 6) - log (v n))/degree K

def active (K : Type*) [Field K] [NumberField K] (n : ℕ) (hn : 1 < n) :=
  places (n:K) (by exact_mod_cast (show n ≠ 0 by omega))

lemma mass_pos (h : Triple n) {v : FinitePlace K} (hv : v ∈ active K n h.big) :
    0 < mass n v := by
  have hn : v n < 1 := lt_of_le_of_ne (finite_nat v n) (mem_places.mp hv)
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have hl : v n < v 6 := (Directions.active_bound (K:=K) h hn).2
  have hpos : 0 < v n := FinitePlace.pos_iff.mpr
    (by exact_mod_cast (show n ≠ 0 by have := h.big; omega))
  exact div_pos (sub_pos.mpr (log_lt_log hpos hl)) deg_pos

lemma mass_bounds (K : Type*) [Field K] [NumberField K] (hn : 1 < n) :
    log n - log 6 ≤ (∑ v ∈ active K n hn, mass n v) ∧
      (∑ v ∈ active K n hn, mass n v) ≤ log n := by
  let s := active K n hn
  have hn0 : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : (∑ v ∈ s, -log (v n)) = degree K * log n := by
    rw [product_log hn0 s (by exact subset_rfl),arch_nat]
  have h6 : (∑ v ∈ s, -log (v 6)) ≤ degree K * log 6 := by
    have h := product_le (by norm_num : ((6:ℕ):K) ≠ 0) s (fun v => finite_nat v 6)
    rw [arch_nat] at h
    norm_num at h
    simpa using h
  have h0 : 0 ≤ (∑ v ∈ s, -log (v 6)) := by
    apply sum_nonneg
    intro v _
    have hp : 0 < v 6 := FinitePlace.pos_iff.mpr (by norm_num)
    exact neg_nonneg.mpr (log_nonpos hp.le (by simpa using finite_nat v 6))
  have hd := deg_pos (K:=K)
  have eq : ∑ v ∈ s, mass n v = ((∑ v ∈ s, -log (v n)) - (∑ v ∈ s, -log (v 6)))/degree K := by
    rw [← sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro v _
    unfold mass
    ring
  change log n - log 6 ≤ (∑ v ∈ s, mass n v) ∧ (∑ v ∈ s, mass n v) ≤ log n
  rw [eq,hs,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [h6,h0]

def Fitted (z ζ : K) (n : ℕ) (i : FinitePlace K → Fin 12) : Prop :=
  ∀ v : FinitePlace K, v (z-ζ^(i v).val)*v 6 ≤ v n

lemma fitted_exists (hζ : IsPrimitiveRoot ζ 12) (hi : I^2 = -1)
    (he : z^12-1 = 2*I*n*z^6) : ∃ i, Fitted z ζ n i := by
  have h (v : FinitePlace K) : ∃ j : Fin 12, v (z-ζ^j.val)*v 6 ≤ v n := by
    obtain ⟨j,hj,hd⟩ := (finite_cover v hi he).2 ζ hζ
    exact ⟨⟨j,hj⟩,hd⟩
  choose i hi' using h
  exact ⟨i,hi'⟩

theorem mass_direction (hn : 1 < n) (hζ : IsPrimitiveRoot ζ 12) (hi : I^2 = -1)
    (he : z^12-1 = 2*I*n*z^6) {i : FinitePlace K → Fin 12}
    (hfit : Fitted z ζ n i) (j : Fin 12) :
    (∑ v ∈ (active K n hn).filter (fun v => i v = j), mass n v) ≤ splitHeight n + log 2/2 := by
  have ht : (ζ^j.val)^12 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  unfold mass
  rw [← sum_div,div_le_iff₀ deg_pos,mul_comm _ (degree K)]
  apply wedge hn hi he ht
  intro v hv
  have h := hfit v
  rw [(mem_filter.mp hv).2] at h
  have h1 : 0 < v (z-ζ^j.val) := FinitePlace.pos_iff.mpr (wedge_ne hn hi he ht)
  have h2 : 0 < v 6 := FinitePlace.pos_iff.mpr (by norm_num)
  have hlog := log_le_log (mul_pos h1 h2) h
  rw [log_mul h1.ne' h2.ne'] at hlog
  linarith only [hlog]

end
end Erdos364.Stability
