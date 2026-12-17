import JSP300.CoverFieldWeights
import JSP300.CoverFieldRatios

namespace Erdos364.CoverField
open NumberField Quadratic Stability Real
noncomputable section

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  {u q : E} {v : FinitePlace E} {n p : ℕ} {i : Fin 12}

theorem above_below {w : FinitePlace K} (hp : p.Prime) :
    w ∈ above K p ↔ below E w ∈ above E p := by
  rw [above,above,dite_eq_right hp.ne_zero,dite_eq_right hp.ne_zero,mem_places,mem_places]
  have h : w p = 1 ↔ below E w p = 1 := by
    rw [place_nat (E:=E)]
    exact pow_eq_one_iff_of_nonneg ((below E w).val.nonneg (p:E)) (localDegree_pos (E:=E) w).ne'
  exact not_congr h

theorem ell_below (w : FinitePlace K) (p : ℕ) :
    ell w p = (localDegree E w : ℝ) / (Module.finrank E K : ℝ) * ell (below E w) p := by
  have hdeg : degree K = degree E * (Module.finrank E K : ℝ) := by
    unfold degree
    exact_mod_cast (Module.finrank_mul_finrank ℚ E K).symm
  unfold ell
  rw [place_nat (E:=E),log_pow,hdeg]
  ring

omit [NumberField E] in
lemma flag_coordinates (hu : u^2 = 3) (q : E) (i : Fin 12) :
    flagHot hu q i * embed hu (basis i).x + flagError hu q i * embed hu (basis i).u = 1 ∧
    flagHot hu q i * embed hu (basis i).y + flagError hu q i * embed hu (basis i).v = q := by
  let F := basis i
  let f := embed hu
  have hd : f F.x*f F.v-f F.y*f F.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  unfold flagHot flagError
  constructor
  · linear_combination hd
  · linear_combination q*hd

lemma norm_coordinates (hu : u^2 = 3) (q : E) (i : Fin 12) (v : FinitePlace E) :
    max (v (flagHot hu q i)) (v (flagError hu q i)) = max 1 (v q) := by
  let : NormedField E := v.val.toNormedField
  let : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have bound (a b : E) (x y : O) :
      v (a*embed hu x+b*embed hu y) ≤ max (v a) (v b) := by
    apply (FinitePlace.add_le v _ _).trans
    rw [map_mul,map_mul]
    exact max_le_max (mul_le_of_le_one_right (v.val.nonneg _) (small hu x))
      (mul_le_of_le_one_right (v.val.nonneg _) (small hu y))
  have sub (x y : O) : v (embed hu x-q*embed hu y) ≤ max 1 (v q) := by
    simpa only [one_mul,neg_mul,sub_eq_add_neg,map_one,map_neg_eq_map] using bound 1 (-q) x y
  obtain ⟨h1,hq⟩ := flag_coordinates hu q i
  refine le_antisymm (max_le (sub _ _) ?_) (max_le ?_ ?_)
  · unfold flagError
    rw [← neg_sub,map_neg_eq_map]
    exact sub _ _
  · have h := bound (flagHot hu q i) (flagError hu q i) (basis i).x (basis i).u
    rwa [h1,map_one] at h
  · have h := bound (flagHot hu q i) (flagError hu q i) (basis i).y (basis i).v
    rwa [hq] at h

theorem projected_norm (h : Triple n) (hu : u^2 = 3) (hv : v ∈ active E n h.big)
    (hf : projected hu q n v i) :
    v (flagHot hu q i) = max 1 (v q) ∧ flagHot hu q i ≠ 0 ∧
      v (flagRatio hu q i) ≤ v ((n:E)/6) := by
  let : NormedField E := v.val.toNormedField
  let : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have hn : v n < 1 := lt_of_le_of_ne (finite_nat v n) (mem_places.mp hv)
  have hl : v n < v 6 := (Directions.active_bound (K:=E) h hn).2
  have hm : 0 < max 1 (v q) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : v (flagError hu q i) * v 6 ≤ v n * max 1 (v q) := by
    unfold projected at hf
    rw [map_mul,map_mul,mul_comm (v q)] at hf
    rwa [mul_max_of_nonneg _ _ (show 0 ≤ v n from v.val.nonneg _),mul_one]
  have hs : v (flagError hu q i) < max 1 (v q) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ v 6 from v.val.nonneg _)
    exact he.trans_lt (by rw [mul_comm _ (v 6)]; exact mul_lt_mul_of_pos_right hl hm)
  have ha : v (flagHot hu q i) = max 1 (v q) := by
    have H := norm_coordinates hu q i v
    exact le_antisymm ((le_max_left _ _).trans H.le)
      ((le_max_iff.mp H.ge).resolve_right hs.not_ge)
  have hp : 0 < v (flagHot hu q i) := ha.symm ▸ hm
  refine ⟨ha,FinitePlace.pos_iff.mp hp,?_⟩
  unfold flagRatio
  rw [map_div₀,map_div₀,div_le_div_iff₀ hp (FinitePlace.pos_iff.mpr (by norm_num)),ha]
  exact he

theorem projected_row (h : Triple n) (hu : u^2 = 3) (hv : v ∈ active E n h.big)
    (hf : projected hu q n v i) (a : E) :
    let A := a * flagHot hu q i
    let s := flagRatio hu q i
    v A = max (v a) (v (a*q)) ∧ v s ≤ v ((n:E)/6) ∧
      a = A * (embed hu (basis i).x + s*embed hu (basis i).u) ∧
      a*q = A * (embed hu (basis i).y + s*embed hu (basis i).v) := by
  obtain ⟨hhot,hne,hs⟩ := projected_norm h hu hv hf
  obtain ⟨hx,hy⟩ := flag_coordinates hu q i
  have hd : flagHot hu q i * flagRatio hu q i = flagError hu q i :=
    mul_div_cancel₀ _ hne
  dsimp only
  refine ⟨?_,hs,?_,?_⟩
  · rw [map_mul,map_mul,hhot,mul_max_of_nonneg _ _ (show 0 ≤ v a from v.val.nonneg _),mul_one]
  · rw [mul_assoc,mul_add,← mul_assoc (flagHot hu q i) (flagRatio hu q i),hd,hx,mul_one]
  · rw [mul_assoc,mul_add,← mul_assoc (flagHot hu q i) (flagRatio hu q i),hd,hy]

end
end Erdos364.CoverField
