import JSP300.CoverFieldLabels
import JSP300.CoverFieldPlaces

namespace Erdos364.CoverField
open NumberField Directions Quadratic Stability
noncomputable section

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  {u q : E} {r ζ z I : K} {n p : ℕ}

def projected (hr : u^2 = 3) (q : E) (n : ℕ) (v : FinitePlace E) (i : Fin 12) : Prop :=
  v (flagError hr q i * 6) ≤ max (v n) (v (q*(n:E)))

omit [NumberField E] [NumberField K] in
lemma embed_map (hu : u^2 = 3) (hr : r^2 = 3) (hur : algebraMap E K u = r) (x : O) :
    algebraMap E K (embed hu x) = embed hr x := by
  rw [embed_eq,embed_eq,map_add,map_mul,map_intCast,map_intCast,hur]

omit [NumberField E] [NumberField K] in
lemma flagError_map (hu : u^2 = 3) (hr : r^2 = 3) (hur : algebraMap E K u = r)
    (q : E) (i : Fin 12) :
    algebraMap E K (flagError hu q i) = flagError hr (algebraMap E K q) i := by
  unfold flagError
  rw [map_sub,map_mul,embed_map hu hr hur,embed_map hu hr hur]

omit [NumberField E] [NumberField K] in
lemma flagRatio_map (hu : u^2 = 3) (hr : r^2 = 3) (hur : algebraMap E K u = r)
    (q : E) (i : Fin 12) :
    algebraMap E K (flagRatio hu q i) = flagRatio hr (algebraMap E K q) i := by
  unfold flagRatio flagHot
  rw [map_div₀,flagError_map hu hr hur,map_sub,map_mul,embed_map hu hr hur,embed_map hu hr hur]

theorem projected_iff (hn : 0 < n) (hu : u^2 = 3) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z)
    (w : FinitePlace K) (i : Fin 12) :
    projected hu q n (below E w) i ↔ w (z-ζ^i.val)*w 6 ≤ w n := by
  let : NormedField K := w.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le w)
  have hroot : ‖z‖ = 1 := (finite_cover w hi he).1
  unfold projected
  rw [le_max_iff,← place_order w,← place_order w,← le_max_iff]
  simp only [map_mul (algebraMap E K),map_ofNat,flagError_map hu hr hur,map_natCast,hq]
  exact (near_iff (n:=n) hr hz hroot (Orbit.denom (Orbit.off_target hi hn he)) i).symm

theorem inactive_descends (hn : 0 < n) (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hq : algebraMap E K q = Orbit.coord r ζ z) (w : FinitePlace K) :
    letI : NormedField K := w.val.toNormedField
    Jet.inactiveRatio r ζ z = algebraMap E K (if below E w q ≤ 1 then q else q⁻¹) := by
  let : NormedField K := w.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le w)
  have hroot : ‖z‖ = 1 := (finite_cover w hi he).1
  have h : ‖Orbit.coord r ζ z‖ ≤ 1 ↔ below E w q ≤ 1 := by
    have H := place_order w q 1
    rw [map_one,map_one,map_one,hq] at H
    exact H
  rw [inactive_coord hr hz hroot (Orbit.denom (Orbit.off_target hi hn he))]
  simp only [h,apply_ite (algebraMap E K),hq,map_inv₀]

theorem projected_exists (hn : 0 < n) (hu : u^2 = 3) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z) :
    ∃ i : FinitePlace E → Fin 12, (∀ v, projected hu q n v (i v)) ∧
      Fitted z ζ n (fun w => i (below E w)) := by
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  obtain ⟨j,hj⟩ := fitted_exists hζ hi he
  have aux (v : FinitePlace E) : ∃ i : Fin 12, projected hu q n v i := by
    obtain ⟨w,rfl⟩ := below_surjective (K:=K) v
    exact ⟨j w,(projected_iff hn hu hr hz hi he hur hq w (j w)).mpr (hj w)⟩
  choose i h using aux
  exact ⟨i,h,fun w => (projected_iff hn hu hr hz hi he hur hq w _).mp (h _)⟩

theorem projected_fit (L : Type) [NormedField L] [IsUltrametricDist L]
    (h : Triple n) (hu : u^2 = 3) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z)
    {w : FinitePlace K} {i : Fin 12} (hpn : p ∈ n.primeFactors) (hw : w ∈ above K p)
    (hfit : projected hu q n (below E w) i) :
    LocalFit w L hr z ζ n p i := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpn
  let : NormedField K := w.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le w)
  exact fit_of_near L hr hz hi h hp (at_prime hp hw) hd he i
    ((projected_iff (by have := h.big; omega) hu hr hz hi he hur hq w i).mp hfit)

end
end Erdos364.CoverField
