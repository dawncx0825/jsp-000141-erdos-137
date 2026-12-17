import JSP300.Prepared
import JSP300.ArchRoot

namespace Erdos364.Stability

open Real NumberField Finset Erdos364.Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {r ζ z I a : K}

def delta (v : FinitePlace K) (x y : K) : ℝ := -log (max (v x) (v y))

def logSize (z a : K) (v : InfinitePlace K) : ℝ :=
  log (v a) + log (1+(v z)^2)/2

def meanSize (z a : K) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult:ℝ)*logSize z a v)/degree K

theorem delta_eq (v : FinitePlace K) (a : K)
    (hr : r^2=3) (hq : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    delta v (a*(z+1)) (a*(ζ*z+(r-ζ))) = -log (v a) := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have hu : ‖z‖ = 1 := (finite_cover v hi he).1
  obtain ⟨hx,hy,h⟩ := Jet.inactive_coords hr hq hu
  have hm : max (v (z+1)) (v (ζ*z+(r-ζ))) = 1 := by
    exact le_antisymm (max_le hx hy) (le_max_iff.mpr (h.imp Eq.ge Eq.ge))
  rw [delta,map_mul,map_mul,← mul_max_of_nonneg _ _ (show 0 ≤ v a from norm_nonneg a),hm,mul_one]

theorem arch_log_size (v : InfinitePlace K) (hn : 1 < n)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    log (1+(v z)^2) = log (v z) + 2*splitHeight n := by
  let σ := v.embedding
  have h2 : σ 2 = 2 := by rw [show (2:K) = 1+1 by ring,map_add,map_one]; ring
  have hI : (σ I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hE : (σ z)^12-1=2*σ I*n*(σ z)^6 := by simpa [h2] using congrArg σ he
  simpa only [σ,InfinitePlace.norm_embedding_eq] using ArchRoot.log_norm hn hI hE

theorem size_formula (a : K) (hn : 1 < n)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    meanSize z a = arch a / degree K + splitHeight n := by
  have h0 : arch z = 0 := by
    rw [← product_log (cover_ne he) ∅]
    · simp
    · exact fun v hv => False.elim (mem_places.mp hv (finite_cover v hi he).1)
  have hs (v : InfinitePlace K) :
      (v.mult:ℝ)*logSize z a v = v.mult*log (v a) + (v.mult*log (v z))/2 +
        v.mult*splitHeight n := by
    rw [logSize,arch_log_size v hn hi he]; ring
  unfold meanSize
  simp_rw [hs]
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_mul,← Nat.cast_sum,
    InfinitePlace.sum_mult_eq]
  change (arch a + arch z / 2 + degree K*splitHeight n) / degree K = _
  rw [h0,zero_div,add_zero,add_div,mul_div_cancel_left₀ _ deg_pos.ne']

theorem height_identity (ha : a ≠ 0) (hn : 1 < n)
    (hr : r^2=3) (hq : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (s : Finset (FinitePlace K)) (hs : places a ha ⊆ s) :
    (∑ v ∈ s, delta v (a*(z+1)) (a*(ζ*z+(r-ζ)))/degree K) =
      meanSize z a - splitHeight n := by
  simp_rw [delta_eq _ a hr hq hi he]
  rw [← sum_div,product_log ha s hs,size_formula a hn hi he,add_sub_cancel_right]

end
end Erdos364.Stability
