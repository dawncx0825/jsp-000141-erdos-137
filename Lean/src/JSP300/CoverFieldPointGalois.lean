import JSP300.CoverFieldPoint
import JSP300.Conjugates
import Mathlib.FieldTheory.Normal.Closure

namespace Erdos364.CoverField
open IntermediateField

variable {K : Type*} [Field K] [NumberField K] {r ζ I z : K} {n : ℕ}

theorem point_galois [IsGalois ℚ K] (hn : 0 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) (hI : I = 2*ζ-r) :
    IsGalois ℚ (point r (Orbit.coord r ζ z)) := by
  let q := Orbit.coord r ζ z
  let E := point r q
  have hnorm : Normal ℚ (E.restrictScalars ℚ) := by
    rw [normal_iff_forall_map_le]
    intro σ
    have hrE : r ∈ E := by
      let a : base r := ⟨r,subset_adjoin ℚ _ (Set.mem_singleton _)⟩
      exact E.algebraMap_mem a
    have hqE : q ∈ E := subset_adjoin _ _ (Set.mem_singleton _)
    have hσr : σ r ∈ E := by
      have hs : (σ r)^2 = r^2 := by
        rw [← map_pow,hr,show (3:K)=1+1+1 by ring,map_add,map_add,map_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
      · rwa [h]
      · rw [h]; exact neg_mem hrE
    have hσq : σ q ∈ E := Orbit.conjugate_mem hr hζ hi hn he hrE hqE hI σ.toRingHom
    apply map_le_iff_le_comap.mpr
    change (adjoin (adjoin ℚ ({r}:Set K)) ({q}:Set K)).restrictScalars ℚ ≤ _
    conv_lhs => rw [adjoin_adjoin_left]
    rw [adjoin_le_iff]
    exact Set.union_subset (Set.singleton_subset_iff.mpr hσr)
      (Set.singleton_subset_iff.mpr hσq)
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

end Erdos364.CoverField
