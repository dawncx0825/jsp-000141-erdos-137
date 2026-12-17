import GeomLattice
import GeomAuxiliary

/-! A uniform covering radius in the archimedean lattice and a
fixed rational integer enforcing the finite-place congruences. -/
namespace Erdos137.Relative.Newton
open NumberField NumberField.mixedEmbedding Filter Topology Finset Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem uniform_round (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : InfinitePlace K → ℂ, ∃ z : 𝓞 K,
      ∀ w : InfinitePlace K, ‖w.embedding z - x w‖ ≤ B := by
  let b := latticeBasis K
  refine ⟨1 + ∑ j, ‖b j‖, le_add_of_nonneg_right (by positivity), fun x => ?_⟩
  let y : mixedSpace K := (0,fun v => x v.val)
  let z := ∑ j, ⌊b.repr y j⌋ • b j
  have hz : z ∈ mixedEmbedding.integerLattice K := by
    rw [← mem_span_latticeBasis]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨a,ha⟩ := hz
  have h : ‖z-y‖ ≤ ∑ j, ‖b j‖ := by
    have he : z-y = ∑ j, (⌊b.repr y j⌋ - b.repr y j) • b j := by
      simp only [sub_smul,sum_sub_distrib,b.sum_repr,Int.cast_smul_eq_zsmul,z]
    rw [he]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Int.lt_floor_add_one (b.repr y j)])
  change mixedEmbedding K a = z at ha
  rw [← ha] at h
  refine ⟨a,fun w => ?_⟩
  let v : {w : InfinitePlace K // w.IsComplex} := ⟨w, IsTotallyComplex.isComplex w⟩
  have hh := (norm_le_pi_norm (mixedEmbedding K a - y).2 v).trans
    ((le_max_right _ _).trans h)
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact hh

theorem congruence (S : Finset (FinPlace K)) (R : ℝ) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ v ∈ S, v.abv C ≤ exp (-R) := by
  let m := ∏ v ∈ S, v.resPrime.val
  have hm : m ≠ 0 := prod_ne_zero_iff.mpr fun v _ => v.resPrime.property.ne_zero
  have hv (v : S) : v.val.abv m < 1 := by
    have h : v.val.resPrime.val ∣ m := dvd_prod_of_mem _ v.property
    simpa using (v.val.abv_lt_one_iff (m:𝓞 K)).mpr ((v.val.natCast_mem m).mpr h)
  have h : ∀ᶠ n : ℕ in atTop, ∀ v : S, v.val.abv m ^ n ≤ exp (-R) :=
    eventually_all.mpr fun v =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (v.val.abv.nonneg _) (hv v)).eventually_le_const
        (exp_pos _)
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨m^n,pow_ne_zero _ hm,fun v hh => by rw [Nat.cast_pow,map_pow]; exact hn ⟨v,hh⟩⟩

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.uniform_round
#print axioms Erdos137.Relative.Newton.congruence
