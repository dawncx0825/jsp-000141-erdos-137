import UpTapLetters
import ScalarFrameCoherent
namespace Erdos137.Taps
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open NumberField Finset Submodule
open scoped Classical
noncomputable section
variable {E I N : Type} [Field E] [NumberField E] [DecidableEq I] [DecidableEq N]
  (M : I → N → 𝓞 E) (p : I → Prop) (e : N → Prop)


theorem contribution [Fintype N] (W : N → E) (hw : ∀ b, W b ≠ 0 → e b) :
    outlet E I N W ∈ letters M p e := by
  have he : W = ∑ b, W b • Pi.single b (1:E) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [map_smul]
  by_cases hb : W b = 0
  · rw [hb,zero_smul]; exact zero_mem _
  exact Submodule.smul_mem _ _ (precedes M p e b (hw b hb))

variable {J : Type} [Fintype J] [Fintype N] [DecidableEq J]
  (R : J → N → E) (z : J → ℕ) (A : N → N → 𝓞 E)
  (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j)) (q : J → ℕ) {h : ℕ}

theorem transfer (hz : ∀ i, z i ≠ 0) (x : J → E)
    (hx : ∀ i, q i < h → x i = 0) (W : N → E) (hw : ∀ b, W b ≠ 0 → e b)
    (d : E) (Y : N → E) (he : ∀ b, d*(∑ i, x i * R i b) = Y b + d*W b) :
    outlet E (GraphIndex J N) N Y ∈
      letters (graphRows R z A hi) (fun i => h ≤ graphOrder q i) e := by
  let S := letters (graphRows R z A hi) (fun i => h ≤ graphOrder q i) e
  have hs : outlet E (GraphIndex J N) N (∑ i, x i • R i) ∈ S := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hh : h ≤ q i
    · have h₁ := enters (graphRows R z A hi) (fun a => h ≤ graphOrder q a) e (.inl i) hh
      change outlet E (GraphIndex J N) N ((z i:E) • R i) ∈ S at h₁
      have h₂ : (z i:E) ≠ 0 := Nat.cast_ne_zero.mpr (hz i)
      have h₃ := S.smul_mem (x i) (S.smul_mem (z i:E)⁻¹ h₁)
      rwa [map_smul,inv_smul_smul₀ h₂,← map_smul] at h₃
    rw [hx i (lt_of_not_ge hh),zero_smul,map_zero]; exact S.zero_mem
  have hy : Y = d • (∑ i, x i • R i) - d • W := by
    funext b
    simpa [Finset.sum_apply] using (eq_sub_iff_add_eq.mpr (he b).symm)
  rw [hy,map_sub,map_smul,map_smul]
  exact S.sub_mem (S.smul_mem d hs) (S.smul_mem d (contribution _ _ _ W hw))

end
end Erdos137.Taps
#print axioms Erdos137.Taps.transfer
