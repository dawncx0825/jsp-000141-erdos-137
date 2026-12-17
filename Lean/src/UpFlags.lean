import GeomWeights
import ContactReady

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

lemma small_iff (v : FinPlace L) (x : L) :
    v.mathlib x ≤ 1 ↔ v.abv x ≤ 1 := by
  rw [← v.abv_pow_deg]
  exact pow_le_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne'

omit [Algebra F E] [Algebra F L] [IsScalarTower F E L] in
theorem flag_pull (n : ℕ) {r : 𝓞 F} (hr : r^2 = 3) (q : E)
    (i : FinitePlace E → Fin 12) (v : FinPlace L) :
    mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v =
      mixedFlag n r hr q i (v.comap (algebraMap E L)) := by
  have he : v.mathlib (algebraMap E L q) ≤ 1 ↔ (v.comap (algebraMap E L)).mathlib q ≤ 1 := by
    rw [small_iff,small_iff,FinPlace.abv_comap]
  simp only [mixedFlag,Function.comp_apply,belowPlace,place_recover,FinPlace.resPrime_comap,he]

theorem slopes (f : Flag F) (q : E) (x : Fin 2 → L)
    (hx : x 0 ≠ 0) (hxq : x 1 = x 0*algebraMap E L q) :
    let y := ![1,q]
    f.pivot x = x 0 * algebraMap E L (f.pivot y) ∧
    f.slope x = algebraMap E L (f.slope y) := by
  intro y
  have h1 : f.pivot x = x 0 * algebraMap E L (f.pivot y) := by
    simp only [Flag.pivot,Flag.β,y,Matrix.cons_val_zero,Matrix.cons_val_one,hxq,
      map_sub,map_mul,map_one,← IsScalarTower.algebraMap_apply F E L]
    ring
  have h2 : f.cross x = x 0 * algebraMap E L (f.cross y) := by
    simp only [Flag.cross,Flag.α,y,Matrix.cons_val_zero,Matrix.cons_val_one,hxq,
      map_sub,map_mul,map_one,← IsScalarTower.algebraMap_apply F E L]
    ring
  exact ⟨h1,by rw [Flag.slope,h1,h2,mul_div_mul_left _ _ hx,Flag.slope,map_div₀]⟩

theorem fits (f : Flag F) (r : 𝓞 F) (v : FinPlace L) (q : E) (x : Fin 2 → L)
    (hx : x 0 ≠ 0) (hxq : x 1 = x 0*algebraMap E L q)
    (h : f.Fits r (v.comap (algebraMap E L)) ![1,q]) : f.Fits r v x := by
  obtain ⟨hp,hs⟩ := slopes f q x hx hxq
  refine ⟨by rw [hp]; exact mul_ne_zero hx (map_ne_zero_iff _ (algebraMap E L).injective |>.mpr h.1),?_,?_⟩
  · rw [hs,← FinPlace.abv_comap]
    exact h.2.1
  intro p σ hσ J hJ
  have ht : (PPlace.ofHom p (σ.comp (algebraMap E L))).val = v.comap (algebraMap E L) := by
    rw [← PPlace.comap_ofHom]
    exact congrArg (fun w : FinPlace L => w.comap (algebraMap E L)) hσ
  rw [hs]
  exact h.2.2 _ ht J (by rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply F E L]; exact hJ)

end
end Erdos137.Up
#print axioms Erdos137.Up.flag_pull
#print axioms Erdos137.Up.fits
