import UpLocalTests

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith Real Module Finset MeasureTheory
open Erdos364.Stability OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  {r : 𝓞 F} (hr : r^2 = 3) (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)
  [IsGalois ℚ E] [IsGalois ℚ L] {M : ℕ} [NeZero M] {ζ : L}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin E ({ζ} : Set L) = ⊤) (hu : Up.good E M)
  {Y : ℕ} (hy : 1 ≤ Y)
  {I : Type} [Fintype I] (V U : I → Price.Actual L) (T : ℝ) (m : ℕ)
  (hF : finrank ℚ F = 2)

local notation "flags" => mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L))
variable (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
  (X : ∀ v : FinPlace L, Selected v (D v.resPrime) z
    (mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v))

def localLine (v : FinPlace L) (t : ℝ) :=
  (X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime) t +
    index m * finrank F L * rowRate v (algebraMap E L q) t

def lineValue (v : FinPlace L) :=
  ∫ t in (1/(v.resPrime.val:ℝ))..1, localLine hr n q i hζ (Y:=Y) V U T m z D X v t

local notation "line" => localLine hr n q i hζ (Y:=Y) V U T m z D
local notation "value" => lineValue hr n q i hζ (Y:=Y) V U T m z D

set_option maxHeartbeats 1500000 in
omit [Algebra F E] [IsScalarTower F E L] [IsGalois ℚ E] [IsGalois ℚ L] in
include hF in
theorem new_net (v : FinPlace L) (hv : v ∉ baseSupport L n)
    (hd : deltaLocal F L v.resPrime = 0)
    (S : Selected v (D v.resPrime) z (flags v))
    (hs : pivotVolume (flags v).c (flags v).d (flags v).w ≤ S.volume) :
    0 ≤ S.net m := by
  obtain ⟨hw,hc,hd',hm'⟩ := extra_null hv
  have hc' := LocalPair.cut_le hr hF (D v.resPrime) (emb v 1)
  have hp := S.pivot_lower hs
  change finrank F L * atPivot n v +
      deltaLocal F L v.resPrime * (∫ t : ℝ, Mixed.profile t ^ 2) ≤ S.pivot at hp
  simp [atPivot,hw,hc,hd',pivotVolume,Mixed.orderOne,Mixed.orderTwo,hd] at hp
  simp only [hm',hd,mul_zero,zero_mul,add_zero] at hc'
  rw [S.net_eq]
  exact mul_nonneg (by unfold Scalar.index; positivity) (sub_nonneg.mpr
    ((div_nonpos_of_nonpos_of_nonneg hc' (by norm_num)).trans hp))

variable (he : ∀ v : FinPlace L, Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1
  (excess hζ V U T v (levelsFor Y T v.resPrime)) (excessAt hζ V U T v))

omit [Algebra F E] [IsScalarTower F E L] in
include hm hg hu hy he in
theorem line_eval (v : FinPlace L) :
    Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1 (line X v)
      ((X v).net m + ((m:ℝ)+1)*atPlace hζ 1 Y (traceRow m) v.mathlib + excessAt hζ V U T v +
        index m * finrank F L * (79/50 * rowDelta v (algebraMap E L q))) := by
  have h₁ := (X v).realRate_eval hζ hm hg hu V U m (levelsFor Y T v.resPrime)
    (by exact_mod_cast hy : 1 ≤ (Y:ℝ)) (levelsFor_mean _ _ _) (he v)
  have h₂ := (row_eval v (algebraMap E L q)).mul (index m * finrank F L)
  refine ⟨h₁.int.add h₂.int,?_⟩
  unfold localLine
  rw [intervalIntegral.integral_add h₁.int h₂.int,h₁.val,h₂.val,(X v).rate_integral]

set_option maxHeartbeats 2000000 in
include hm hg hu hy he hF hf in
theorem extend_lines (hz : (z 0:L) ≠ 0) (hq : (z 1:L) = (z 0:L)*algebraMap E L q)
    (B : Finset (FinPlace L)) (hb : baseSupport L n ⊆ B)
    (hy' : costSet L M 1 Y ⊆ B) (ht : costSet L M 1 T ⊆ B) :
    ∃ S : Finset (FinPlace L), B ⊆ S ∧
    ∃ X' : ∀ v, Selected v (D v.resPrime) z (flags v),
      (∀ v, IntervalIntegrable (line X' v) volume (1/(v.resPrime.val:ℝ)) 1) ∧
      ∀ R : Finset (FinPlace L), S ⊆ R →
        localTotal hr n q i hζ (Y:=Y) V U T m z D X S ≤
          ∑ v ∈ R, v.place.weight * value X' v := by
  have hd := delta_total F L hF
  have hq' : ∀ᶠ v : FinPlace L in Filter.cofinite, v.abv (algebraMap E L q) ≤ 1 := by
    by_cases h : algebraMap E L q = 0
    · simp [h]
    have ht' : ∀ᶠ v : FinPlace L in Filter.cofinite, v.abv (algebraMap E L q) = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one h)
    exact ht'.mono fun _ h => h.le
  have hq'' : Set.Finite {v : FinPlace L | ¬ v.abv (algebraMap E L q) ≤ 1} := hq'
  let S := B ∪ hd.finite.toFinset ∪ hq''.toFinset
  have hB : B ⊆ S := subset_union_left.trans subset_union_left
  choose A hA using fun v => selected_local (z:=z) (D v.resPrime) hr hF
    (all_fits hr n q i hf (fun j => (z j:L)) hz hq v)
  let X' := fun v => if v ∈ S then X v else A v
  have ev := line_eval hr n q i hζ hm hg hu hy V U T m z D X' he
  refine ⟨S,hB,X',fun v => (ev v).int,fun R hR => ?_⟩
  calc
    _ = ∑ v ∈ S, v.place.weight * value X' v := by
      unfold localTotal
      exact sum_congr rfl fun v hv => by simp only [lineValue,localLine,X',ite_eq_left hv]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hR
      intro v _ hv
      apply mul_nonneg v.place.weight_pos.le
      have hz₀ : deltaLocal F L v.resPrime = 0 := by
        by_contra hh
        exact hv (mem_union_left _ (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hh)))
      have hz₁ : v.abv (algebraMap E L q) ≤ 1 := by
        by_contra hh
        exact hv (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hh))
      have hh (t : ℝ) (hh : costSet L M 1 t ⊆ B) (a : Price.Actual L) :
          atPlace hζ 1 t a v.mathlib = 0 :=
        place_zero hζ _ _ _ _ fun h => hv (hB (hh (mem_image.mpr ⟨_,h,place_recover _⟩)))
      unfold lineValue
      rw [(ev v).val]
      simp only [excessAt,hh Y hy',hh T ht,rowDelta,max_eq_left hz₁,log_one,neg_zero,
        sub_self,sum_const_zero,mul_zero,add_zero,X',ite_eq_right hv]
      exact new_net hr n q i m hF z D v (fun h => hv (hB (hb h))) hz₀ (A v) (hA v).1

end
end Erdos137.Up
#print axioms Erdos137.Up.extend_lines
